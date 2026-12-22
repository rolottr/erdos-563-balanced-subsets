/*
 * e563_profiles.c -- exhaustive profile enumeration for the 2-colourings of K_n.
 *
 * A colouring is a bit mask over the E = n(n-1)/2 edges; bit b set means the edge is RED.
 * Edge b has endpoints (ea[b], eb[b]) in the order a < b, b = a*n - a*(a+1)/2 + (b-a-1).
 *
 * The profile of a colouring is (min_k, max_k) for k = 3..n: the smallest and the largest
 * number of red edges inside a k-subset of the vertices.
 *
 * The program walks all colourings in binary-reflected Gray-code order (colouring i is
 * i ^ (i >> 1)) and keeps the edge counts of all vertex subsets up to date, so each step
 * touches only the subsets that contain both ends of the flipped edge.
 *
 * usage: e563_profiles N START END      (Gray indices i with START <= i < END, END <= 2^E)
 * output: one line per distinct profile:
 *   min_3 max_3 ... min_n max_n : count first_index
 * `count` is the number of colourings with that profile, `first_index` the least Gray index.
 * Exact integer arithmetic only.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 8
#define MAXE 28

static int n, E, NS;
static int ea[MAXE], eb[MAXE];
static int *sublist[MAXE];
static int sublen[MAXE];
static int red[MAXE];
static int popc[1 << MAXN];
static int e_of[1 << MAXN];
static int hist[MAXN + 1][MAXE + 1];
static int mn[MAXN + 1], mx[MAXN + 1];

typedef struct { uint64_t key; uint64_t count; uint64_t first; int used; } entry;
static entry *tab;
static uint64_t tabmask, tabused;

static void die(const char *m) { fprintf(stderr, "e563_profiles: %s\n", m); exit(2); }

static uint64_t profile_key(void) {
  uint64_t k = 0;
  int s;
  for (s = 3; s <= n; s++)
    k = (k << 10) | (uint64_t)(mn[s] & 31) | ((uint64_t)(mx[s] & 31) << 5);
  return k;
}

static void table_new(uint64_t bits) {
  uint64_t cap = 1ULL << bits;
  tab = (entry *)calloc(cap, sizeof(entry));
  if (!tab) die("out of memory");
  tabmask = cap - 1;
  tabused = 0;
}

static void table_insert(uint64_t key, uint64_t idx);

static void table_grow(void) {
  entry *old = tab;
  uint64_t oldcap = tabmask + 1, i;
  table_new(__builtin_ctzll(oldcap) + 1);
  for (i = 0; i < oldcap; i++)
    if (old[i].used) {
      uint64_t h = old[i].key * 0x9E3779B97F4A7C15ULL, j = h & tabmask;
      while (tab[j].used) j = (j + 1) & tabmask;
      tab[j] = old[i];
      tabused++;
    }
  free(old);
}

static void table_insert(uint64_t key, uint64_t idx) {
  uint64_t h = key * 0x9E3779B97F4A7C15ULL, i = h & tabmask;
  while (tab[i].used) {
    if (tab[i].key == key) { tab[i].count++; return; }
    i = (i + 1) & tabmask;
  }
  tab[i].used = 1; tab[i].key = key; tab[i].count = 1; tab[i].first = idx;
  tabused++;
  if (tabused * 2 > tabmask + 1) table_grow();
}

/* Build the whole state for the colouring `g` from scratch. */
static void init_state(uint64_t g) {
  int b, X, k, e, s;
  memset(e_of, 0, sizeof(e_of));
  memset(hist, 0, sizeof(hist));
  for (b = 0; b < E; b++) red[b] = (int)((g >> b) & 1ULL);
  for (X = 0; X < NS; X++) {
    k = popc[X];
    if (k < 3) continue;
    e = 0;
    for (b = 0; b < E; b++)
      if (red[b] && (X >> ea[b] & 1) && (X >> eb[b] & 1)) e++;
    e_of[X] = e;
    hist[k][e]++;
  }
  for (s = 3; s <= n; s++) {
    for (e = 0; hist[s][e] == 0; e++) {}
    mn[s] = e;
    for (e = MAXE; hist[s][e] == 0; e--) {}
    mx[s] = e;
  }
}

/* Flip the colour of edge b and update the counts. */
static void flip(int b) {
  int j, X, k, e, s;
  red[b] ^= 1;
  {
    int d = red[b] ? 1 : -1;
    for (j = 0; j < sublen[b]; j++) {
      X = sublist[b][j];
      k = popc[X];
      e = e_of[X];
      hist[k][e]--;
      e_of[X] = e + d;
      hist[k][e + d]++;
      if (e + d < mn[k]) mn[k] = e + d;
      if (e + d > mx[k]) mx[k] = e + d;
    }
  }
  for (s = 3; s <= n; s++) {
    while (hist[s][mn[s]] == 0) mn[s]++;
    while (hist[s][mx[s]] == 0) mx[s]--;
  }
}

static uint64_t parse_u64(const char *s, const char *what) {
  char *end;
  unsigned long long v = strtoull(s, &end, 10);
  if (*s == 0 || *end != 0) { fprintf(stderr, "e563_profiles: bad %s\n", what); exit(2); }
  return (uint64_t)v;
}

int main(int argc, char **argv) {
  int a, b, X, k, cnt;
  uint64_t total, start, end, i;
  if (argc != 4) die("usage: e563_profiles N START END");
  n = (int)parse_u64(argv[1], "N");
  if (n < 3 || n > MAXN) die("N must be in [3, 8]");
  E = n * (n - 1) / 2;
  NS = 1 << n;
  total = 1ULL << E;
  start = parse_u64(argv[2], "START");
  end = parse_u64(argv[3], "END");
  if (end > total || start > end) die("need START <= END <= 2^E");
  popc[0] = 0;
  for (X = 1; X < NS; X++) popc[X] = popc[X >> 1] + (X & 1);
  cnt = 0;
  for (a = 0; a < n; a++)
    for (b = a + 1; b < n; b++) {
      int idx = a * n - a * (a + 1) / 2 + (b - a - 1);
      ea[idx] = a; eb[idx] = b; cnt++;
    }
  if (cnt != E) die("edge indexing");
  for (b = 0; b < E; b++) {
    int c = 0;
    for (X = 0; X < NS; X++)
      if (popc[X] >= 3 && (X >> ea[b] & 1) && (X >> eb[b] & 1)) c++;
    sublen[b] = c;
    sublist[b] = (int *)malloc(sizeof(int) * (size_t)(c > 0 ? c : 1));
    if (!sublist[b]) die("out of memory");
    c = 0;
    for (X = 0; X < NS; X++)
      if (popc[X] >= 3 && (X >> ea[b] & 1) && (X >> eb[b] & 1)) sublist[b][c++] = X;
  }
  table_new(16);
  init_state(start ^ (start >> 1));
  for (i = start; i < end; i++) {
    table_insert(profile_key(), i);
    if (i + 1 < total) flip(__builtin_ctzll(i + 1));
  }
  {
    uint64_t sum = 0, j, cap = tabmask + 1;
    for (j = 0; j < cap; j++)
      if (tab[j].used) {
        int s;
        uint64_t key = tab[j].key;
        int mins[9], maxs[9];
        for (s = n; s >= 3; s--) {
          mins[s] = (int)(key & 31); key >>= 5;
          maxs[s] = (int)(key & 31); key >>= 5;
        }
        for (s = 3; s <= n; s++) printf("%d %d%s", mins[s], maxs[s], s < n ? " " : "");
        printf(" : %llu %llu\n", (unsigned long long)tab[j].count,
               (unsigned long long)tab[j].first);
        sum += tab[j].count;
      }
    fprintf(stderr, "e563_profiles: n=%d colourings=%llu distinct_profiles=%llu\n", n,
            (unsigned long long)sum, (unsigned long long)tabused);
  }
  return 0;
}
