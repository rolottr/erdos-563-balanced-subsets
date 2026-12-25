module

public import Erdos563.Ramsey
public import Erdos563.Eight
public import Erdos563.Regimes

/-!
# The shifted-window recursion: an `n`-growing lower bound on `F(n, α)` with a constant depending on `α`

The lower bounds of the earlier files that grow with `n` all come from Erdős–Szekeres: a colouring balanced on
the sets of size `m ≥ 2` has `n < 4 ^ (m - 1)` vertices, whatever `α` (`card_lt_pow_of_hasBalancedSubsets`,
`F_gt_log`).  The bounds that depend on `α` (`F_ge_of_floor`, `F_gt_of_floor_two_delta`) are constants in `n`.
This file proves a bound of order `log n` whose constant depends on `α`, by splitting the vertex set at a vertex.

A window `[a, b]` at size `k` on a vertex set `S` is the property that every `k` vertices of `S` have between `a`
and `b` edges.

* `window_shift`: the neighbourhood split.  If `S` carries the window `[a, b]` at size `k ≥ 2` and `v ∈ S`, then
  the `(k - 1)`-sets of `S \ {v}` made of neighbours of `v` carry the window `[a - (k - 1), b - (k - 1)]`
  (adding `v` adds `k - 1` edges), and the `(k - 1)`-sets of `S \ {v}` with no neighbour of `v` carry the window
  `[a, b]` (adding `v` adds none).  Each step of the recursion costs a factor `2`.
* `card_lt_choose_of_window`: the leaf bound.  A graph whose `k`-sets have between `a` and `b` edges with
  `1 ≤ a`, `b + 1 ≤ binom k 2` and `b < binom l 2` for some `l ≤ k` has fewer than `binom (k + l - 2) (k - 1)`
  vertices: Erdős–Szekeres gives an `l`-clique (too many edges inside any `k`-set containing it) or an
  independent `k`-set (too few).  With `l = k` this is the symmetric bound `4 ^ (k - 1)`.
* `card_lt_sum_of_window`: after `t` steps the vertex set has fewer than `sumBound (k - t) t b` vertices, a sum
  over the number `r` of "red" steps, each term the leaf bound `leafBound` for the upper end `b` of the window
  shifted by the least possible amount `minShift (k - t) r`.
* `card_lt_two_pow_of_window`: the readable consequence `S.card < 2 ^ (2 * k - t - 2)`, which is below the
  Erdős–Szekeres bound `4 ^ (k - 1)` as soon as `t ≥ 1`.
* For `F`: `F_gt_of_shift` (`m < F(n, α)` once `2 ^ (2 * m - t - 2) ≤ n` for a depth `t` with
  `(1 - α) binom m 2 + 1 ≤ binom (m - t) 2`), the closed form `F_gt_of_sqrt` (the depth
  `t = m - ⌈√(1 - α) m⌉ - 1`: `m < F(n, α)` once `2 ^ (m + ⌈√(1 - α) m⌉ - 1) ≤ n` and `⌈√(1 - α) m⌉ + 1 ≤ m`),
  and `F_ge_log_sqrt`: `⌊log n / log 2 / (1 + √(1 - α))⌋ ≤ F(n, α)` once `2 ^ ((⌈4 / α⌉ + 1) (1 + √(1 - α))) ≤ n`.
  In base 2 the constant `1 / (1 + √(1 - α))` is strictly larger than the Erdős–Szekeres constant `1 / 2` for
  every `α ∈ (0, 1/2)`.

* `F_gt_log_of_alpha`: strictly above Erdős–Szekeres: `log n / log 4 + 1 < F(n, α)` once
`2 ^ (4 (1 + √(1 - α)) / (1 - √(1 - α))) ≤ n`.
* `erdos_563_shift_bound`: five of these bounds in one statement.

The method stops where it does: at a depth `t` with `a ≤ binom (m - t) 2 ≤ b` the complete graph satisfies the
window of the "all-blue" leaf on every number of vertices, so no finite leaf bound exists there.  The mathematics is
elementary (Erdős–Szekeres and a recursion); no new mathematics is claimed beyond the statements.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ}

/-! ### The neighbourhood split -/

section Shift

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The neighbourhood split.  If every `k`-set of `S` (`2 ≤ k`) has between `a` and `b` edges and `v ∈ S`,
then the `(k - 1)`-sets of `S \ {v}` whose vertices are all neighbours of `v` have between `a - (k - 1)` and
`b - (k - 1)` edges, and the `(k - 1)`-sets of `S \ {v}` with no neighbour of `v` have between `a` and `b`
edges. -/
theorem window_shift_thm {S : Finset (Fin n)} {k a b : ℕ} (hk : 2 ≤ k) {v : Fin n} (hv : v ∈ S)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    (∀ Y ⊆ (S.erase v).filter (fun u => G.Adj v u), Y.card = k - 1 →
        a - (k - 1) ≤ edgeCount G Y ∧ edgeCount G Y ≤ b - (k - 1)) ∧
    ∀ Y ⊆ (S.erase v).filter (fun u => ¬ G.Adj v u), Y.card = k - 1 →
      a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b := by
  have hvY : ∀ Y ⊆ S.erase v, v ∉ Y := fun Y hY hmem => (Finset.notMem_erase v S) (hY hmem)
  have hcard : ∀ Y ⊆ S.erase v, Y.card = k - 1 → (insert v Y).card = k := by
    intro Y hY hYc
    rw [Finset.card_insert_of_notMem (hvY Y hY)]
    omega
  have hsub : ∀ Y ⊆ S.erase v, insert v Y ⊆ S := by
    intro Y hY u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hv
    · exact (Finset.erase_subset v S) (hY hu)
  constructor
  · intro Y hY hYc
    have hYsub : Y ⊆ S.erase v := Finset.Subset.trans hY (Finset.filter_subset _ _)
    have hAdj : ∀ u ∈ Y, G.Adj v u := fun u hu => (Finset.mem_filter.mp (hY hu)).2
    obtain ⟨h1, h2⟩ := hwin (insert v Y) (hsub Y hYsub) (hcard Y hYsub hYc)
    have he : edgeCount G (insert v Y) = edgeCount G Y + (k - 1) := by
      rw [edgeCount_eq_erase_add_nbrCount G (Finset.mem_insert_self v Y),
        Finset.erase_insert (hvY Y hYsub)]
      have hf : (insert v Y).filter (fun u => G.Adj v u) = Y := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨(rfl | hu), hadj⟩
          · exact absurd hadj (G.irrefl)
          · exact hu
        · intro hu
          exact ⟨Or.inr hu, hAdj u hu⟩
      unfold nbrCount
      rw [hf, hYc]
    omega
  · intro Y hY hYc
    have hYsub : Y ⊆ S.erase v := Finset.Subset.trans hY (Finset.filter_subset _ _)
    have hnon : ∀ u ∈ Y, ¬ G.Adj v u := fun u hu => (Finset.mem_filter.mp (hY hu)).2
    obtain ⟨h1, h2⟩ := hwin (insert v Y) (hsub Y hYsub) (hcard Y hYsub hYc)
    have he : edgeCount G (insert v Y) = edgeCount G Y := by
      rw [edgeCount_eq_erase_add_nbrCount G (Finset.mem_insert_self v Y),
        Finset.erase_insert (hvY Y hYsub)]
      have hf : (insert v Y).filter (fun u => G.Adj v u) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty]
        constructor
        · rintro ⟨(rfl | hu), hadj⟩
          · exact absurd hadj (G.irrefl)
          · exact hnon u hu hadj
        · exact fun h => h.elim
      unfold nbrCount
      rw [hf, Finset.card_empty, Nat.add_zero]
    omega

end Shift

/-! ### The leaf bound -/

/-- The number of edges does not decrease when the vertex set grows. -/
theorem edgeCount_le_of_subset {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)} (h : X ⊆ Y) :
    edgeCount G X ≤ edgeCount G Y := by
  classical
  rw [edgeCount_eq_card, edgeCount_eq_card]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
    Finset.Subset.trans (Finset.mem_filter.mp he).2 h⟩

/-- Leaf bound.  If every `k`-set of `S` has between `a` and `b` edges, with `1 ≤ a`, `b + 1 ≤ binom k 2` and
`b < binom l 2` for some `l ≤ k`, then `S` has fewer than `binom (k + l - 2) (k - 1)` vertices. -/
theorem card_lt_choose_of_window_thm (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {k a b l : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : b + 1 ≤ k.choose 2) (hlk : l ≤ k) (hbl : b < l.choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < (k + l - 2).choose (k - 1) := by
  classical
  have hl2 : 2 ≤ l := by
    by_contra h
    push Not at h
    have h0 : l.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  -- the bound is `binom (k' + (l' + 1)) (l' + 1)`
  have htop : k' + 1 + (l' + 2) - 2 = k' + (l' + 1) := by omega
  have hlo : l' + 2 - 1 = l' + 1 := by omega
  by_contra hcon
  push Not at hcon
  rw [htop, Nat.add_sub_cancel, Nat.choose_symm_add] at hcon
  have hcard : (l' + 2 + (k' + 1) - 2).choose (l' + 2 - 1) ≤ Fintype.card ↥(S : Set (Fin n)) := by
    rw [show l' + 2 + (k' + 1) - 2 = k' + (l' + 1) from by omega, hlo]
    simpa using hcon
  obtain ⟨X', hX'⟩ := es_aux_thm (l' + 2 + (k' + 1)) (l' + 2) (k' + 1) rfl ↥(S : Set (Fin n))
    (G.induce (S : Set (Fin n))) (by omega) (by omega) hcard
  have hX'S : ∀ x ∈ X'.image (Function.Embedding.subtype _), x ∈ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  rcases hX' with ⟨hc, hcl⟩ | ⟨hc, hind⟩
  · -- an l-clique: extend it to a k-set of S, which then has at least binom l 2 > b edges
    set C := X'.image (Function.Embedding.subtype _) with hCdef
    have hCc : C.card = l' + 2 := by
      rw [hCdef, Finset.card_image_of_injective _ (Function.Embedding.subtype _).injective, hc]
    have hCclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact SimpleGraph.induce_adj.mp (hcl x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h)))
    have hkS : k' + 1 ≤ S.card := by
      calc k' + 1 = (k' + 1).choose 1 := (Nat.choose_one_right _).symm
        _ = (k' + 1).choose k' := Nat.choose_symm_add.symm
        _ ≤ (k' + (l' + 1)).choose k' := Nat.choose_le_choose k' (by omega)
        _ = (k' + (l' + 1)).choose (l' + 1) := Nat.choose_symm_add
        _ ≤ S.card := by simpa using hcon
    have hZcard : k' + 1 - (l' + 2) ≤ (S \ C).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun x hx => hX'S x hx), hCc]
      omega
    obtain ⟨Z, hZS, hZc⟩ := Finset.exists_subset_card_eq (s := S \ C) (n := k' + 1 - (l' + 2)) hZcard
    have hZC : Disjoint C Z := Finset.disjoint_right.mpr fun z hzZ hzC =>
      (Finset.mem_sdiff.mp (hZS hzZ)).2 hzC
    have hYc : (C ∪ Z).card = k' + 1 := by
      rw [Finset.card_union_of_disjoint hZC, hCc, hZc]
      omega
    have hYS : C ∪ Z ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hX'S x hx
      · exact (Finset.mem_sdiff.mp (hZS hx)).1
    obtain ⟨h1, h2⟩ := hwin (C ∪ Z) hYS hYc
    have hle : (l' + 2).choose 2 ≤ edgeCount G (C ∪ Z) := by
      have hcl : edgeCount G C = C.card.choose 2 := edgeCount_eq_choose_two_of_clique hCclique
      rw [hCc] at hcl
      calc (l' + 2).choose 2 = edgeCount G C := hcl.symm
        _ ≤ edgeCount G (C ∪ Z) := edgeCount_le_of_subset Finset.subset_union_left
    omega
  · -- an independent k-set: no edges, but at least a ≥ 1 are required
    obtain ⟨h1, h2⟩ := hwin (X'.image (Function.Embedding.subtype _))
      (fun x hx => hX'S x hx) (by
        rw [Finset.card_image_of_injective _ (Function.Embedding.subtype _).injective, hc])
    rw [edgeCount_eq_zero_of_anti (fun x hx y hy hxy => by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact fun hadj => hind x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
        (SimpleGraph.induce_adj.mpr hadj))] at h1
    omega

/-! ### The leaf bound in closed form, and the sum over the paths -/

/-- The least `l` with `binom l 2 > b`, in closed form. -/
def leafSize (b : ℕ) : ℕ := (Nat.sqrt (8 * b + 1) + 3) / 2

theorem two_le_leafSize (b : ℕ) : 2 ≤ leafSize b := by
  unfold leafSize
  have h1 : 1 ≤ Nat.sqrt (8 * b + 1) := by
    have : 1 ≤ 8 * b + 1 := by omega
    calc 1 = Nat.sqrt 1 := by simp
      _ ≤ Nat.sqrt (8 * b + 1) := Nat.sqrt_le_sqrt this
  have h2 := Nat.div_add_mod (Nat.sqrt (8 * b + 1) + 3) 2
  have h3 : (Nat.sqrt (8 * b + 1) + 3) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The closed form gives an `l` with `binom l 2 > b`. -/
theorem leafSize_choose_two_gt_thm (b : ℕ) : b < (leafSize b).choose 2 := by
  obtain ⟨j, hj⟩ : ∃ j, leafSize b = j + 2 := ⟨leafSize b - 2, by have := two_le_leafSize b; omega⟩
  -- `8 · binom l 2 + 1 = (2l - 1)²` for `l = j + 2`
  have hkey : 8 * (leafSize b).choose 2 + 1 = (2 * leafSize b - 1) ^ 2 := by
    rw [hj]
    have h1 : 8 * (j + 2).choose 2 = 4 * ((j + 2) * (j + 1)) := by
      rw [← two_mul_choose_two j]
      ring
    have h2 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
    rw [h1, h2]
    ring
  -- `8 · binom (l - 1) 2 + 1 = (2l - 3)²` for `l = j + 3`
  have hsq : Nat.sqrt (8 * b + 1) ^ 2 ≤ 8 * b + 1 := Nat.sqrt_le' _
  have hlt : 8 * b + 1 < (Nat.sqrt (8 * b + 1) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hdm := Nat.div_add_mod (Nat.sqrt (8 * b + 1) + 3) 2
  have hmod : (Nat.sqrt (8 * b + 1) + 3) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hs1 : 1 ≤ Nat.sqrt (8 * b + 1) := by
    calc 1 = Nat.sqrt 1 := by simp
      _ ≤ Nat.sqrt (8 * b + 1) := Nat.sqrt_le_sqrt (by omega)
  have hdef : leafSize b = (Nat.sqrt (8 * b + 1) + 3) / 2 := rfl
  -- `2l ≥ s + 2`, so `2l - 1 ≥ s + 1`
  have hle : Nat.sqrt (8 * b + 1) + 1 ≤ 2 * leafSize b - 1 := by omega
  have hsq2 : (Nat.sqrt (8 * b + 1) + 1) ^ 2 ≤ (2 * leafSize b - 1) ^ 2 :=
    Nat.pow_le_pow_left hle 2
  generalize hX : (2 * leafSize b - 1) ^ 2 = X at hkey hsq2
  generalize hY : (Nat.sqrt (8 * b + 1) + 1) ^ 2 = Y at hsq2 hlt
  omega

/-- The closed form is the least such `l`: `binom (l - 1) 2 ≤ b`. -/
theorem leafSize_pred_choose_two_le_thm (b : ℕ) : ((leafSize b) - 1).choose 2 ≤ b := by
  rcases Nat.eq_or_lt_of_le (two_le_leafSize b) with h | h
  · rw [← h]
    norm_num
  · obtain ⟨j, hj⟩ : ∃ j, leafSize b = j + 3 := ⟨leafSize b - 3, by omega⟩
    have hkey : 8 * ((leafSize b) - 1).choose 2 + 1 = (2 * leafSize b - 3) ^ 2 := by
      rw [hj]
      have h1 : 8 * (j + 2).choose 2 = 4 * ((j + 2) * (j + 1)) := by
        rw [← two_mul_choose_two j]
        ring
      have h2 : 2 * (j + 3) - 3 = 2 * j + 3 := by omega
      rw [show j + 3 - 1 = j + 2 from by omega, h1, h2]
      ring
    have hsq : Nat.sqrt (8 * b + 1) ^ 2 ≤ 8 * b + 1 := Nat.sqrt_le' _
    have hdm := Nat.div_add_mod (Nat.sqrt (8 * b + 1) + 3) 2
    have hmod : (Nat.sqrt (8 * b + 1) + 3) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdef : leafSize b = (Nat.sqrt (8 * b + 1) + 3) / 2 := rfl
    have hle : 2 * leafSize b - 3 ≤ Nat.sqrt (8 * b + 1) := by omega
    have hsq2 : (2 * leafSize b - 3) ^ 2 ≤ Nat.sqrt (8 * b + 1) ^ 2 :=
      Nat.pow_le_pow_left hle 2
    generalize hX : (2 * leafSize b - 3) ^ 2 = X at hkey hsq2
    generalize hY : Nat.sqrt (8 * b + 1) ^ 2 = Y at hsq hsq2
    omega

theorem leafSize_mono {b b' : ℕ} (h : b ≤ b') : leafSize b ≤ leafSize b' := by
  unfold leafSize
  have h1 : Nat.sqrt (8 * b + 1) ≤ Nat.sqrt (8 * b' + 1) := Nat.sqrt_le_sqrt (by omega)
  omega

/-- A window whose upper end is below `binom k 2` has its leaf clique size at most `k`. -/
theorem leafSize_le_of_window {b k : ℕ} (hb : b + 1 ≤ k.choose 2) : leafSize b ≤ k := by
  by_contra h
  push Not at h
  have h1 : k ≤ (leafSize b) - 1 := by omega
  have h2 := leafSize_pred_choose_two_le_thm b
  have h3 := Nat.choose_le_choose 2 h1
  omega

/-- The leaf bound for leaves of `k` vertices and a window whose upper end is `b`. -/
def leafBound (k b : ℕ) : ℕ := (k + leafSize b - 2).choose (k - 1)

theorem leafBound_pos (k b : ℕ) (hk : 1 ≤ k) : 0 < leafBound k b := by
  unfold leafBound
  exact Nat.choose_pos (by have := two_le_leafSize b; omega)

theorem leafBound_mono {k : ℕ} {b b' : ℕ} (h : b ≤ b') : leafBound k b ≤ leafBound k b' := by
  unfold leafBound
  have h1 := leafSize_mono h
  exact Nat.choose_le_choose _ (by omega)

/-- The least total shift of a path with `r` red steps among at least `r` steps whose leaf has `k` vertices:
the `r` smallest shifts `k, k + 1, …, k + r - 1` add up to `r * k + r * (r - 1) / 2`. -/
def minShift (k r : ℕ) : ℕ := r * k + r * (r - 1) / 2

theorem minShift_succ (k r : ℕ) : minShift k (r + 1) = minShift k r + (k + r) := by
  unfold minShift
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have h2 : (r' + 2) * (r' + 1) = (r' + 1) * r' + 2 * (r' + 1) := by ring
    rw [show r' + 1 + 1 = r' + 2 from by omega, show r' + 2 - 1 = r' + 1 from by omega, h2,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), show r' + 1 - 1 = r' from by omega]
    have h3 : (r' + 2) * k = (r' + 1) * k + k := by ring
    omega

/-- The sum bound at depth `t` for leaves of `k` vertices and a window whose upper end is `b`: over the number
`r` of red steps, the leaf bound for the upper end `b` shifted by the least possible amount. -/
def sumBound (k t b : ℕ) : ℕ := ∑ r ∈ Finset.range (t + 1), t.choose r * leafBound k (b - minShift k r)

theorem sumBound_zero (k b : ℕ) : sumBound k 0 b = leafBound k b := by
  simp [sumBound, minShift]

theorem sumBound_pos (k t b : ℕ) (hk : 1 ≤ k) : 0 < sumBound k t b := by
  unfold sumBound
  have h0 : 0 < t.choose 0 * leafBound k (b - minShift k 0) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (leafBound_pos k _ hk)
  exact lt_of_lt_of_le h0 (Finset.single_le_sum
    (s := Finset.range (t + 1)) (f := fun r => t.choose r * leafBound k (b - minShift k r))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- The step of the sum bound: a red step shifts the upper end by the size of the parent, a blue step does not
shift it, and the numbers of paths are the binomial coefficients. -/
theorem sumBound_step (t K b : ℕ) :
    sumBound K t (b - (K + t)) + sumBound K t b ≤ sumBound K (t + 1) b := by
  have hmono : ∀ r ∈ Finset.range (t + 1),
      leafBound K (b - (K + t) - minShift K r) ≤ leafBound K (b - minShift K (r + 1)) := by
    intro r hr
    apply leafBound_mono
    have h1 : minShift K (r + 1) = minShift K r + (K + r) := minShift_succ K r
    have h2 : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    omega
  have hshift : sumBound K t (b - (K + t)) ≤
      ∑ r ∈ Finset.range (t + 1), t.choose r * leafBound K (b - minShift K (r + 1)) := by
    unfold sumBound
    exact Finset.sum_le_sum (fun r hr => Nat.mul_le_mul_left _ (hmono r hr))
  -- the Pascal identity
  have hident : (∑ r ∈ Finset.range (t + 1 + 1), (t + 1).choose r * leafBound K (b - minShift K r)) =
      (∑ r ∈ Finset.range (t + 1), t.choose r * leafBound K (b - minShift K (r + 1))) +
      ∑ r ∈ Finset.range (t + 1), t.choose r * leafBound K (b - minShift K r) := by
    rw [Finset.sum_range_succ' (fun r => (t + 1).choose r * leafBound K (b - minShift K r)) (t + 1)]
    simp only [Nat.choose_zero_right, one_mul]
    have hchoose : ∀ r ∈ Finset.range (t + 1),
        (t + 1).choose (r + 1) * leafBound K (b - minShift K (r + 1)) =
          (t.choose r + t.choose (r + 1)) * leafBound K (b - minShift K (r + 1)) := by
      intro r _
      rw [Nat.choose_succ_succ]
    rw [Finset.sum_congr rfl hchoose]
    simp only [add_mul, Finset.sum_add_distrib]
    -- the second sum is the first sum over all sizes minus its first term
    have hsplit : (∑ r ∈ Finset.range (t + 1), t.choose r * leafBound K (b - minShift K r)) =
        leafBound K (b - minShift K 0) +
        ∑ r ∈ Finset.range t, t.choose (r + 1) * leafBound K (b - minShift K (r + 1)) := by
      rw [Finset.sum_range_succ' (fun r => t.choose r * leafBound K (b - minShift K r)) t]
      simp only [Nat.choose_zero_right, Nat.one_mul]
      omega
    have hlast : t.choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [Finset.sum_range_succ (fun r => t.choose (r + 1) * leafBound K (b - minShift K (r + 1))),
      hlast, zero_mul, add_zero]
    omega
  unfold sumBound at *
  omega

/-! ### The recursion -/

/-- The shifted-window recursion.  If every `k`-set of `S` has between `a` and `b` edges, the largest total
shift `binom k 2 - binom (k - t) 2` of `t` steps stays below `a`, and the upper end `b` fits below
`binom (k - t) 2`, then `S` has fewer than `sumBound (k - t) t b` vertices. -/
theorem card_lt_sum_of_window_thm :
    ∀ (t k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a b : ℕ), 1 ≤ a → t + 2 ≤ k →
      k.choose 2 - (k - t).choose 2 + 1 ≤ a → b + 1 ≤ (k - t).choose 2 →
      (∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) →
      S.card < sumBound (k - t) t b := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro k G S a b ha htk hMa hMb hwin
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      rw [sumBound_zero]
      exact card_lt_choose_of_window_thm G (k := k) (l := leafSize b) (by omega) ha hMb
        (leafSize_le_of_window hMb) (leafSize_choose_two_gt_thm b) hwin
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rcases S.eq_empty_or_nonempty with hS0 | hSne
      · rw [hS0]
        exact lt_of_le_of_lt (Nat.zero_le _) (sumBound_pos _ _ _ (by omega))
      · obtain ⟨v, hv⟩ := hSne
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'2 : 2 ≤ k' + 1 := by omega
        obtain ⟨hshiftR, hshiftB⟩ := window_shift_thm G hk'2 hv hwin
        have hunion : ((S.erase v).filter (fun u => G.Adj v u) ∪
            (S.erase v).filter (fun u => ¬ G.Adj v u)) = S.erase v := by
          ext u
          by_cases hadj : G.Adj v u
          · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            tauto
          · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            tauto
        have hdisj : Disjoint ((S.erase v).filter (fun u => G.Adj v u))
            ((S.erase v).filter (fun u => ¬ G.Adj v u)) := by
          rw [Finset.disjoint_left]
          intro u huA huB
          exact (Finset.mem_filter.mp huB).2 (Finset.mem_filter.mp huA).2
        have hAB : ((S.erase v).filter (fun u => G.Adj v u)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = (S.erase v).card := by
          calc ((S.erase v).filter (fun u => G.Adj v u)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card =
              (((S.erase v).filter (fun u => G.Adj v u) ∪
                (S.erase v).filter (fun u => ¬ G.Adj v u)).card) :=
              (Finset.card_union_of_disjoint hdisj).symm
            _ = (S.erase v).card := by rw [hunion]
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
        have hScard : S.card = ((S.erase v).filter (fun u => G.Adj v u)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card + 1 := by
          rw [hAB, Finset.card_erase_of_mem hv]
          omega
        -- the parameters of the two children, at depth t' and size k'
        rw [show k' + 1 - (t' + 1) = k' - t' from by omega] at hMb hMa
        rw [choose_two_succ k'] at hMa
        simp only [Nat.add_sub_cancel] at hshiftR hshiftB
        have hch : (k' - t').choose 2 ≤ k'.choose 2 := Nat.choose_le_choose 2 (by omega)
        have haR : 1 ≤ a - k' := by omega
        have htk' : t' + 2 ≤ k' := by omega
        have hMaR : k'.choose 2 - (k' - t').choose 2 + 1 ≤ a - k' := by omega
        have hMbR : b - k' + 1 ≤ (k' - t').choose 2 := by omega
        have hMaB : k'.choose 2 - (k' - t').choose 2 + 1 ≤ a := by omega
        have hMbB : b + 1 ≤ (k' - t').choose 2 := by omega
        have hA := ih t' (Nat.lt_succ_self t') k' G ((S.erase v).filter (fun u => G.Adj v u))
          (a - k') (b - k') haR htk' hMaR hMbR hshiftR
        have hB := ih t' (Nat.lt_succ_self t') k' G ((S.erase v).filter (fun u => ¬ G.Adj v u))
          a b ha htk' hMaB hMbB hshiftB
        have hstep := sumBound_step t' (k' - t') b
        rw [show k' - t' + t' = k' from by omega] at hstep
        rw [show k' + 1 - (t' + 1) = k' - t' from by omega]
        omega

/-- The readable form of the recursion: `S` has fewer than `2 ^ (2 * k - t - 2)` vertices, which for `t ≥ 1` is
below the Erdős–Szekeres bound `4 ^ (k - 1)`. -/
theorem card_lt_two_pow_of_window_thm (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k t a b : ℕ)
    (ha : 1 ≤ a) (htk : t + 2 ≤ k) (hMa : k.choose 2 - (k - t).choose 2 + 1 ≤ a)
    (hMb : b + 1 ≤ (k - t).choose 2)
    (hwin : ∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) :
    S.card < 2 ^ (2 * k - t - 2) := by
  have hl := leafSize_le_of_window (k := k - t) hMb
  have h1 : sumBound (k - t) t b ≤ 2 ^ t * 2 ^ (2 * (k - t) - 2) := by
    unfold sumBound
    calc ∑ r ∈ Finset.range (t + 1), t.choose r * leafBound (k - t) (b - minShift (k - t) r)
        ≤ ∑ r ∈ Finset.range (t + 1),
            t.choose r * ((2 * (k - t) - 2).choose (k - t - 1)) := by
          apply Finset.sum_le_sum
          intro r _
          apply Nat.mul_le_mul_left
          have hlm := leafSize_mono (Nat.sub_le b (minShift (k - t) r))
          unfold leafBound
          calc (k - t + leafSize (b - minShift (k - t) r) - 2).choose (k - t - 1)
              ≤ (k - t + (k - t) - 2).choose (k - t - 1) := Nat.choose_le_choose _ (by omega)
            _ = (2 * (k - t) - 2).choose (k - t - 1) := by congr 1; omega
      _ = (∑ r ∈ Finset.range (t + 1), t.choose r) * ((2 * (k - t) - 2).choose (k - t - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ = 2 ^ t * ((2 * (k - t) - 2).choose (k - t - 1)) := by rw [Nat.sum_range_choose]
      _ ≤ 2 ^ t * 2 ^ (2 * (k - t) - 2) :=
          Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have h2 := card_lt_sum_of_window_thm t k G S a b ha htk hMa hMb hwin
  have h3 : 2 * k - t - 2 = t + (2 * (k - t) - 2) := by omega
  rw [h3, pow_add]
  omega

/-! ### The lower bounds on `F` -/

/-- `m < 2 ^ m`. -/
theorem lt_two_pow_self (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc m + 1 < 2 ^ m + 1 := by omega
      _ ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega

/-- The lower bound for `F`: if `(1 - α) binom m 2 + 1 ≤ binom (m - t) 2` and `2 ^ (2 * m - t - 2) ≤ n`, then
`m < F(n, α)`.  The depth `t` satisfies `t + 2 ≤ m`; the largest admissible `t` is the one to use. -/
theorem F_gt_of_shift_thm (m t : ℕ) (α : ℝ) (hα : 0 ≤ α) (htk : t + 2 ≤ m)
    (hC : (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((m - t).choose 2 : ℝ))
    (hn : 2 ^ (2 * m - t - 2) ≤ n) : m < F n α := by
  classical
  rw [F_lt_iff]
  intro G hG
  -- the integers of the `α`-window of size `m` lie in `[f + 1, C - f - 1]`, where `f = ⌊α C⌋`, `C = binom m 2`
  have hfle : ((Nat.floor (α * (m.choose 2 : ℝ)) : ℕ) : ℝ) ≤ α * (m.choose 2 : ℝ) :=
    Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _))
  have hflt : α * (m.choose 2 : ℝ) < ((Nat.floor (α * (m.choose 2 : ℝ)) : ℕ) : ℝ) + 1 := by
    have h1 := Nat.lt_floor_add_one (α * (m.choose 2 : ℝ))
    exact_mod_cast h1
  -- the window on the `m`-sets of `G`
  have hwin : ∀ W : Finset (Fin n), W.card = m →
      Nat.floor (α * (m.choose 2 : ℝ)) + 1 ≤ edgeCount G W ∧
        edgeCount G W ≤ m.choose 2 - (Nat.floor (α * (m.choose 2 : ℝ)) + 1) := by
    intro W hW
    exact edgeCount_in_window_of_balanced (m := m) (a := Nat.floor (α * (m.choose 2 : ℝ)) + 1)
      (b := m.choose 2 - (Nat.floor (α * (m.choose 2 : ℝ)) + 1)) (by omega)
      (fun e he => by
        obtain ⟨h1, h2⟩ := window_of_alpha m α hα e he
        have h3 : e + Nat.floor (α * (m.choose 2 : ℝ)) + 1 ≤ m.choose 2 := by omega
        omega)
      hG W hW
  -- `m < n`: the threshold `2 ^ (2m - t - 2)` exceeds `m`
  have hm_n : m < n := by
    have h1 : m < 2 ^ m := lt_two_pow_self m
    have h2 : 2 ^ m ≤ 2 ^ (2 * m - t - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- `f + 1 ≤ C`: otherwise no `m`-set can carry the window
  have hfC : Nat.floor (α * (m.choose 2 : ℝ)) + 1 ≤ m.choose 2 := by
    by_contra h
    push Not at h
    obtain ⟨W, -, hWm⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := m)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact le_of_lt hm_n)
    obtain ⟨h1, h2⟩ := hwin W hWm
    have h4 := edgeCount_le_choose_two G W
    rw [hWm] at h4
    omega
  -- so the upper end of the window fits below `binom (m - t) 2`
  have hCk : m.choose 2 - Nat.floor (α * (m.choose 2 : ℝ)) ≤ (m - t).choose 2 := by
    have h2 : (((m.choose 2 - Nat.floor (α * (m.choose 2 : ℝ)) : ℕ) : ℝ)) ≤
        (((m - t).choose 2 : ℕ) : ℝ) := by
      have h5 : ((m.choose 2 - Nat.floor (α * (m.choose 2 : ℝ)) : ℕ) : ℝ) =
          (m.choose 2 : ℝ) - ((Nat.floor (α * (m.choose 2 : ℝ)) : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      rw [h5]
      rw [show (1 - α) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - α * (m.choose 2 : ℝ) from by ring] at hC
      linarith
    exact_mod_cast h2
  have hMb : m.choose 2 - (Nat.floor (α * (m.choose 2 : ℝ)) + 1) + 1 ≤ (m - t).choose 2 := by
    have h1 := Nat.sub_add_cancel hfC
    omega
  have hcard := card_lt_two_pow_of_window_thm G (Finset.univ : Finset (Fin n)) m t
    (Nat.floor (α * (m.choose 2 : ℝ)) + 1) (m.choose 2 - (Nat.floor (α * (m.choose 2 : ℝ)) + 1))
    (by omega) htk (by omega) hMb (fun Y _ hY => hwin Y hY)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- The depth of the closed form, rewritten: `m - q - 1 = m - (q + 1)`. -/
theorem sub_sub_one_eq (m q : ℕ) : m - q - 1 = m - (q + 1) := Nat.sub_sub m q 1

/-- If `q + 1 ≤ m` then `m - (m - (q + 1)) = q + 1`. -/
theorem sub_sub_cancel (m q : ℕ) (h : q + 1 ≤ m) : m - (m - (q + 1)) = q + 1 := by omega

/-- The closed form: with `q = ⌈√(1 - α) m⌉`, the depth `t = m - q - 1` is admissible, so `m < F(n, α)` once
`q + 1 ≤ m` and `2 ^ (m + q - 1) ≤ n`. -/
theorem F_gt_of_sqrt_thm (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2) (hm : 2 ≤ m)
    (hq : Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) + 1 ≤ m)
    (hn : 2 ^ (m + Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) - 1) ≤ n) : m < F n α := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) := ⟨_, rfl⟩
  rw [← hqdef] at hq hn
  have hρ2 : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  have hρpos : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr (by linarith)
  have hρge : 0 ≤ Real.sqrt (1 - α) := le_of_lt hρpos
  have hqrt : (7 : ℝ) / 10 < Real.sqrt (1 - α) := by
    have h1 : Real.sqrt (1 / 2) < Real.sqrt (1 - α) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h2 : (7 : ℝ) / 10 < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hqge : Real.sqrt (1 - α) * (m : ℝ) ≤ (q : ℝ) := by
    rw [hqdef]
    exact Nat.le_ceil _
  have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have hprod : (Real.sqrt (1 - α) * (m : ℝ)) ^ 2 = (1 - α) * (m : ℝ) ^ 2 := by rw [mul_pow, hρ2]
  -- `q (q + 1) ≥ (ρ m) (ρ m + 1) = (1 - α) m² + ρ m`
  have hqq : (1 - α) * (m : ℝ) ^ 2 + Real.sqrt (1 - α) * (m : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) := by
    have hsum0 : 0 ≤ (q : ℝ) + Real.sqrt (1 - α) * (m : ℝ) := by positivity
    have hds : 0 ≤ ((q : ℝ) - Real.sqrt (1 - α) * (m : ℝ)) * ((q : ℝ) + Real.sqrt (1 - α) * (m : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hqge) hsum0
    nlinarith
  -- `m (ρ + (1 - α)) ≥ 1.2 m ≥ 2.4 > 2`: the "+ 1" of the threshold
  have hpa : (7 : ℝ) / 10 * (m : ℝ) ≤ Real.sqrt (1 - α) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt hqrt) (by exact_mod_cast Nat.zero_le m)
  have hhalf : (1 / 2 : ℝ) * (m : ℝ) ≤ (1 - α) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast Nat.zero_le m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- hence `(1 - α) binom m 2 + 1 ≤ binom (q + 1) 2`
  have hC : (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((q + 1 : ℕ)).choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    nlinarith
  have hqpos : 1 ≤ q := by
    rw [hqdef]
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  have ht1 : m - (m - q - 1) = q + 1 := by
    rw [sub_sub_one_eq, sub_sub_cancel m q (by omega)]
  apply F_gt_of_shift_thm m (m - q - 1) α hα
  · omega
  · rw [ht1]
    exact hC
  · have hexp : 2 * m - (m - q - 1) - 2 = m + q - 1 := by
      rw [sub_sub_one_eq, Nat.two_mul, Nat.add_sub_assoc (by omega), sub_sub_cancel m q (by omega)]
      omega
    rw [hexp]
    exact hn

/-- The log form: `⌊log n / log 2 / (1 + √(1 - α))⌋ ≤ F(n, α)` once `2 ^ ((⌈4 / α⌉ + 1) (1 + √(1 - α))) ≤ n`.
In base 2 the constant `1 / (1 + √(1 - α))` is strictly larger than `1 / 2` for every `α ∈ (0, 1/2)`. -/
theorem F_ge_log_sqrt_thm (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n) :
    Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) ≤ F n α := by
  have hρ2 : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  have hρpos : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr (by linarith)
  have hρlt : Real.sqrt (1 - α) < 1 := by
    have h1 : Real.sqrt (1 - α) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rwa [Real.sqrt_one] at h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < 1 + Real.sqrt (1 - α) := by linarith
  -- `n ≥ 1`, and the logarithm of the threshold
  have hthr : 1 ≤ (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hn1 : 1 ≤ n := by exact_mod_cast le_trans hthr hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hlogn : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α)) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_rpow (by norm_num)]
    exact (Real.log_le_log_iff (by positivity) hnpos).2 hn
  have hL : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α)) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact hlogn
  have hx : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) ≤ Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α)) := by
    rw [le_div_iff₀ hsum]
    exact hL
  -- the candidate `m`, its leaf size `q`, and the threshold `⌈4 / α⌉ + 1`
  obtain ⟨m, hmdef⟩ : ∃ m, m = Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) := ⟨_, rfl⟩
  -- `⌈4 / α⌉ + 1 ≤ m`, `m ≤ log n / log 2 / (1 + ρ)`, hence `m (1 + ρ) ≤ log n / log 2`
  have hmM : Nat.ceil (4 / α) + 1 ≤ m := by
    rw [hmdef]
    exact Nat.le_floor hx
  have hmle : (m : ℝ) ≤ Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α)) := by
    rw [hmdef]
    exact Nat.floor_le (by positivity)
  have hmL : (m : ℝ) * (1 + Real.sqrt (1 - α)) ≤ Real.log n / Real.log 2 := by
    rw [← le_div_iff₀ hsum]
    exact hmle
  have hMreal : (4 / α : ℝ) < (m : ℝ) := by
    have h1 : (4 / α : ℝ) < ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) := by
      have h2 := Nat.lt_of_ceil_lt (Nat.lt_succ_self (Nat.ceil (4 / α)))
      exact_mod_cast h2
    have h3 : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
    linarith
  have h4pos : 0 < (4 / α : ℝ) := by positivity
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ Nat.ceil (4 / α) := Nat.one_le_ceil_iff.mpr h4pos
    omega
  have hma : 4 < (m : ℝ) * α := by
    have hda : (4 / α : ℝ) * α = 4 := by field_simp
    nlinarith
  -- `m (1 - ρ) (1 + ρ) = m α > 4` and `1 + ρ < 2`: so `m (1 - ρ) > 2`, i.e. `ρ m < m - 2`
  have hmr : Real.sqrt (1 - α) * (m : ℝ) < (m : ℝ) - 2 := by
    -- `x = m (1 - ρ)`: `x (1 + ρ) = m α > 4` and `x (1 - ρ) ≥ 0`, so `2 x > 4`
    have h1 : (m : ℝ) * (1 - Real.sqrt (1 - α)) * (1 + Real.sqrt (1 - α)) = (m : ℝ) * α := by
      calc (m : ℝ) * (1 - Real.sqrt (1 - α)) * (1 + Real.sqrt (1 - α)) =
          (m : ℝ) * (1 - Real.sqrt (1 - α) ^ 2) := by ring
        _ = (m : ℝ) * α := by rw [hρ2]; ring
    have h2 : 0 ≤ (m : ℝ) * (1 - Real.sqrt (1 - α)) := mul_nonneg (by positivity) (by linarith)
    have h4 : (m : ℝ) * (1 - Real.sqrt (1 - α)) * (1 - Real.sqrt (1 - α)) ≥ 0 :=
      mul_nonneg h2 (by linarith)
    have h5 : (2 : ℝ) * ((m : ℝ) * (1 - Real.sqrt (1 - α))) =
        (m : ℝ) * α + (m : ℝ) * (1 - Real.sqrt (1 - α)) * (1 - Real.sqrt (1 - α)) := by
      rw [← h1]; ring
    have h6 : (2 : ℝ) * ((m : ℝ) * (1 - Real.sqrt (1 - α))) > 4 := by linarith
    have h7 : (m : ℝ) * (1 - Real.sqrt (1 - α)) = (m : ℝ) - Real.sqrt (1 - α) * (m : ℝ) := by ring
    rw [h7] at h6
    linarith
  have hq1 : q + 1 ≤ m := by
    have h1 : Real.sqrt (1 - α) * (m : ℝ) ≤ (((m - 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hm2]
      exact le_of_lt hmr
    have h2 : q ≤ m - 2 := by
      rw [hqdef]
      exact Nat.ceil_le.mpr h1
    omega
  -- `2 ^ (m + q - 1) ≤ n`
  have hqlt : (q : ℝ) ≤ Real.sqrt (1 - α) * (m : ℝ) + 1 := by
    have h1 : q ≤ Nat.floor (Real.sqrt (1 - α) * (m : ℝ)) + 1 := by
      rw [hqdef]
      exact Nat.ceil_le_floor_add_one _
    have h2 : ((Nat.floor (Real.sqrt (1 - α) * (m : ℝ)) : ℕ) : ℝ) ≤ Real.sqrt (1 - α) * (m : ℝ) :=
      Nat.floor_le (by positivity)
    have h3 : (q : ℝ) ≤ ((Nat.floor (Real.sqrt (1 - α) * (m : ℝ)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  have hexp : 2 ^ (m + q - 1) ≤ n := by
    have hqpos : 1 ≤ q := by
      rw [hqdef]
      exact Nat.one_le_ceil_iff.mpr (by positivity)
    have hle : (((m + q - 1 : ℕ) : ℝ)) ≤ Real.log n / Real.log 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    have hle' : m + q - 1 ≤ Nat.floor (Real.log n / Real.log 2) := Nat.le_floor hle
    have h2 : ((2 ^ Nat.floor (Real.log n / Real.log 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.log n / Real.log 2) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have h3 : (2 : ℝ) ^ (Real.log n / Real.log 2) = (n : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h4 : Real.log 2 * (Real.log (n : ℝ) / Real.log 2) = Real.log (n : ℝ) := by
        field_simp
      rw [h4, Real.exp_log hnpos]
    calc 2 ^ (m + q - 1) ≤ 2 ^ Nat.floor (Real.log n / Real.log 2) := Nat.pow_le_pow_right (by omega) hle'
      _ ≤ n := by exact_mod_cast le_trans h2 (le_of_eq h3)
  rw [hqdef] at hq1 hexp
  have hmain := F_gt_of_sqrt_thm m α (le_of_lt hα) hαhalf hm2 hq1 hexp
  rw [← hmdef]
  exact le_of_lt hmain

/-- Strictly above Erdős–Szekeres: for `0 < α < 1/2`, once `2 ^ (4 (1 + √(1 - α)) / (1 - √(1 - α))) ≤ n`, the
bound of `F_ge_log_sqrt` exceeds the classical lower bound `log n / log 4` by more than `1`.  The threshold is
explicit. -/
theorem F_gt_log_of_alpha_thm (n : ℕ) (α : ℝ) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hn : (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) ≤ n) :
    Real.log n / Real.log 4 + 1 < (F n α : ℝ) := by
  have hρ2 : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  have hρlt : Real.sqrt (1 - α) < 1 := by
    have h1 : Real.sqrt (1 - α) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rwa [Real.sqrt_one] at h1
  have hρpos : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr (by linarith)
  have hqrt : (1 : ℝ) / 4 < Real.sqrt (1 - α) := by
    have h1 : Real.sqrt (1 / 2) < Real.sqrt (1 - α) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h2 : (1 : ℝ) / 4 < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hsum : 0 < 1 + Real.sqrt (1 - α) := by linarith
  have hdiff : 0 < 1 - Real.sqrt (1 - α) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h1 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_pow]
    norm_num
  -- `n ≥ 1`, and `L := log n / log 2` satisfies `4 (1 + ρ) ≤ L (1 - ρ)`
  have hthr : 1 ≤ (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hn1 : 1 ≤ n := by exact_mod_cast le_trans hthr hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hL : 4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α)) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_rpow (by norm_num)]
    exact (Real.log_le_log_iff (by positivity) hnpos).2 hn
  have hL' : 4 * (1 + Real.sqrt (1 - α)) ≤
      (Real.log (n : ℝ) / Real.log 2) * (1 - Real.sqrt (1 - α)) := (div_le_iff₀ hdiff).mp hL
  -- the threshold of `F_ge_log_sqrt` is below this one
  have hkey : (1 + Real.sqrt (1 - α)) / α = 1 / (1 - Real.sqrt (1 - α)) := by
    rw [div_eq_div_iff (by linarith : (α : ℝ) ≠ 0) (by linarith : (1 : ℝ) - Real.sqrt (1 - α) ≠ 0)]
    nlinarith
  have hle : (4 / α + 2 : ℝ) * (1 + Real.sqrt (1 - α)) ≤
      4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α)) := by
    calc (4 / α + 2 : ℝ) * (1 + Real.sqrt (1 - α)) ≤
        4 * (1 + Real.sqrt (1 - α)) * (1 + Real.sqrt (1 - α)) / α := by
          field_simp [ne_of_gt hα]
          nlinarith
      _ = 4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α)) := by
          rw [mul_div_assoc, hkey, mul_one_div]
  have hM : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α)) ≤ Real.log (n : ℝ) / Real.log 2 := by
    -- `⌈4 / α⌉ ≤ 4 / α + 1`
    have h1 : ((Nat.ceil (4 / α) : ℕ) : ℝ) ≤ 4 / α + 1 := by
      have h2 := Nat.ceil_le_floor_add_one (4 / α : ℝ)
      have h3 : ((Nat.floor (4 / α : ℝ) : ℕ) : ℝ) ≤ 4 / α := Nat.floor_le (by positivity)
      have h4 : ((Nat.ceil (4 / α) : ℕ) : ℝ) ≤ ((Nat.floor (4 / α : ℝ) : ℕ) : ℝ) + 1 := by
        exact_mod_cast h2
      linarith
    have h2 : ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) ≤ 4 / α + 2 := by push_cast; linarith
    calc ((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α)) ≤
        (4 / α + 2 : ℝ) * (1 + Real.sqrt (1 - α)) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ 4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α)) := hle
      _ ≤ Real.log (n : ℝ) / Real.log 2 := (div_le_iff₀ hdiff).mpr hL'
  have hX : (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n := by
    have h1 : (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤
        (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hM
    have h2 : (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log 2) = (n : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h4 : Real.log 2 * (Real.log (n : ℝ) / Real.log 2) = Real.log (n : ℝ) := by field_simp
      rw [h4, Real.exp_log hnpos]
    rw [h2] at h1
    exact h1
  have hmain := F_ge_log_sqrt_thm n α hα hαhalf hX
  have h6 : ((Nat.floor (Real.log (n : ℝ) / Real.log 2 / (1 + Real.sqrt (1 - α))) : ℕ) : ℝ) ≤ (F n α : ℝ) := by
    exact_mod_cast hmain
  -- `L / 2 + 2 ≤ L / (1 + ρ) < ⌊L / (1 + ρ)⌋ + 1`, hence `L / 2 + 1 < ⌊L / (1 + ρ)⌋ ≤ F n α`
  have hkey2 : Real.log (n : ℝ) / Real.log 4 + 1 = (Real.log (n : ℝ) / Real.log 2) / 2 + 1 := by
    rw [hlog4, div_div]
    ring
  rw [hkey2]
  have h7 := Nat.lt_floor_add_one (Real.log (n : ℝ) / Real.log 2 / (1 + Real.sqrt (1 - α)))
  -- `(L / 2 + 2) (1 + ρ) ≤ L`
  have h8 : ((Real.log (n : ℝ) / Real.log 2) / 2 + 2) * (1 + Real.sqrt (1 - α)) ≤
      Real.log (n : ℝ) / Real.log 2 := by
    have h9 : ((Real.log (n : ℝ) / Real.log 2) / 2) * (1 + Real.sqrt (1 - α)) =
        ((Real.log (n : ℝ) / Real.log 2) * (1 + Real.sqrt (1 - α))) / 2 := by ring
    have h10 : (Real.log (n : ℝ) / Real.log 2) * (1 + Real.sqrt (1 - α)) +
        (Real.log (n : ℝ) / Real.log 2) * (1 - Real.sqrt (1 - α)) = 2 * (Real.log (n : ℝ) / Real.log 2) := by
      ring
    rw [add_mul, h9]
    linarith
  have h8' : (Real.log (n : ℝ) / Real.log 2) / 2 + 2 ≤
      Real.log (n : ℝ) / Real.log 2 / (1 + Real.sqrt (1 - α)) := by
    rw [le_div_iff₀ hsum]
    exact h8
  linarith

/-- Five of the bounds in one statement: the power bound on vertex sets, the bound for `F` at a given
depth, its closed form, the log form, and the comparison with Erdős–Szekeres. -/
theorem erdos_563_shift_bound_thm :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k t a b : ℕ), 1 ≤ a → t + 2 ≤ k →
        k.choose 2 - (k - t).choose 2 + 1 ≤ a → b + 1 ≤ (k - t).choose 2 →
        (∀ Y ⊆ S, Y.card = k → a ≤ edgeCount G Y ∧ edgeCount G Y ≤ b) → S.card < 2 ^ (2 * k - t - 2)) ∧
    (∀ (n m t : ℕ) (α : ℝ), 0 ≤ α → t + 2 ≤ m →
        (1 - α) * (m.choose 2 : ℝ) + 1 ≤ ((m - t).choose 2 : ℝ) → 2 ^ (2 * m - t - 2) ≤ n → m < F n α) ∧
    (∀ (n m : ℕ) (α : ℝ), 0 ≤ α → α < 1 / 2 → 2 ≤ m → Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) + 1 ≤ m →
        2 ^ (m + Nat.ceil (Real.sqrt (1 - α) * (m : ℝ)) - 1) ≤ n → m < F n α) ∧
    (∀ (n : ℕ) (α : ℝ), 0 < α → α < 1 / 2 →
        (2 : ℝ) ^ (((Nat.ceil (4 / α) + 1 : ℕ) : ℝ) * (1 + Real.sqrt (1 - α))) ≤ n →
        Nat.floor (Real.log n / Real.log 2 / (1 + Real.sqrt (1 - α))) ≤ F n α) ∧
    ∀ (n : ℕ) (α : ℝ), 0 < α → α < 1 / 2 →
      (2 : ℝ) ^ (4 * (1 + Real.sqrt (1 - α)) / (1 - Real.sqrt (1 - α))) ≤ n →
        Real.log n / Real.log 4 + 1 < (F n α : ℝ) :=
  ⟨fun _n G S k t a b ha htk hMa hMb hwin =>
      card_lt_two_pow_of_window_thm G S k t a b ha htk hMa hMb hwin,
    fun _n m t α hα htk hC hn => F_gt_of_shift_thm m t α hα htk hC hn,
    fun _n m α hα hαhalf hm hq hn => F_gt_of_sqrt_thm m α hα hαhalf hm hq hn,
    fun n α hα hαhalf hn => F_ge_log_sqrt_thm n α hα hαhalf hn,
    fun n α hα hαhalf hn => F_gt_log_of_alpha_thm n α hα hαhalf hn⟩

end Erdos563Struct

end
