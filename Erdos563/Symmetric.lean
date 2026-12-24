module

public import Erdos563.Propagation

/-!
# The symmetric window on an even number of vertices: the exact death size (Erdős #563)

For an odd `D = 2k + 1` (`k ≥ 1`) put `α₀ = (D - 1)/(2D) = k/(2k + 1)` and `m = D + 1 = 2k + 2`.  The
`α₀`-window of size `m` is the interval of integers `[a, b] = [k² + k + 1, k² + 2k]`, because
`α₀ * binom m 2 = k(k + 1) = a - 1` and `(1 - α₀) * binom m 2 = (k + 1)² = b + 1`.  It is symmetric,
`a + b = binom m 2`, so swapping the colours changes nothing, and the propagated windows stay symmetric:
`winLo + winHi = binom (m + i) 2` at every size.

* `winLo_symmetric`, `winHi_symmetric`: the closed forms of the two ends for `0 ≤ i ≤ 2k`.  With `t = i / 2`
  and `u = k + t + 1` the lower end is `u² - u + t + 1` at the sizes `m + 2t` and `u² + t + 1` at the sizes
  `m + 2t + 1`, and the upper end is `binom (m + i) 2` minus it.  The window has `k - t` integers at the
  sizes `m + 2t` and `m + 2t + 1`: it loses one integer every two sizes.
* `symmetric_window_alive`: the window is non-empty for `i ≤ 2k - 1`.
* `symmetric_window_death`: at `i = 2k`, the size `4k + 2 = 2D`, it is empty, by exactly one:
  `winHi + 1 = winLo`.  The `(D, 2D)` observation of v0.1.1 (a script had checked it for odd `D ≤ 399`)
  is a theorem for every odd `D`.
* `F_ge_of_symmetric_window`: `2k + 3 ≤ F n α` for `4k + 2 ≤ n` and `k/(2k + 1) ≤ α`, i.e. `D + 2 ≤ F(n, α)`
  for `n ≥ 2D`.  A lower bound on `F` that grows with `n` (it is `n/2 + 2` at `n = 4k + 2`) where the
  Erdős–Szekeres bound gives `log n / log 4` (`symmetric_window_beats_ramsey`).  At `D = 1, 5, 15, 21` it is
  the instance `three_le_F`, `seven_le_F_of_two_fifths`, `seventeen_le_F`, `twentythree_le_F` of the earlier
  files; at `D = 11` it is `13 ≤ F(n, α)` for `n ≥ 22`, `α ≥ 5/11` (the threshold of `thirteen_le_F` lowered
  from `7/15` to `5/11`); `D = 17` gives `19 ≤ F(n, α)` for `n ≥ 34`, `α ≥ 8/17`.
* `F_ge_of_floor`: the same bound with the parameter read off from `α` (every `α < 1/2`):
  `2k' + 1 ≤ F n α` for `k' ≤ (1 - α)/(1 - 2α)`, `n ≥ 4k' - 2`; with `k' = ⌊(1 - α)/(1 - 2α)⌋` this is
  `2⌊(1 - α)/(1 - 2α)⌋ + 1 ≤ F(n, α)`, tight at `α = 0, 1/3, 2/5, 5/11, 7/15, 10/21` against the instances.
* `erdos_563_uniform_window_bound`: five of these in one statement (`symmetric_window_death`,
  `symmetric_window_alive`, `F_ge_of_symmetric_window`, `F_ge_of_floor`, `symmetric_window_beats_ramsey`);
  the two closed forms and `F_ge_of_floor_exact` are stated on their own.

The proofs are arithmetic.  Each step of the two recursions is a division, and the dividend is written as
`quotient * divisor + remainder` with `0 ≤ remainder < divisor` (`winLo_step_of_eq`, `winHi_step_of_eq`);
the identities are polynomial identities in `k` and `t`, closed by `ring`.

No bound with a general dependence on `α` beyond this family is claimed: the classical graph
discrepancy results (Erdős–Spencer 1971; Erdős–Goldberg–Pach–Spencer 1988) give `F(n, α) = Ω((1 - 2α)⁻²)`
for `n` large enough and are stronger in `α`; they are not formalised here and give no explicit value at
these `(n, α)`.  The asymptotic statement `erdos_563` is not touched.
-/

@[expose] public section

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-! ### One step of each recursion -/

/-- One step of `winLo`.  If `winLo m a i = L`, `s = m + i - 1` and the dividend of the division is
`Q * s + r` with `r < s` (written without subtraction as `(s + 2) * L + s = Q * s + r + 1`), then
`winLo m a (i + 1) = Q`. -/
theorem winLo_step_of_eq (m a i L Q r s : ℕ) (hs : 1 ≤ s) (hm : m + i - 1 = s) (hL : winLo m a i = L)
    (h : (s + 2) * L + s = Q * s + r + 1) (hr : r + 1 ≤ s) : winLo m a (i + 1) = Q := by
  have hstep : winLo m a (i + 1) =
      ((m + i + 1) * winLo m a i + (m + i - 1) - 1) / (m + i - 1) := rfl
  rw [hstep, hL]
  have hnum : (m + i + 1) * L + (m + i - 1) - 1 = Q * s + r := by
    have hm2 : m + i + 1 = s + 2 := by omega
    rw [hm2, hm]
    omega
  rw [hnum, hm, Nat.add_comm, Nat.mul_comm Q s, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- One step of `winHi`.  If `winHi m b i = U`, `s = m + i - 1` and the dividend is `Q * s + (r - c)`
with `c ≤ r` and `r - c < s` (written as `(s + 2) * U + c = Q * s + r` and `r + 1 ≤ s + c`), then
`winHi m b (i + 1) = Q`. -/
theorem winHi_step_of_eq (m b i U Q r s c : ℕ) (hs : 1 ≤ s) (hm : m + i - 1 = s) (hU : winHi m b i = U)
    (h : (s + 2) * U + c = Q * s + r) (hc : c ≤ r) (hr : r + 1 ≤ s + c) : winHi m b (i + 1) = Q := by
  have hstep : winHi m b (i + 1) = (m + i + 1) * winHi m b i / (m + i - 1) := rfl
  rw [hstep, hU]
  have hnum : (m + i + 1) * U = Q * s + (r - c) := by
    have hm2 : m + i + 1 = s + 2 := by omega
    rw [hm2]
    omega
  rw [hnum, hm, Nat.add_comm, Nat.mul_comm Q s, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ### The closed forms -/

/-- The lower end of the window at the sizes `2k + 2 + 2t`: `u² - u + t + 1` for `u = k + t + 1`. -/
def symEvenLo (k t : ℕ) : ℕ := (k + t) * (k + t + 1) + t + 1

/-- The lower end at the sizes `2k + 3 + 2t`: `u² + t + 1`. -/
def symOddLo (k t : ℕ) : ℕ := (k + t + 1) * (k + t + 1) + t + 1

/-- The upper end at the sizes `2k + 2 + 2t`: `u² - t - 1`. -/
def symEvenHi (k t : ℕ) : ℕ := k * k + 2 * k * (t + 1) + t * (t + 1)

/-- The upper end at the sizes `2k + 3 + 2t`: `u² + u - t - 1`. -/
def symOddHi (k t : ℕ) : ℕ := k * k + 2 * k * (t + 1) + t * (t + 1) + k + t + 1

/-- An even step of the lower end (`t + 1 ≤ k`): from the size `2k + 2 + 2t` to the next size. -/
theorem winLo_even_step (k t : ℕ) (hk : t + 1 ≤ k)
    (hL : winLo (2 * k + 2) (k * k + k + 1) (2 * t) = symEvenLo k t) :
    winLo (2 * k + 2) (k * k + k + 1) (2 * t + 1) = symOddLo k t :=
  winLo_step_of_eq (2 * k + 2) (k * k + k + 1) (2 * t) (symEvenLo k t) (symOddLo k t) (k + 3 * t + 1)
    (2 * k + 2 * t + 1) (by omega) (by omega) hL (by simp only [symEvenLo, symOddLo]; ring) (by omega)

/-- An even step of the upper end (`t + 1 ≤ k`). -/
theorem winHi_even_step (k t : ℕ) (hk : t + 1 ≤ k)
    (hU : winHi (2 * k + 2) (k * k + 2 * k) (2 * t) = symEvenHi k t) :
    winHi (2 * k + 2) (k * k + 2 * k) (2 * t + 1) = symOddHi k t :=
  winHi_step_of_eq (2 * k + 2) (k * k + 2 * k) (2 * t) (symEvenHi k t) (symOddHi k t) k
    (2 * k + 2 * t + 1) (t + 1) (by omega) (by omega) hU (by simp only [symEvenHi, symOddHi]; ring)
    (by omega) (by omega)

/-- An odd step of the lower end: from the size `2k + 3 + 2t` to the next size. -/
theorem winLo_odd_step (k t : ℕ)
    (hL : winLo (2 * k + 2) (k * k + k + 1) (2 * t + 1) = symOddLo k t) :
    winLo (2 * k + 2) (k * k + k + 1) (2 * (t + 1)) = symEvenLo k (t + 1) :=
  winLo_step_of_eq (2 * k + 2) (k * k + k + 1) (2 * t + 1) (symOddLo k t) (symEvenLo k (t + 1))
    (2 * t + 1) (2 * k + 2 * t + 2) (by omega) (by omega) hL (by simp only [symOddLo, symEvenLo]; ring)
    (by omega)

/-- An odd step of the upper end. -/
theorem winHi_odd_step (k t : ℕ)
    (hU : winHi (2 * k + 2) (k * k + 2 * k) (2 * t + 1) = symOddHi k t) :
    winHi (2 * k + 2) (k * k + 2 * k) (2 * (t + 1)) = symEvenHi k (t + 1) :=
  winHi_step_of_eq (2 * k + 2) (k * k + 2 * k) (2 * t + 1) (symOddHi k t) (symEvenHi k (t + 1))
    (2 * k) (2 * k + 2 * t + 2) 0 (by omega) (by omega) hU (by simp only [symOddHi, symEvenHi]; ring)
    (by omega) (by omega)

/-- The closed forms of both ends, by induction on `t`: for `t + 1 ≤ k` they hold at the step indices
`2t` and `2t + 1`. -/
theorem symWindow_ind (k : ℕ) : ∀ t : ℕ, t + 1 ≤ k →
    winLo (2 * k + 2) (k * k + k + 1) (2 * t) = symEvenLo k t ∧
      winHi (2 * k + 2) (k * k + 2 * k) (2 * t) = symEvenHi k t ∧
      winLo (2 * k + 2) (k * k + k + 1) (2 * t + 1) = symOddLo k t ∧
      winHi (2 * k + 2) (k * k + 2 * k) (2 * t + 1) = symOddHi k t := by
  intro t
  induction t with
  | zero =>
    intro hk
    have hL0 : winLo (2 * k + 2) (k * k + k + 1) (2 * 0) = symEvenLo k 0 := by
      show k * k + k + 1 = (k + 0) * (k + 0 + 1) + 0 + 1
      ring
    have hU0 : winHi (2 * k + 2) (k * k + 2 * k) (2 * 0) = symEvenHi k 0 := by
      show k * k + 2 * k = k * k + 2 * k * (0 + 1) + 0 * (0 + 1)
      ring
    exact ⟨hL0, hU0, winLo_even_step k 0 hk hL0, winHi_even_step k 0 hk hU0⟩
  | succ t ih =>
    intro hk
    obtain ⟨hL0, hU0, -, -⟩ := ih (by omega)
    have hL1 := winLo_even_step k t (by omega) hL0
    have hU1 := winHi_even_step k t (by omega) hU0
    have hL2 := winLo_odd_step k t hL1
    have hU2 := winHi_odd_step k t hU1
    exact ⟨hL2, hU2, winLo_even_step k (t + 1) hk hL2, winHi_even_step k (t + 1) hk hU2⟩

/-- The two ends at the step index `2k`, the size `4k + 2`. -/
theorem winLo_hi_at_two_mul (k : ℕ) :
    winLo (2 * k + 2) (k * k + k + 1) (2 * k) = symEvenLo k k ∧
      winHi (2 * k + 2) (k * k + 2 * k) (2 * k) = symEvenHi k k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [symEvenLo, symEvenHi, winLo, winHi]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, hL1, hU1⟩ := symWindow_ind (t + 1) t (by omega)
    exact ⟨winLo_odd_step (t + 1) t hL1, winHi_odd_step (t + 1) t hU1⟩

/-- The lower end at even step indices `2t`: closed form for `t ≤ k`. -/
theorem winLo_even_closed (k t : ℕ) (ht : t ≤ k) :
    2 * winLo (2 * k + 2) (k * k + k + 1) (2 * t) + k = (2 * k + 2 + 2 * t).choose 2 + t + 1 := by
  rcases Nat.eq_or_lt_of_le ht with h | h
  · have hkt : k = t := h.symm
    subst hkt
    obtain ⟨hLk, -⟩ := winLo_hi_at_two_mul k
    have hc : 2 * k + 2 + 2 * k = 4 * k + 2 := by ring
    rw [hLk, hc]
    have key : 2 * (2 * symEvenLo k k + k) = 2 * ((4 * k + 2).choose 2 + k + 1) := by
      simp only [mul_add]
      rw [two_mul_choose_two (4 * k)]
      simp only [symEvenLo]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key
  · obtain ⟨hL, -, -, -⟩ := symWindow_ind k t (by omega)
    have hc : 2 * k + 2 + 2 * t = 2 * k + 2 * t + 2 := by ring
    rw [hL, hc]
    have key : 2 * (2 * symEvenLo k t + k) = 2 * ((2 * k + 2 * t + 2).choose 2 + t + 1) := by
      simp only [mul_add]
      rw [two_mul_choose_two (2 * k + 2 * t)]
      simp only [symEvenLo]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key

/-- The upper end at even step indices `2t`: closed form for `t ≤ k`. -/
theorem winHi_even_closed (k t : ℕ) (ht : t ≤ k) :
    2 * winHi (2 * k + 2) (k * k + 2 * k) (2 * t) + t + 1 = (2 * k + 2 + 2 * t).choose 2 + k := by
  rcases Nat.eq_or_lt_of_le ht with h | h
  · have hkt : k = t := h.symm
    subst hkt
    obtain ⟨-, hUk⟩ := winLo_hi_at_two_mul k
    have hc : 2 * k + 2 + 2 * k = 4 * k + 2 := by ring
    rw [hUk, hc]
    have key : 2 * (2 * symEvenHi k k + k + 1) = 2 * ((4 * k + 2).choose 2 + k) := by
      simp only [mul_add]
      rw [two_mul_choose_two (4 * k)]
      simp only [symEvenHi]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key
  · obtain ⟨-, hU, -, -⟩ := symWindow_ind k t (by omega)
    have hc : 2 * k + 2 + 2 * t = 2 * k + 2 * t + 2 := by ring
    rw [hU, hc]
    have key : 2 * (2 * symEvenHi k t + t + 1) = 2 * ((2 * k + 2 * t + 2).choose 2 + k) := by
      simp only [mul_add]
      rw [two_mul_choose_two (2 * k + 2 * t)]
      simp only [symEvenHi]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key

/-- Closed form of the lower end: for `0 ≤ i ≤ 2k`,
`2 * winLo (2k + 2) a i + k = binom (2k + 2 + i) 2 + i / 2 + 1`. -/
theorem winLo_symmetric_thm (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winLo (2 * k + 2) (k * k + k + 1) i + k = (2 * k + 2 + i).choose 2 + i / 2 + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  rcases ht with ht | ht
  · subst ht
    rw [Nat.mul_div_cancel_left (n := 2) _ (by decide)]
    exact winLo_even_closed k t (by omega)
  · subst ht
    obtain ⟨-, -, hL, -⟩ := symWindow_ind k t (by omega)
    have hc : 2 * k + 2 + (2 * t + 1) = 2 * k + 2 * t + 3 := by ring
    have hd : (2 * t + 1) / 2 = t := by
      rw [Nat.add_comm, Nat.add_mul_div_left (y := 2) _ _ (by decide), Nat.div_eq_of_lt (by decide),
        Nat.zero_add]
    rw [hL, hc, hd]
    have key : 2 * (2 * symOddLo k t + k) = 2 * ((2 * k + 2 * t + 3).choose 2 + t + 1) := by
      have hcc := two_mul_choose_two (2 * k + 2 * t + 1)
      rw [show 2 * k + 2 * t + 1 + 2 = 2 * k + 2 * t + 3 from by ring,
        show 2 * k + 2 * t + 1 + 1 = 2 * k + 2 * t + 2 from by ring] at hcc
      simp only [mul_add]
      rw [hcc]
      simp only [symOddLo]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key

/-- Closed form of the upper end: for `0 ≤ i ≤ 2k`,
`2 * winHi (2k + 2) b i + i / 2 + 1 = binom (2k + 2 + i) 2 + k`. -/
theorem winHi_symmetric_thm (k i : ℕ) (hi : i + 2 ≤ 2 * k + 2) :
    2 * winHi (2 * k + 2) (k * k + 2 * k) i + i / 2 + 1 = (2 * k + 2 + i).choose 2 + k := by
  obtain ⟨t, ht⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  rcases ht with ht | ht
  · subst ht
    rw [Nat.mul_div_cancel_left (n := 2) _ (by decide)]
    exact winHi_even_closed k t (by omega)
  · subst ht
    obtain ⟨-, -, -, hU⟩ := symWindow_ind k t (by omega)
    have hc : 2 * k + 2 + (2 * t + 1) = 2 * k + 2 * t + 3 := by ring
    have hd : (2 * t + 1) / 2 = t := by
      rw [Nat.add_comm, Nat.add_mul_div_left (y := 2) _ _ (by decide), Nat.div_eq_of_lt (by decide),
        Nat.zero_add]
    rw [hU, hc, hd]
    have key : 2 * (2 * symOddHi k t + t + 1) = 2 * ((2 * k + 2 * t + 3).choose 2 + k) := by
      have hcc := two_mul_choose_two (2 * k + 2 * t + 1)
      rw [show 2 * k + 2 * t + 1 + 2 = 2 * k + 2 * t + 3 from by ring,
        show 2 * k + 2 * t + 1 + 1 = 2 * k + 2 * t + 2 from by ring] at hcc
      simp only [mul_add]
      rw [hcc]
      simp only [symOddHi]
      ring
    exact Nat.mul_left_cancel (n := 2) (by decide) key

/-- The symmetric window is non-empty at every size below `4k + 2`: `i ≤ 2k - 1`. -/
theorem symmetric_window_alive_thm (k i : ℕ) (hi : i + 1 ≤ 2 * k) :
    winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i := by
  have h1 := winLo_symmetric_thm k i (by omega)
  have h2 := winHi_symmetric_thm k i (by omega)
  omega

/-- The symmetric window is empty at the size `4k + 2 = 2D`, by exactly one. -/
theorem symmetric_window_death_thm (k : ℕ) :
    winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k) := by
  have h1 := winLo_symmetric_thm k (2 * k) (by omega)
  have h2 := winHi_symmetric_thm k (2 * k) (by omega)
  omega

/-! ### The lower bound on `F` -/

/-- For `α ≥ k/(2k + 1)` the `α`-window of size `2k + 2` lies in `[k² + k + 1, k² + 2k]`. -/
theorem window_subset_of_odd_thm (k : ℕ) (hα : (k : ℝ) / (2 * k + 1) ≤ α) :
    ∀ e : ℕ, (α * (((2 * k + 2).choose 2 : ℕ) : ℝ) < (e : ℝ) ∧
      (e : ℝ) < (1 - α) * (((2 * k + 2).choose 2 : ℕ) : ℝ)) → k * k + k + 1 ≤ e ∧ e ≤ k * k + 2 * k := by
  have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hnz : (2 : ℝ) * (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hC : (((2 * k + 2).choose 2 : ℕ) : ℝ) * 2 = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast two_mul_choose_two (2 * k)
  apply window_subset_of_le (c := (k : ℝ) / (2 * k + 1)) hα
  · have key : (k : ℝ) / (2 * k + 1) * (((2 * k + 2).choose 2 : ℕ) : ℝ) = ((k * k + k : ℕ) : ℝ) := by
      apply mul_left_cancel₀ hnz
      calc (2 : ℝ) * (2 * (k : ℝ) + 1) * ((k : ℝ) / (2 * k + 1) * (((2 * k + 2).choose 2 : ℕ) : ℝ))
          = 2 * (((k : ℝ) / (2 * k + 1) * (2 * (k : ℝ) + 1)) * (((2 * k + 2).choose 2 : ℕ) : ℝ)) := by
            ring
        _ = 2 * ((k : ℝ) * (((2 * k + 2).choose 2 : ℕ) : ℝ)) := by rw [div_mul_cancel₀ _ hk.ne']
        _ = (k : ℝ) * ((((2 * k + 2).choose 2 : ℕ) : ℝ) * 2) := by ring
        _ = (k : ℝ) * (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by rw [hC]
        _ = (2 : ℝ) * (2 * (k : ℝ) + 1) * ((k * k + k : ℕ) : ℝ) := by push_cast; ring
    have ha : (k * k + k + 1 - 1 : ℕ) = k * k + k := by omega
    rw [ha, key]
  · have hsub : (1 : ℝ) - (k : ℝ) / (2 * k + 1) = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
      rw [eq_div_iff hk.ne', sub_mul, one_mul, div_mul_cancel₀ _ hk.ne']
      ring
    have key : ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * (((2 * k + 2).choose 2 : ℕ) : ℝ) =
        ((k * k + 2 * k + 1 : ℕ) : ℝ) := by
      apply mul_left_cancel₀ hnz
      calc (2 : ℝ) * (2 * (k : ℝ) + 1) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * (((2 * k + 2).choose 2 : ℕ) : ℝ))
          = 2 * ((((k : ℝ) + 1) / (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * (((2 * k + 2).choose 2 : ℕ) : ℝ)) := by
            ring
        _ = 2 * (((k : ℝ) + 1) * (((2 * k + 2).choose 2 : ℕ) : ℝ)) := by rw [div_mul_cancel₀ _ hk.ne']
        _ = ((k : ℝ) + 1) * ((((2 * k + 2).choose 2 : ℕ) : ℝ) * 2) := by ring
        _ = ((k : ℝ) + 1) * (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by rw [hC]
        _ = (2 : ℝ) * (2 * (k : ℝ) + 1) * ((k * k + 2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, key]

/-- **The uniform lower bound.**  For every `k` (the odd `D = 2k + 1`), every `α ≥ k/(2k + 1) =
(D - 1)/(2D)` and every `n ≥ 4k + 2 = 2D`: `D + 2 = 2k + 3 ≤ F n α` (the window of size `D + 1` is
dead at the size `2D`, so `D + 1 < F n α`). -/
theorem F_ge_of_symmetric_window_thm (k : ℕ) (hα : (k : ℝ) / (2 * k + 1) ≤ α)
    (hn : 4 * k + 2 ≤ n) : 2 * k + 3 ≤ F n α := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simpa using three_le_F_thm (n := n) (by omega) (by simpa using hα)
  have hdead : winHi (2 * k + 2) (k * k + 2 * k) (4 * k + 2 - (2 * k + 2)) <
      winLo (2 * k + 2) (k * k + k + 1) (4 * k + 2 - (2 * k + 2)) := by
    have hlt : winHi (2 * k + 2) (k * k + 2 * k) (2 * k) < winLo (2 * k + 2) (k * k + k + 1) (2 * k) := by
      have h := symmetric_window_death_thm k
      omega
    rw [show 4 * k + 2 - (2 * k + 2) = 2 * k from by omega]
    exact hlt
  have h : 2 * k + 2 < F n α :=
    F_gt_of_window_dead_thm (2 * k + 2) (k * k + k + 1) (k * k + 2 * k) (4 * k + 2)
      (by omega) (by omega) hn hdead (window_subset_of_odd_thm k hα)
  omega

/-- The bound with the parameter read off from `α`: for every `α < 1/2` and every natural `k'` with
`k' ≤ (1 - α)/(1 - 2α)`, `F n α ≥ 2k' + 1` once `n ≥ 4k' - 2`. -/
theorem F_ge_of_floor_thm (hα : α < 1 / 2) (k' : ℕ)
    (hk' : (k' : ℝ) ≤ (1 - α) / (1 - 2 * α)) (hn : 4 * k' - 2 ≤ n) : 2 * k' + 1 ≤ F n α := by
  rcases Nat.lt_or_ge k' 2 with hsmall | hbig
  · rcases Nat.eq_zero_or_pos k' with rfl | hpos
    · show 1 ≤ F n α
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [F_zero]
      · exact le_trans (by norm_num) (two_le_F_thm (n := n) hn1)
    · have hk1 : k' = 1 := by omega
      subst hk1
      have hn1 : 2 ≤ n := by omega
      have hposr : (0 : ℝ) < 1 - 2 * α := by linarith
      rw [le_div_iff₀ hposr] at hk'
      push_cast at hk'
      exact three_le_F_thm hn1 (by linarith)
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 2 := ⟨k' - 2, by omega⟩
    have hn2 : 4 * (k + 1) + 2 ≤ n := by omega
    have hposr : (0 : ℝ) < 1 - 2 * α := by linarith
    rw [le_div_iff₀ hposr] at hk'
    have h : 2 * (k + 1) + 3 ≤ F n α := by
      refine F_ge_of_symmetric_window_thm (k + 1) ?_ hn2
      rw [div_le_iff₀ (by positivity)]
      push_cast at hk' ⊢
      ring_nf at hk' ⊢
      linarith
    omega

/-- The bound with the exact parameter `⌊(1 - α)/(1 - 2α)⌋`. -/
theorem F_ge_of_floor_exact_thm (hα : α < 1 / 2)
    (hn : 4 * Nat.floor ((1 - α) / (1 - 2 * α)) - 2 ≤ n) :
    2 * Nat.floor ((1 - α) / (1 - 2 * α)) + 1 ≤ F n α :=
  F_ge_of_floor_thm hα _ (Nat.floor_le (div_nonneg (by linarith) (by linarith))) hn

/-- The bound beats the Erdős–Szekeres bound at the death size: `log (4k + 2) / log 4 < 2k + 1 < 2k + 3`. -/
theorem symmetric_window_beats_ramsey_thm (k : ℕ) :
    Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1 := by
  have hpow : (2 : ℕ) ^ (2 * k + 2) = 2 ^ (2 * k + 1) * 2 := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 from by omega, pow_succ]
  have hlt : (4 * k + 2 : ℕ) < 2 ^ (2 * k + 2) := by
    have h : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
    rw [hpow]
    omega
  have hlog : Real.log (4 * k + 2) < Real.log ((2 ^ (2 * k + 2) : ℕ) : ℝ) :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hlt)
  push_cast at hlog
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1
    norm_num
  rw [div_lt_iff₀ (by linarith [log_four_gt_one]), h4]
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- The uniform window bound in one statement: for every odd `D = 2k + 1` the symmetric window of size
`D + 1` is non-empty below the size `2D` and empty there (`winHi + 1 = winLo`); hence
`F(n, α) ≥ D + 2` for `n ≥ 2D` and `α ≥ (D - 1)/(2D)`; with the parameter read off from `α`, for
every `α < 1/2` (`2k' + 1 ≤ F(n, α)` for `k' ≤ (1 - α)/(1 - 2α)` and `4k' - 2 ≤ n`); and the bound
exceeds `log(4k + 2) / log 4`. -/
theorem erdos_563_uniform_window_bound_thm :
    (∀ k : ℕ, winHi (2 * k + 2) (k * k + 2 * k) (2 * k) + 1 = winLo (2 * k + 2) (k * k + k + 1) (2 * k)) ∧
      (∀ (k : ℕ) (i : ℕ), i + 1 ≤ 2 * k →
        winLo (2 * k + 2) (k * k + k + 1) i ≤ winHi (2 * k + 2) (k * k + 2 * k) i) ∧
      (∀ (k : ℕ) (n : ℕ), 4 * k + 2 ≤ n → ∀ α : ℝ, (k : ℝ) / (2 * k + 1) ≤ α → 2 * k + 3 ≤ F n α) ∧
      (∀ n : ℕ, ∀ α : ℝ, α < 1 / 2 → ∀ k' : ℕ, (k' : ℝ) ≤ (1 - α) / (1 - 2 * α) →
        4 * k' - 2 ≤ n → 2 * k' + 1 ≤ F n α) ∧
      (∀ k : ℕ, Real.log (4 * k + 2) / Real.log 4 < 2 * k + 1) :=
  ⟨symmetric_window_death_thm, fun _ _ hi => symmetric_window_alive_thm _ _ hi,
    fun _ _ hn _ hα => F_ge_of_symmetric_window_thm _ hα hn,
    fun _ _ hα _ hk' hn => F_ge_of_floor_thm hα _ hk' hn,
    fun _ => symmetric_window_beats_ramsey_thm _⟩

end Erdos563Struct

end
