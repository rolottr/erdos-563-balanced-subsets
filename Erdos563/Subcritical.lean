module

public import Erdos563.Variance
public import Erdos563.Regimes

/-!
# The subcritical regime and the constant-`2` bound (Erdős #563)

A symmetric window of width `σ` at size `m` in the subcritical range `⌊m/2⌋ ≤ σ ≤ m − 2` stays
non-empty at every size, so first-order propagation gives no contradiction.  The second moment of
the edge counts of the `j`-subsets does.  The variance `Q` of `Erdos563/Variance.lean` is bounded
above by the window widths (`Q_upper_thm`) and below by the exact identity `Q_identity_thm`, and for
`j = 10m + 1` and `n ≥ 100j` the two bounds are incompatible (`C6_inequality_thm`,
`false_of_subcritical_windows`).  Hence `m < F(n, α)` throughout the subcritical range, for `m ≥ 10`
(`F_gt_of_subcritical_thm`); in terms of `δ = 1 − 2α`, whenever `⌊m/2⌋ + 2 ≤ δ·binom m 2 ≤ m − 1`
(`F_gt_of_delta_thm`: a range slightly narrower than the subcritical one, an effect of the floors), and
for `m = ⌊2/δ⌋` (`F_gt_of_floor_two_delta_thm`): the constant `2` in `(1 − 2α)⁻¹`, against the constant
`1` of the window method (`Erdos563/Regimes.lean`).
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-! ### The width of a subcritical window -/

/-- In a non-empty symmetric window, `2 * winLo + width = binom (m + i) 2`. -/
theorem width_eq_of_nonempty (m a b i : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2)
    (h : winLo m a i ≤ winHi m b i) :
    2 * winLo m a i + (winHi m b i - winLo m a i) = (m + i).choose 2 := by
  have hsymm := winLo_add_winHi m a b hm hab i
  omega

/-- The width of a subcritical window of an odd size `m = 2k + 1` is `σ + ⌈i/2⌉` at the size
`m + i`, so `2 * width ≤ 2σ + i + 1`. -/
theorem width_bound_subcritical_odd (m a b k σ : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2)
    (hmk : m = 2 * k + 1) (hk : 1 ≤ k) (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k)
    (hA : 2 * a + σ = m.choose 2) :
    ∀ i : ℕ, 2 * (winHi m b i - winLo m a i) ≤ 2 * σ + (i + 1) := by
  have h := subcritical_window_odd_thm m a b hm hab k σ hk hmk hkσ hσ hA
  intro i
  have hw := width_eq_of_nonempty m a b i hm hab (h.2 i)
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · obtain ⟨t, ht⟩ : ∃ t, i = 2 * t := ⟨i / 2, by omega⟩
    obtain ⟨hw1, -⟩ := h.1 t
    subst ht
    omega
  · obtain ⟨t, ht⟩ : ∃ t, i = 2 * t + 1 := ⟨(i - 1) / 2, by omega⟩
    obtain ⟨-, hw2⟩ := h.1 t
    subst ht
    have hw' : 2 * winLo m a (2 * t + 1) + (winHi m b (2 * t + 1) - winLo m a (2 * t + 1))
        = (m + 2 * t + 1).choose 2 := by
      rw [show m + 2 * t + 1 = m + (2 * t + 1) from by omega]
      exact hw
    omega

/-- The width of a subcritical window of an even size `m = 2k + 2` is `σ + ⌊i/2⌋` at the size
`m + i`, so `2 * width ≤ 2σ + i + 1`. -/
theorem width_bound_subcritical_even (m a b k σ : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2)
    (hmk : m = 2 * k + 2) (hk : 1 ≤ k) (hkσ : k + 1 ≤ σ) (hσ : σ + 2 ≤ 2 * k + 2)
    (hA : 2 * a + σ = m.choose 2) :
    ∀ i : ℕ, 2 * (winHi m b i - winLo m a i) ≤ 2 * σ + (i + 1) := by
  have h := subcritical_window_even_thm m a b hm hab k σ hk hmk hkσ hσ hA
  intro i
  have hw := width_eq_of_nonempty m a b i hm hab (h.2 i)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    have h1 : 2 * winLo m a 0 + σ = (m + 0).choose 2 := by
      simpa [winLo] using hA
    omega
  · obtain ⟨t, ht⟩ : ∃ t, i = 1 + 2 * t ∨ i = 1 + 2 * t + 1 := ⟨(i - 1) / 2, by omega⟩
    rcases ht with ht | ht
    · obtain ⟨hw1, -⟩ := h.1.2 t
      subst ht
      have hw' : 2 * winLo m a (1 + 2 * t) + (winHi m b (1 + 2 * t) - winLo m a (1 + 2 * t))
          = (m + 1 + 2 * t).choose 2 := by
        rw [show m + 1 + 2 * t = m + (1 + 2 * t) from by omega]
        exact hw
      omega
    · obtain ⟨-, hw2⟩ := h.1.2 t
      subst ht
      have hw' : 2 * winLo m a (1 + 2 * t + 1)
          + (winHi m b (1 + 2 * t + 1) - winLo m a (1 + 2 * t + 1))
          = (m + 1 + 2 * t + 1).choose 2 := by
        rw [show m + 1 + 2 * t + 1 = m + (1 + 2 * t + 1) from by omega]
        exact hw
      omega

/-- In the subcritical range `⌊m/2⌋ ≤ σ ≤ m − 2` the width at the size `m + i` is at most
`σ + ⌈i/2⌉`: `2 * width ≤ 2σ + i + 1`. -/
theorem width_bound_subcritical (m a b σ : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2)
    (hσlo : m / 2 ≤ σ) (hσhi : σ + 2 ≤ m) (hA : 2 * a + σ = m.choose 2) :
    ∀ i : ℕ, 2 * (winHi m b i - winLo m a i) ≤ 2 * σ + (i + 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 2 := ⟨m / 2 - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkσ : k + 1 ≤ σ := by omega
    have hσ' : σ + 2 ≤ 2 * k + 2 := by omega
    exact width_bound_subcritical_even m a b k σ hm hab hk hk1 hkσ hσ' hA
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkσ : k ≤ σ := by omega
    have hσ' : σ + 1 ≤ 2 * k := by omega
    exact width_bound_subcritical_odd m a b k σ hm hab hk hk1 hkσ hσ' hA

/-- In the subcritical range the propagated window is non-empty at every size. -/
theorem subcritical_nonempty (m a b σ : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2)
    (hσlo : m / 2 ≤ σ) (hσhi : σ + 2 ≤ m) (hA : 2 * a + σ = m.choose 2) :
    ∀ i : ℕ, winLo m a i ≤ winHi m b i := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 2 := ⟨m / 2 - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkσ : k + 1 ≤ σ := by omega
    have hσ' : σ + 2 ≤ 2 * k + 2 := by omega
    exact (subcritical_window_even_thm m a b hm hab k σ hk1 hk hkσ hσ' hA).2
  · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkσ : k ≤ σ := by omega
    have hσ' : σ + 1 ≤ 2 * k := by omega
    exact (subcritical_window_odd_thm m a b hm hab k σ hk1 hk hkσ hσ' hA).2

/-! ### The final polynomial inequality -/

/-- The final comparison with the binomial factors abstracted.  If the quantity inside the square
is at most `6MN²`, the factor `(N − 2)(N − 3)` at most `N²`, the leading factor of the right
side at least `100m²`, and its three other factors at least `99/100`, `98/100` and `99/100` of
`N`, `N`, `N⁴`, then the left side is at most `72 m²N⁶` and the right side at least `96 m²N⁶`. -/
theorem C6_core (M N J2 N2 sj sn P Q R : ℤ)
    (hJ2lo : 100 * M * M ≤ J2) (hP : 99 * N ≤ 100 * P) (hQ : 98 * N ≤ 100 * Q)
    (hR : 99 * N ^ 4 ≤ 100 * R) (hS : N2 * sj + J2 * sn ≤ 6 * M * N ^ 2)
    (hnb : (N - 2) * (N - 3) ≤ N ^ 2)
    (hS0 : 0 ≤ N2 * sj + J2 * sn) (hMp : 0 < M) (hNp : 0 < N) :
    2 * (N - 2) * (N - 3) * (N2 * sj + J2 * sn) ^ 2 < J2 * P * Q * R := by
  have hM : 0 ≤ M := by linarith
  have hN : 0 ≤ N := by linarith
  have hSsq : (N2 * sj + J2 * sn) * (N2 * sj + J2 * sn)
      ≤ (6 * M * N ^ 2) * (6 * M * N ^ 2) :=
    mul_self_le_mul_self hS0 hS
  -- the left side is at most 72 M² N⁶
  have hL : 2 * (N - 2) * (N - 3) * (N2 * sj + J2 * sn) ^ 2 ≤ 72 * M ^ 2 * N ^ 6 := by
    calc 2 * (N - 2) * (N - 3) * (N2 * sj + J2 * sn) ^ 2
        = 2 * ((N - 2) * (N - 3)) * ((N2 * sj + J2 * sn) * (N2 * sj + J2 * sn)) := by ring
      _ ≤ 2 * (N ^ 2) * ((N2 * sj + J2 * sn) * (N2 * sj + J2 * sn)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnb (by norm_num : (0 : ℤ) ≤ 2))
          (mul_self_nonneg (N2 * sj + J2 * sn))
      _ ≤ 2 * (N ^ 2) * ((6 * M * N ^ 2) * (6 * M * N ^ 2)) :=
        mul_le_mul_of_nonneg_left hSsq (show (0 : ℤ) ≤ 2 * N ^ 2 by positivity)
      _ = 72 * M ^ 2 * N ^ 6 := by ring
  -- the right side is at least 96 M² N⁶
  have hJ20 : 0 ≤ J2 := le_trans (mul_nonneg (mul_nonneg (by norm_num) hM) hM) hJ2lo
  have h99 : (0 : ℤ) ≤ 99 * N := mul_nonneg (by norm_num) hN
  have h98 : (0 : ℤ) ≤ 98 * N := mul_nonneg (by norm_num) hN
  have hP0 : 0 ≤ 100 * P := le_trans h99 hP
  have hQ0 : 0 ≤ 100 * Q := le_trans h98 hQ
  have e1 : 100 * M * M * (99 * N) ≤ J2 * (100 * P) := by
    calc 100 * M * M * (99 * N) = (100 * M * M) * (99 * N) := by ring
      _ ≤ J2 * (99 * N) := mul_le_mul_of_nonneg_right hJ2lo h99
      _ ≤ J2 * (100 * P) := mul_le_mul_of_nonneg_left hP hJ20
  have e2 : (98 * N) * (99 * N ^ 4) ≤ (100 * Q) * (100 * R) := by
    calc (98 * N) * (99 * N ^ 4) ≤ (100 * Q) * (99 * N ^ 4) :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ (100 * Q) * (100 * R) := mul_le_mul_of_nonneg_left hR hQ0
  have hR' : 100 * 99 * 98 * 99 * (M ^ 2 * N ^ 6) ≤ J2 * (100 * P) * ((100 * Q) * (100 * R)) := by
    calc 100 * 99 * 98 * 99 * (M ^ 2 * N ^ 6)
        = (100 * M * M * (99 * N)) * ((98 * N) * (99 * N ^ 4)) := by ring
      _ ≤ (J2 * (100 * P)) * ((98 * N) * (99 * N ^ 4)) :=
        mul_le_mul_of_nonneg_right e1 (by positivity)
      _ ≤ (J2 * (100 * P)) * ((100 * Q) * (100 * R)) :=
        mul_le_mul_of_nonneg_left e2 (mul_nonneg hJ20 hP0)
  have hX : 0 < M ^ 2 * N ^ 6 := mul_pos (sq_pos_of_pos hMp) (pow_pos hNp 6)
  have key : (10 : ℤ) ^ 6 * (2 * (N - 2) * (N - 3) * (N2 * sj + J2 * sn) ^ 2)
      < (10 : ℤ) ^ 6 * (J2 * P * Q * R) := by
    calc (10 : ℤ) ^ 6 * (2 * (N - 2) * (N - 3) * (N2 * sj + J2 * sn) ^ 2)
        ≤ (10 : ℤ) ^ 6 * (72 * M ^ 2 * N ^ 6) :=
          mul_le_mul_of_nonneg_left hL (show (0 : ℤ) ≤ (10 : ℤ) ^ 6 by norm_num)
      _ = 72000000 * (M ^ 2 * N ^ 6) := by ring
      _ < 96049800 * (M ^ 2 * N ^ 6) := by
          have hpos : (0 : ℤ) < 24049800 * (M ^ 2 * N ^ 6) := mul_pos (by norm_num) hX
          linarith
      _ = 100 * 99 * 98 * 99 * (M ^ 2 * N ^ 6) := by ring
      _ ≤ J2 * (100 * P) * ((100 * Q) * (100 * R)) := hR'
      _ = (10 : ℤ) ^ 6 * (J2 * P * Q * R) := by ring
  exact lt_of_mul_lt_mul_left key (show (0 : ℤ) ≤ (10 : ℤ) ^ 6 by norm_num)

/-- The final inequality over the integers, for `j = 10m + 1`, `n ≥ 100j`, `m ≥ 10`,
`2σj ≤ 11m − 2` and `2σn ≤ n + m − 3`. -/
theorem C6_main (M N sj sn : ℤ) (hM : 10 ≤ M) (hN : 1000 * M + 100 ≤ N)
    (hsj0 : 0 ≤ sj) (hsn0 : 0 ≤ sn) (hsj : 2 * sj ≤ 11 * M - 2) (hsn : 2 * sn ≤ N + M - 3) :
    2 * (N - 2) * (N - 3) * ((N * (N - 1)) * sj + (10 * M + 1) * (10 * M) * sn) ^ 2
      < (10 * M + 1) * (10 * M) * (N - (10 * M + 1)) * (N - (10 * M + 1) - 1)
          * ((N * (N - 1)) ^ 2 - 4 * sn ^ 2) := by
  have hM0 : 0 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  -- the binomial factor 10m(10m + 1) lies between 100m² and 101m²
  have hJ2lo : 100 * M * M ≤ (10 * M + 1) * (10 * M) := by nlinarith
  have hJ2hi : (10 * M + 1) * (10 * M) ≤ 101 * M * M := by
    have h1 : 10 * M ≤ M * M := mul_le_mul_of_nonneg_right hM hM0
    nlinarith
  have hJ20 : 0 ≤ (10 * M + 1) * (10 * M) := by nlinarith
  have hN20 : 0 ≤ N * (N - 1) := mul_nonneg hN0 (by linarith)
  have hN2 : N * (N - 1) ≤ N ^ 2 := by nlinarith
  have hnb : (N - 2) * (N - 3) ≤ N ^ 2 := by nlinarith
  -- the quantity inside the square is at most 6MN²
  have hs : 2 * sj ≤ 11 * M := by linarith
  have hs2 : 2 * sn ≤ N + M := by linarith
  have ha : 1000 * (M * N) ≤ N * N := by
    have h1 := mul_le_mul_of_nonneg_right hN hN0
    nlinarith
  have hb : 1000000 * (M * M) ≤ N * N := by
    have h1 : 1000 * M ≤ N := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1000 * M by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 hN0
    nlinarith
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 101 * 1000 * M by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 101 * M by positivity)
  have hMN2 : 0 ≤ M * N ^ 2 := by positivity
  have step1 : N * (N - 1) * (2 * sj) ≤ N ^ 2 * (11 * M) := by
    calc N * (N - 1) * (2 * sj) ≤ N ^ 2 * (2 * sj) := mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ ≤ N ^ 2 * (11 * M) := mul_le_mul_of_nonneg_left hs (by positivity)
  have step2 : (10 * M + 1) * (10 * M) * (2 * sn) ≤ M * N ^ 2 := by
    calc (10 * M + 1) * (10 * M) * (2 * sn) ≤ (10 * M + 1) * (10 * M) * (N + M) :=
        mul_le_mul_of_nonneg_left hs2 hJ20
      _ ≤ (101 * M * M) * (N + M) := mul_le_mul_of_nonneg_right hJ2hi (by positivity)
      _ ≤ M * N ^ 2 := by nlinarith
  have hS : N * (N - 1) * sj + (10 * M + 1) * (10 * M) * sn ≤ 6 * M * N ^ 2 := by
    nlinarith [step1, step2]
  have hS0 : 0 ≤ N * (N - 1) * sj + (10 * M + 1) * (10 * M) * sn :=
    add_nonneg (mul_nonneg hN20 hsj0) (mul_nonneg hJ20 hsn0)
  -- the last factor of the right side is at least 99/100 of N⁴
  have h4sn : (2 * sn) ^ 2 ≤ (N + M) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hs2) (add_nonneg (by positivity) (by positivity))
    nlinarith [hp]
  have hNM : 200 * N * M + 100 * M ^ 2 ≤ N ^ 2 := by
    have h1' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2000 by norm_num)
    nlinarith [h1', hb, sq_nonneg N]
  have hsq : N ^ 2 - 200 * N - 1 ≥ 0 := by
    have h1 : (N - 201) * (N + 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hR : 99 * N ^ 4 ≤ 100 * ((N * (N - 1)) ^ 2 - 4 * sn ^ 2) := by
    have hbig : N ^ 2 * (N ^ 2 - 200 * N - 1) ≥ 0 := mul_nonneg (sq_nonneg N) hsq
    nlinarith [h4sn, hbig, hNM]
  have hP : 99 * N ≤ 100 * (N - (10 * M + 1)) := by linarith
  have hQ : 98 * N ≤ 100 * (N - (10 * M + 1) - 1) := by linarith
  exact C6_core M N ((10 * M + 1) * (10 * M)) (N * (N - 1)) sj sn (N - (10 * M + 1))
    (N - (10 * M + 1) - 1) ((N * (N - 1)) ^ 2 - 4 * sn ^ 2) hJ2lo hP hQ hR hS hnb hS0 hMp hNp

/-- The polynomial inequality behind the constant-`2` bound, in the configuration `j = 10m + 1`,
`n ≥ 100j`, `m ≥ 10`, with the crude width bounds `2σj ≤ j + m − 3` and `2σn ≤ n + m − 3`. -/
theorem C6_inequality_thm (m n j σj σn : ℕ) (hm : 10 ≤ m) (hj : j = 10 * m + 1) (hn : 100 * j ≤ n)
    (hσj : 2 * σj ≤ j + m - 3) (hσn : 2 * σn ≤ n + m - 3) :
    2 * (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ))
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ)) ^ 2
      < ((j * (j - 1) : ℕ) : ℤ) * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * ((((n * (n - 1) : ℕ) : ℤ)) ^ 2 - 4 * ((σn : ℕ) : ℤ) ^ 2) := by
  subst hj
  have hcore := C6_main (m : ℤ) (n : ℤ) (σj : ℤ) (σn : ℤ) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have eN2 : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    simp only [Nat.cast_mul, e1]
  have eu : 10 * m + 1 - 1 = 10 * m := by omega
  have eJ2 : (((10 * m + 1) * (10 * m + 1 - 1) : ℕ) : ℤ) = (10 * (m : ℤ) + 1) * (10 * (m : ℤ)) := by
    rw [eu]
    push_cast
    ring
  have enj : ((n - (10 * m + 1) : ℕ) : ℤ) = (n : ℤ) - (10 * (m : ℤ) + 1) := by omega
  have enj1 : ((n - (10 * m + 1) - 1 : ℕ) : ℤ) = (n : ℤ) - (10 * (m : ℤ) + 1) - 1 := by omega
  rw [e2, e3, eN2, eJ2, enj, enj1]
  exact hcore

/-! ### The second-order contradiction -/

/-- If `2E` lies in the symmetric window of width `2σ` around `2C`, then
`(2C)² − 4σ² ≤ 8E(2C − 2E)`. -/
theorem E_bound_of_window (E C σ : ℤ) (h1 : C - σ ≤ 2 * E) (h2 : 2 * E ≤ C + σ) :
    (2 * C) ^ 2 - 4 * σ ^ 2 ≤ 8 * E * ((2 * C) - 2 * E) := by
  have hp : (0 : ℤ) ≤ (σ - (2 * E - C)) * (σ + (2 * E - C)) :=
    mul_nonneg (sub_nonneg.mpr (by linarith)) (by linarith)
  nlinarith [hp]

/-- **The second-order contradiction, in abstract form.**  If the same number `Q` is bounded below
by `N₂C₂·NJ·NJ₁·E(N₂ − 2E)` (`Q_lower_thm`) and above by `N₂C₂S` with the factors `4J₂` and
`(N − 2)(N − 3)` (`Q_upper_thm`), if `8E(N₂ − 2E)` is at least `N₂² − 4σ²` (the window of `E`), and
if `N₂C₂ > 0`, `J₂ ≥ 0` and `(N − 2)(N − 3) ≥ 0`, then `2(N − 2)(N − 3)S < J₂·NJ·NJ₁·(N₂² − 4σ²)`
cannot hold. -/
theorem false_of_bounds_of_variance (N2 C2 J2 NJ NJ1 NM2 NM3 E SJ SN Qv : ℤ)
    (hlow : N2 * C2 * NJ * NJ1 * E * (N2 - 2 * E) ≤ NM2 * NM3 * Qv)
    (hup : 4 * J2 * Qv ≤ N2 * C2 * (N2 * SJ + J2 * SN) ^ 2)
    (hEb : N2 ^ 2 - 4 * SN ^ 2 ≤ 8 * E * (N2 - 2 * E))
    (hpos : (0 : ℤ) < N2 * C2) (hJ2 : (0 : ℤ) ≤ J2) (hNM : (0 : ℤ) ≤ NM2 * NM3)
    (hf : (0 : ℤ) ≤ J2 * NJ * NJ1)
    (hC6 : 2 * NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2
      < J2 * NJ * NJ1 * (N2 ^ 2 - 4 * SN ^ 2)) : False := by
  -- the lower bound, completed by the factor N₂C₂ that the upper bound carries
  have hkey : N2 * C2 * (4 * J2 * NJ * NJ1 * E * (N2 - 2 * E))
      ≤ N2 * C2 * (NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2) := by
    calc N2 * C2 * (4 * J2 * NJ * NJ1 * E * (N2 - 2 * E))
        = 4 * J2 * (N2 * C2 * NJ * NJ1 * E * (N2 - 2 * E)) := by ring
      _ ≤ 4 * J2 * (NM2 * NM3 * Qv) :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg (show (0 : ℤ) ≤ 4 by norm_num) hJ2)
      _ = (4 * J2 * Qv) * (NM2 * NM3) := by ring
      _ ≤ (N2 * C2 * (N2 * SJ + J2 * SN) ^ 2) * (NM2 * NM3) :=
        mul_le_mul_of_nonneg_right hup hNM
      _ = N2 * C2 * (NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2) := by ring
  have hX : 4 * J2 * NJ * NJ1 * E * (N2 - 2 * E) ≤ NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2 :=
    le_of_mul_le_mul_left hkey hpos
  -- the window of `E`, multiplied by the nonnegative factor J₂·NJ·NJ₁
  have hEb' : J2 * NJ * NJ1 * (N2 ^ 2 - 4 * SN ^ 2)
      ≤ J2 * NJ * NJ1 * (8 * E * (N2 - 2 * E)) :=
    mul_le_mul_of_nonneg_left hEb hf
  have hC : J2 * NJ * NJ1 * (8 * E * (N2 - 2 * E))
      = 2 * (4 * J2 * NJ * NJ1 * E * (N2 - 2 * E)) := by ring
  have hA : 2 * (4 * J2 * NJ * NJ1 * E * (N2 - 2 * E))
      ≤ 2 * NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2 := by
    calc 2 * (4 * J2 * NJ * NJ1 * E * (N2 - 2 * E))
        ≤ 2 * (NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2) :=
          mul_le_mul_of_nonneg_left hX (show (0 : ℤ) ≤ 2 by norm_num)
      _ = 2 * NM2 * NM3 * (N2 * SJ + J2 * SN) ^ 2 := by ring
  linarith

/-- The second-order contradiction: if the `j`-subsets of `G` and `G` itself lie in symmetric
windows of widths `σj` and `σn`, then the final inequality of `C6_inequality_thm` fails. -/
theorem false_of_subcritical_windows {G : SimpleGraph (Fin n)} {j : ℕ}
    (hj : 4 ≤ j) (σj σn : ℕ)
    (hwin : ∀ X ∈ subsets n j,
      2 * (edgeCount G X : ℕ) ≤ (j.choose 2 : ℕ) + σj
      ∧ (j.choose 2 : ℕ) ≤ 2 * (edgeCount G X : ℕ) + σj)
    (hE1 : 2 * (G.edgeFinset.card : ℕ) ≤ (n.choose 2 : ℕ) + σn)
    (hE2 : (n.choose 2 : ℕ) ≤ 2 * (G.edgeFinset.card : ℕ) + σn)
    (hC6 : 2 * (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ))
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ)) ^ 2
      < ((j * (j - 1) : ℕ) : ℤ) * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * ((((n * (n - 1) : ℕ) : ℤ)) ^ 2 - 4 * ((σn : ℕ) : ℤ) ^ 2)) : False := by
  rcases Nat.lt_or_ge j n with hlt | hge
  · -- the positive factor that the two bounds on the variance are missing
    have hpos : (0 : ℤ) < (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ) := by
      have h1 : (0 : ℤ) < (((n * (n - 1) : ℕ) : ℤ)) := by
        exact_mod_cast Nat.mul_pos (show 0 < n by omega) (show 0 < n - 1 by omega)
      have h2 : (0 : ℤ) < (((n - 2).choose (j - 2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.choose_pos (show j - 2 ≤ n - 2 by omega)
      exact mul_pos h1 h2
    -- the window of `G` itself
    have hEb : (((n * (n - 1) : ℕ) : ℤ)) ^ 2 - 4 * ((σn : ℕ) : ℤ) ^ 2
        ≤ 8 * (G.edgeFinset.card : ℤ)
            * ((((n * (n - 1) : ℕ) : ℤ)) - 2 * (G.edgeFinset.card : ℤ)) := by
      have h := E_bound_of_window (G.edgeFinset.card : ℤ) ((n.choose 2 : ℕ) : ℤ) ((σn : ℕ) : ℤ)
        (by omega) (by omega)
      have hN2 : (((n * (n - 1) : ℕ) : ℤ)) = 2 * ((n.choose 2 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.two_mul_choose_two n).symm
      rw [hN2]
      exact h
    exact false_of_bounds_of_variance ((n * (n - 1) : ℕ) : ℤ) (((n - 2).choose (j - 2) : ℕ) : ℤ)
      ((j * (j - 1) : ℕ) : ℤ) ((n - j : ℕ) : ℤ) ((n - j - 1 : ℕ) : ℤ) ((n - 2 : ℕ) : ℤ)
      ((n - 3 : ℕ) : ℤ) (G.edgeFinset.card : ℤ) ((σj : ℕ) : ℤ) ((σn : ℕ) : ℤ) (Q G j)
      (Q_lower_thm G j hj) (Q_upper_thm G j hj σj σn hwin hE1 hE2) hEb hpos (by positivity)
      (by positivity) (by positivity) hC6
  · -- for j ≥ n the final inequality is absurd: its right side vanishes and its left side is
    -- a product of nonnegative factors
    have h0 : ((n - j : ℕ) : ℤ) = 0 := by omega
    rw [h0] at hC6
    simp only [mul_zero, zero_mul] at hC6
    have hA : (0 : ℤ) ≤ 2 * (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ))
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ)) ^ 2 := by positivity
    linarith

/-! ### Consequences for `F` -/

/-- **The subcritical obstruction.**  If the `α`-window of size `m` is the symmetric window
`[a, b]` of width `σ = b − a` with `⌊m/2⌋ ≤ σ ≤ m − 2`, then `m < F(n, α)` for `m ≥ 10` and
`n ≥ 100(10m + 1)`. -/
theorem F_gt_of_subcritical_window (m a b σ : ℕ) (α : ℝ) (hm : 10 ≤ m)
    (hab : a + b = m.choose 2) (hA : 2 * a + σ = m.choose 2)
    (hσlo : m / 2 ≤ σ) (hσhi : σ + 2 ≤ m) (hn : 100 * (10 * m + 1) ≤ n)
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) : m < F n α := by
  rw [F_lt_iff]
  intro G hG
  have hbound : ∀ W : Finset (Fin n), W.card = m →
      a ≤ edgeCount G W ∧ edgeCount G W ≤ b :=
    fun W hW => edgeCount_in_window_of_balanced (le_trans (by norm_num) hm) hwin hG W hW
  have hprop := edgeCount_in_propagated_window_thm m a b (le_trans (by norm_num) hm) G (by omega)
    hbound
  have hnon : ∀ i : ℕ, winLo m a i ≤ winHi m b i :=
    subcritical_nonempty m a b σ (le_trans (by norm_num) hm) hab hσlo hσhi hA
  have hwidth : ∀ i : ℕ,
      2 * winLo m a i + (winHi m b i - winLo m a i) = (m + i).choose 2 :=
    fun i => width_eq_of_nonempty m a b i (le_trans (by norm_num) hm) hab (hnon i)
  -- the sizes j = 10m + 1 and n
  set j := 10 * m + 1 with hj
  obtain ⟨ij, hij⟩ : ∃ ij, m + ij = j := ⟨9 * m + 1, by omega⟩
  obtain ⟨inn, hinn⟩ : ∃ inn, m + inn = n := ⟨n - m, by omega⟩
  set σj := winHi m b ij - winLo m a ij with hσjdef
  set σn := winHi m b inn - winLo m a inn with hσndef
  -- every j-subset lies in the symmetric window of width σj at size j
  have hwinj : ∀ X ∈ subsets n j,
      2 * (edgeCount G X : ℕ) ≤ (j.choose 2 : ℕ) + σj
      ∧ (j.choose 2 : ℕ) ≤ 2 * (edgeCount G X : ℕ) + σj := by
    intro X hX
    have hXc : X.card = j := mem_subsets.mp hX
    obtain ⟨h1, h2⟩ := hprop ij (by omega) X (by rw [hXc]; omega)
    have hw := hwidth ij
    rw [hij] at hw
    constructor <;> omega
  -- `G` itself lies in the symmetric window of width σn at size n
  have hc : (Finset.univ : Finset (Fin n)).card = m + inn := by simp [hinn]
  obtain ⟨h1, h2⟩ := hprop inn (by omega) (Finset.univ : Finset (Fin n)) hc
  rw [edgeCount_univ_eq_card G] at h1 h2
  have hwn := hwidth inn
  rw [hinn] at hwn
  have hE1 : 2 * (G.edgeFinset.card : ℕ) ≤ (n.choose 2 : ℕ) + σn := by omega
  have hE2 : (n.choose 2 : ℕ) ≤ 2 * (G.edgeFinset.card : ℕ) + σn := by omega
  -- the crude width bounds
  have hwj : 2 * σj ≤ j + m - 3 := by
    have h := width_bound_subcritical m a b σ (le_trans (by norm_num) hm) hab hσlo hσhi hA ij
    omega
  have hwn2 : 2 * σn ≤ n + m - 3 := by
    have h := width_bound_subcritical m a b σ (le_trans (by norm_num) hm) hab hσlo hσhi hA inn
    omega
  exact false_of_subcritical_windows (j := j) (by omega) σj σn hwinj hE1 hE2
    (C6_inequality_thm m n j σj σn hm hj hn hwj hwn2)

/-- **The subcritical obstruction in terms of the width.**  If the `α`-window of size `m` has width
`σ = binom m 2 − 2⌊α · binom m 2⌋ − 2` with `⌊m/2⌋ ≤ σ ≤ m − 2`, then `m < F(n, α)` for `m ≥ 10`
and `n ≥ 100(10m + 1)`. -/
theorem F_gt_of_subcritical_thm (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hσlo : m / 2 ≤ m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2)
    (hσhi : m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2 + 2 ≤ m)
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  have hwin := window_of_alpha m α hα
  set f := (Nat.floor (α * (m.choose 2 : ℝ))) with hf
  set C := m.choose 2 with hC
  set σ := C - 2 * f - 2 with hσdef
  have hne : 2 * f + 2 ≤ C := by omega
  have hb : ∀ e : ℕ, (α * (C : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (C : ℝ)) →
      f + 1 ≤ e ∧ e ≤ C - (f + 1) := by
    intro e he
    obtain ⟨h1, h2⟩ := hwin e he
    exact ⟨h1, by omega⟩
  exact F_gt_of_subcritical_window m (f + 1) (C - (f + 1)) σ α hm (by omega) (by omega) hσlo hσhi hn
    (by simpa only [hC] using hb)

/-- The width `σ = C − 2⌊αC⌋ − 2` of the `α`-window of size `m` for `δ = 1 − 2α`: if
`⌊m/2⌋ + 2 ≤ δC ≤ m − 1`, then `⌊m/2⌋ ≤ σ` and `σ + 2 ≤ m`. -/
theorem subcritical_of_delta (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hlo : ((m / 2 + 2 : ℕ) : ℝ) ≤ (1 - 2 * α) * (m.choose 2 : ℝ))
    (hhi : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ)) :
    m / 2 ≤ m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2
      ∧ m.choose 2 - 2 * Nat.floor (α * (m.choose 2 : ℝ)) - 2 + 2 ≤ m := by
  set C := m.choose 2 with hC
  set f := Nat.floor (α * (C : ℝ)) with hf
  set σ := C - 2 * f - 2 with hσdef
  -- δC = C − 2(αC): from here on everything is linear in C, αC, f, σ
  have hδ : (1 - 2 * α) * (C : ℝ) = (C : ℝ) - 2 * (α * (C : ℝ)) := by ring
  have hlo' : ((m / 2 + 2 : ℕ) : ℝ) ≤ (C : ℝ) - 2 * (α * (C : ℝ)) := by
    rw [hδ] at hlo
    exact hlo
  have hhi' : (C : ℝ) - 2 * (α * (C : ℝ)) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [hδ] at hhi
    exact hhi
  have hfl : ((f : ℕ) : ℝ) ≤ α * (C : ℝ) :=
    Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg C))
  have hfu : α * (C : ℝ) < ((f : ℕ) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (α * (C : ℝ))
    exact_mod_cast this
  -- the window is not truncated: 2f + 2 ≤ C, because δC ≤ C − 2f and δC ≥ 7
  have h7 : (7 : ℝ) ≤ (C : ℝ) - 2 * (α * (C : ℝ)) := by
    have h7a : (7 : ℝ) ≤ ((m / 2 + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 7 ≤ m / 2 + 2 by omega)
    linarith
  have hCf : ((2 * f + 7 : ℕ) : ℝ) ≤ (C : ℝ) := by
    push_cast
    linarith
  have hne : 2 * f + 2 ≤ C := by
    have : 2 * f + 7 ≤ C := by exact_mod_cast hCf
    omega
  have hσC : 2 * (f + 1) + σ = C := by omega
  have hσreal : (2 : ℝ) * ((f : ℕ) : ℝ) + 2 + ((σ : ℕ) : ℝ) = (C : ℝ) := by
    have h : (((2 * (f + 1) + σ : ℕ) : ℝ)) = ((C : ℕ) : ℝ) := by exact_mod_cast hσC
    push_cast at h
    linarith
  -- δC − 2 ≤ σ < δC
  have hδlo : (C : ℝ) - 2 * (α * (C : ℝ)) - 2 ≤ ((σ : ℕ) : ℝ) := by linarith
  have hδhi : ((σ : ℕ) : ℝ) < (C : ℝ) - 2 * (α * (C : ℝ)) := by linarith
  constructor
  · have h2 : ((m / 2 : ℕ) : ℝ) + 2 = ((m / 2 + 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast (show ((m / 2 : ℕ) : ℝ) ≤ ((σ : ℕ) : ℝ) by linarith)
  · have hlt : ((σ : ℕ) : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith
    have hnat : σ < m - 1 := by exact_mod_cast hlt
    omega

/-- **The subcritical obstruction in terms of `δ = 1 − 2α`.**  If
`⌊m/2⌋ + 2 ≤ (1 − 2α) · binom m 2 ≤ m − 1`, `m ≥ 10` and `n ≥ 100(10m + 1)`, then `m < F(n, α)`. -/
theorem F_gt_of_delta_thm (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 10 ≤ m)
    (hlo : ((m / 2 + 2 : ℕ) : ℝ) ≤ (1 - 2 * α) * (m.choose 2 : ℝ))
    (hhi : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  obtain ⟨hσlo, hσhi⟩ := subcritical_of_delta m α hα hm hlo hhi
  exact F_gt_of_subcritical_thm m α hα hm hσlo hσhi hn

/-- For `m = ⌊2/δ⌋ ≥ 10` with `δ = 1 − 2α > 0` the window of size `m` is subcritical:
`⌊m/2⌋ + 2 ≤ δ · binom m 2 ≤ m − 1`. -/
theorem delta_window_of_floor (m : ℕ) (α : ℝ) (_hα : 0 ≤ α) (hαhalf : α < 1 / 2) (hm : 10 ≤ m)
    (hmfloor : m = Nat.floor (2 / (1 - 2 * α))) :
    ((m / 2 + 2 : ℕ) : ℝ) ≤ (1 - 2 * α) * (m.choose 2 : ℝ)
      ∧ (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
  have hδ : (0 : ℝ) < 1 - 2 * α := by linarith
  have hδ0 : (0 : ℝ) ≤ 1 - 2 * α := le_of_lt hδ
  have hfloor1 : ((m : ℕ) : ℝ) ≤ 2 / (1 - 2 * α) := by
    rw [hmfloor]
    exact Nat.floor_le (div_nonneg (by norm_num) hδ0)
  have hfloor2 : 2 / (1 - 2 * α) < ((m : ℕ) : ℝ) + 1 := by
    rw [hmfloor]
    have := Nat.lt_floor_add_one (2 / (1 - 2 * α))
    exact_mod_cast this
  -- δm ≤ 2 and 2 < δ(m + 1)
  have hA : (1 - 2 * α) * ((m : ℕ) : ℝ) ≤ 2 := by
    have h := (le_div_iff₀ hδ).mp hfloor1
    rw [mul_comm] at h
    exact h
  have hB : 2 < (1 - 2 * α) * (((m : ℕ) : ℝ) + 1) := by
    have h := (div_lt_iff₀ hδ).mp hfloor2
    rw [mul_comm] at h
    exact h
  -- 2C = m(m − 1), hence 2δC = δ · m(m − 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = ((m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hC : (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ) = ((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) := by
    have h : (((2 * m.choose 2 : ℕ) : ℝ)) = (((m * (m - 1) : ℕ) : ℝ)) := by
      exact_mod_cast Nat.two_mul_choose_two m
    push_cast at h
    rw [hcast] at h
    exact h
  have hCd : (1 - 2 * α) * ((m.choose 2 : ℕ) : ℝ) * 2
      = (1 - 2 * α) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) := by
    linear_combination (1 - 2 * α) * hC
  constructor
  · -- lower bound: (m + 1)(m + 4) ≤ 2m(m − 1) < δ (m + 1) m(m − 1) = 2δC (m + 1), so m + 4 < 2δC
    have hm1 : (1 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hm0 : (0 : ℝ) < ((m : ℕ) : ℝ) - 1 := by linarith
    have hm1p : (0 : ℝ) < ((m : ℕ) : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < ((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) :=
      mul_pos (by linarith) hm0
    have h1 := mul_lt_mul_of_pos_right hB hpos
    have hp : (0 : ℝ) ≤ (((m : ℕ) : ℝ) - 10) * (((m : ℕ) : ℝ) + 3) := by
      have hle : (10 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ m by omega)
      exact mul_nonneg (by linarith) (by linarith)
    have hp' : (((m : ℕ) : ℝ) - 10) * (((m : ℕ) : ℝ) + 3)
        = ((m : ℕ) : ℝ) ^ 2 - 7 * ((m : ℕ) : ℝ) - 30 := by ring
    have he1 : (((m : ℕ) : ℝ) + 1) * (((m : ℕ) : ℝ) + 4)
        = ((m : ℕ) : ℝ) ^ 2 + 5 * ((m : ℕ) : ℝ) + 4 := by ring
    have he2 : 2 * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1))
        = 2 * ((m : ℕ) : ℝ) ^ 2 - 2 * ((m : ℕ) : ℝ) := by ring
    have h5 : (((m : ℕ) : ℝ) + 1) * (((m : ℕ) : ℝ) + 4)
        ≤ 2 * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) := by linarith
    have h7 : (((m : ℕ) : ℝ) + 1) * (((m : ℕ) : ℝ) + 4)
        < (((m : ℕ) : ℝ) + 1) * ((1 - 2 * α) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1))) := by
      calc (((m : ℕ) : ℝ) + 1) * (((m : ℕ) : ℝ) + 4)
          ≤ 2 * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) := h5
        _ < (1 - 2 * α) * (((m : ℕ) : ℝ) + 1) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) := h1
        _ = (((m : ℕ) : ℝ) + 1) * ((1 - 2 * α) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1))) := by
            ring
    have h8 : ((m : ℕ) : ℝ) + 4 < (1 - 2 * α) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) :=
      lt_of_mul_lt_mul_left h7 (le_of_lt hm1p)
    have h3n : 2 * (m / 2) ≤ m := by omega
    have h3 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast h3n
    have h4 : ((m / 2 + 2 : ℕ) : ℝ) = ((m / 2 : ℕ) : ℝ) + 2 := by push_cast; ring
    -- 2 (m/2 + 2) ≤ m + 4 < 2δC
    linarith
  · -- upper bound: δm ≤ 2, hence 2δC = δ m (m − 1) ≤ 2(m − 1)
    have hm1 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) - 1 := by linarith
    have h1 : ((1 - 2 * α) * ((m : ℕ) : ℝ)) * (((m : ℕ) : ℝ) - 1) ≤ 2 * (((m : ℕ) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hA hm1
    have h2 : (1 - 2 * α) * ((m.choose 2 : ℕ) : ℝ) * 2 ≤ 2 * (((m : ℕ) : ℝ) - 1) := by
      calc (1 - 2 * α) * ((m.choose 2 : ℕ) : ℝ) * 2
          = (1 - 2 * α) * (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) := hCd
        _ = ((1 - 2 * α) * ((m : ℕ) : ℝ)) * (((m : ℕ) : ℝ) - 1) := by ring
        _ ≤ 2 * (((m : ℕ) : ℝ) - 1) := h1
    rw [hcast]
    linarith

/-- **The constant-`2` corollary.**  For `0 ≤ α < 1/2` let `m = ⌊2/(1 − 2α)⌋`.  If `m ≥ 10` and
`n ≥ 100(10m + 1)`, then `m < F(n, α)`. -/
theorem F_gt_of_floor_two_delta_thm (α : ℝ) (hα : 0 ≤ α) (hαhalf : α < 1 / 2)
    (m : ℕ) (hm : 10 ≤ m) (hmfloor : m = Nat.floor (2 / (1 - 2 * α)))
    (hn : 100 * (10 * m + 1) ≤ n) : m < F n α := by
  obtain ⟨hlo, hhi⟩ := delta_window_of_floor m α hα hαhalf hm hmfloor
  exact F_gt_of_delta_thm m α hα hm hlo hhi hn

end Erdos563Struct

end
