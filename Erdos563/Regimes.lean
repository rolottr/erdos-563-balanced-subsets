module

public import Erdos563.Symmetric

/-!
# The three regimes of a symmetric window (Erdős #563)

An `α`-window of size `m` is the interval of integers `[a, b]` with `a + b = binom m 2`: it is symmetric,
because one may take `a = ⌊α · binom m 2⌋ + 1` and `b = binom m 2 − a` (`window_of_alpha`).  Under the
propagation of `Propagation.lean` (`winLo`, `winHi`) a symmetric window stays symmetric
(`winLo_add_winHi`), so it is described at every size by one number, its width `σ`
(`2 * winLo + σ = binom (m + i) 2`; `σ = winHi − winLo` while it is non-empty).

Write the size as `j = m + i`.  The step lemmas are exact (`width_even_step`, `width_odd_step_down`,
`width_odd_step_up`, `width_step_supercritical`):

* at an even size `j = 2k` with `σ ≤ j − 2` the width does not change;
* at an odd size `j = 2k + 1` the width moves by one: `σ' = σ − 1` if `σ ≤ k − 1`, and `σ' = σ + 1` if
  `k ≤ σ ≤ j − 2`;
* a window with `σ ≥ j − 1` stays non-empty at the next size and its width grows.

Hence the **dichotomy** for a symmetric window of width `σ` at size `m ≥ 3`:

| regime | condition | behaviour |
|---|---|---|
| dying | `σ < ⌊m/2⌋` | the width loses one integer at every odd step; the window is empty (by exactly one) at the size `m + 2σ + 2` (`m` even) or `m + 2σ + 1` (`m` odd) and at no earlier size (`dying_from_odd` gives the widths at every earlier size and the death; `dying_window_even_thm`, `dying_window_odd_thm` state the death alone) |
| subcritical | `⌊m/2⌋ ≤ σ ≤ m − 2` | the width gains one integer at every odd step; non-empty at every size (`subcritical_window_even_thm`, `subcritical_window_odd_thm`) |
| supercritical | `σ ≥ m − 1` | non-empty at every size, width growing (`supercritical_window_thm`) |

So the window-propagation method of v0.1.1 and v0.2.0 proves `m < F n α` exactly for the dying windows, and
its uniform bound `D + 2 ≤ F(n, α)` (v0.2.0; constant `1` in `(1 − 2α)⁻¹`) is the best that method can give:
no symmetric window with relative width `ρ_m = σ / binom m 2` and `m · ρ_m ≥ 1` ever dies.  What the method
gives for *every* `α` is `F_gt_of_dichotomy_thm` (the `α`-window of size `m` has width `σ` with `2σ < 2⌊m/2⌋`,
and `n ≥ m + 2σ + 2`) and, in terms of `α`, `F_ge_of_dichotomy_thm`: `0 ≤ α`,
`(1 − 2α) · binom m 2 ≤ ⌊m/2⌋` and `n ≥ m + 2⌊m/2⌋` imply `m < F n α`.  The subcritical windows need a
second-order argument; that is `Variance.lean`.

Every proof is arithmetic: a step of the recursion is one division, and the dividend is written as
`quotient * divisor − ρ` (`winLo_step_of_eq`).
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

/-! ### Binomial coefficients and division -/

theorem choose_two_even (k : ℕ) : (2 * k).choose 2 = k * (2 * k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The same without subtraction: `binom (2k) 2 = 2k² − k`, so `binom (2k) 2 + k = 2k²`. -/
theorem choose_two_even' (k : ℕ) : (2 * k).choose 2 + k = 2 * k * k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    norm_num
  · rw [choose_two_even k]
    have h : 2 * k - 1 + 1 = 2 * k := by omega
    calc k * (2 * k - 1) + k = k * (2 * k - 1) + k * 1 := by ring
      _ = k * ((2 * k - 1) + 1) := by rw [mul_add]
      _ = k * (2 * k) := by rw [h]
      _ = 2 * k * k := by ring

theorem choose_two_odd (k : ℕ) : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
  rw [Nat.choose_two_right, show 2 * k + 1 - 1 = 2 * k from by omega, Nat.mul_comm (2 * k + 1) (2 * k),
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The next binomial coefficient: `binom (j + 1) 2 = binom j 2 + j`. -/
theorem choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- `(Q * d + r) / d = Q` for `r < d`. -/
theorem div_add_mul_cancel (Q r d : ℕ) (hd : 0 < d) (hr : r < d) : (Q * d + r) / d = Q := by
  rw [Nat.add_comm, mul_comm Q d, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- The two divisions of one propagation step.  If `x = d * q + r` with `r < d` and `x + y = d * C`, then
`⌈x / d⌉ + ⌊y / d⌋ = C`. -/
theorem step_divisions (x y d C q r : ℕ) (hd : 0 < d) (hr : r < d) (hx : d * q + r = x)
    (hxy : x + y = d * C) : (x + d - 1) / d + y / d = C := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    rw [Nat.add_zero] at hx
    have hqc : q ≤ C := by
      refine Nat.le_of_mul_le_mul_left ?_ hd
      calc d * q = x := by omega
        _ ≤ x + y := Nat.le_add_right _ _
        _ = d * C := hxy
    have hxq : x + d - 1 = q * d + (d - 1) := by
      have h1 : q * d = d * q := mul_comm q d
      omega
    have hy : y = (C - q) * d := by
      have hsub : (C - q) * d = C * d - q * d := Nat.sub_mul C q d
      have h2 : C * d = d * C := mul_comm C d
      have h3 : q * d = d * q := mul_comm q d
      omega
    rw [hxq, hy, div_add_mul_cancel q (d - 1) d hd (by omega), Nat.mul_div_cancel _ hd]
    omega
  · have hqc : q + 1 ≤ C := by
      by_contra h
      have hmul : d * C ≤ d * q := Nat.mul_le_mul_left d (by omega)
      omega
    have hle : d * q + d ≤ d * C := by
      have hmul := Nat.mul_le_mul_left d hqc
      calc d * q + d = d * (q + 1) := by ring
        _ ≤ d * C := hmul
    have hxq : x + d - 1 = d * (q + 1) + (r - 1) := by
      have h1 : d * (q + 1) = d * q + d := by ring
      omega
    have hy : y = d * (C - (q + 1)) + (d - r) := by
      have hsub : d * (C - (q + 1)) = d * C - (d * q + d) := by
        rw [Nat.mul_sub d C (q + 1), Nat.mul_add, mul_one]
      omega
    rw [hxq, hy, mul_comm d (q + 1), mul_comm d (C - (q + 1)),
      div_add_mul_cancel _ (r - 1) d hd (by omega), div_add_mul_cancel _ (d - r) d hd (by omega)]
    omega

/-! ### Symmetry is preserved -/

/-- A symmetric window stays symmetric: `winLo + winHi = binom (m + i) 2` at every size. -/
theorem winLo_add_winHi (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) : ∀ i : ℕ,
    winLo m a i + winHi m b i = (m + i).choose 2 := by
  intro i
  induction i with
  | zero => simpa [winLo, winHi] using hab
  | succ i ih =>
    obtain ⟨d, hd, hd1, hd2⟩ : ∃ d, m + i - 1 = d ∧ d + 1 = m + i ∧ d + 2 = m + i + 1 :=
      ⟨m + i - 1, rfl, by omega, by omega⟩
    rw [← hd1] at ih
    have hstepLo : winLo m a (i + 1) = ((d + 2) * winLo m a i + d - 1) / d := by
      show ((m + i + 1) * winLo m a i + (m + i - 1) - 1) / (m + i - 1) = _
      rw [← hd2, ← hd]
    have hstepHi : winHi m b (i + 1) = (d + 2) * winHi m b i / d := by
      show (m + i + 1) * winHi m b i / (m + i - 1) = _
      rw [← hd2, ← hd]
    have hd0 : 0 < d := by omega
    have htwo : 2 * (d + 1).choose 2 = (d + 1) * d := by
      have := two_mul_choose_two (d - 1)
      have hm2 : d - 1 + 2 = d + 1 := by omega
      rw [hm2] at this
      rw [show d - 1 + 1 = d from by omega] at this
      exact this
    have hxy : (d + 2) * winLo m a i + (d + 2) * winHi m b i = d * ((d + 2).choose 2) := by
      rw [← mul_add, ih, choose_two_succ (d + 1)]
      nlinarith [htwo]
    rw [hstepLo, hstepHi, show m + (i + 1) = d + 2 from by omega]
    have hC := hxy
    exact step_divisions ((d + 2) * winLo m a i) ((d + 2) * winHi m b i) d ((d + 2).choose 2)
      (((d + 2) * winLo m a i) / d) (((d + 2) * winLo m a i) % d) hd0 (Nat.mod_lt _ hd0)
      (Nat.div_add_mod _ _) hC

/-- In a symmetric window the upper end is `binom (m + i) 2 − winLo`. -/
theorem winHi_sub_winLo (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (i : ℕ) :
    winHi m b i = (m + i).choose 2 - winLo m a i := by
  have := winLo_add_winHi m a b hm hab i
  omega

/-- In a symmetric window: non-empty iff `2 * winLo ≤ binom (m + i) 2`. -/
theorem winHi_le_winLo_iff (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (i : ℕ) :
    winLo m a i ≤ winHi m b i ↔ 2 * winLo m a i ≤ (m + i).choose 2 := by
  rw [winHi_sub_winLo m a b hm hab i]
  omega

/-- In a symmetric window: if `2 * winLo = binom (m + i) 2 + 1` then the window is empty by exactly one. -/
theorem winHi_add_one_eq_winLo_of (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (i : ℕ)
    (h : 2 * winLo m a i = (m + i).choose 2 + 1) : winHi m b i + 1 = winLo m a i := by
  rw [winHi_sub_winLo m a b hm hab i]
  omega

/-! ### One step of the recursion in terms of the width -/

/-- Even step: at the even size `m + i = 2k` a window of width `σ ≤ 2k − 2` keeps its width. -/
theorem width_even_step (m a i k σ : ℕ) (hk : 1 ≤ k) (hj : m + i = 2 * k) (hσ : σ + 2 ≤ 2 * k)
    (hA : 2 * winLo m a i + σ = (2 * k).choose 2) :
    winLo m a (i + 1) = winLo m a i + k := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, s + 2 = 2 * k + 1 ∧ m + i - 1 = s := by
    refine ⟨2 * k - 1, by omega, by omega⟩
  rw [choose_two_even k, show 2 * k - 1 = s from by omega] at hA
  obtain ⟨r, hr⟩ : ∃ r, r + σ + 2 = s + 1 := ⟨s - 1 - σ, by omega⟩
  refine winLo_step_of_eq m a i _ _ r s (by omega) hs2 rfl ?_ (by omega)
  nlinarith [hA, hr]

/-- Parity: if `2 * A + σ = binom (2k + 1) 2` then `σ` and `k` have the same parity; so `σ + 1 ≤ k`
implies `σ + 2 ≤ k`. -/
theorem odd_width_lt (A k σ : ℕ) (hA : 2 * A + σ = (2 * k + 1).choose 2) (h : σ + 1 ≤ k) :
    σ + 2 ≤ k := by
  by_contra hc
  have hk' : k = σ + 1 := by omega
  have hA' : 2 * A + σ = (2 * k + 1).choose 2 := hA
  rw [hk', choose_two_odd (σ + 1)] at hA'
  have hodd : 2 * A = 2 * (σ * σ + 2 * σ + 1) + 1 := by
    linear_combination hA'
  omega

/-- Odd step, dying side: at the odd size `m + i = 2k + 1` a window of width `σ ≤ k − 1` loses one. -/
theorem width_odd_step_down (m a i k σ : ℕ) (hk : 1 ≤ k) (hj : m + i = 2 * k + 1)
    (hσ : σ + 1 ≤ k) (hA : 2 * winLo m a i + σ = (2 * k + 1).choose 2) :
    winLo m a (i + 1) = winLo m a i + k + 1 := by
  obtain ⟨r, hr⟩ : ∃ r, r + σ + 1 = k := ⟨k - σ - 1, by omega⟩
  refine winLo_step_of_eq m a i _ _ r (2 * k) (by omega) (by omega) rfl ?_ (by omega)
  rw [choose_two_odd] at hA
  nlinarith [hA]

/-- Odd step, growing side: at the odd size `m + i = 2k + 1` a window of width `k ≤ σ ≤ 2k − 1`
gains one. -/
theorem width_odd_step_up (m a i k σ : ℕ) (hk : 1 ≤ k) (hj : m + i = 2 * k + 1)
    (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k) (hA : 2 * winLo m a i + σ = (2 * k + 1).choose 2) :
    winLo m a (i + 1) = winLo m a i + k := by
  obtain ⟨r, hr⟩ : ∃ r, r + σ + 1 = 3 * k := ⟨3 * k - σ - 1, by omega⟩
  refine winLo_step_of_eq m a i _ _ r (2 * k) (by omega) (by omega) rfl ?_ (by omega)
  rw [choose_two_odd] at hA
  nlinarith [hA]

/-- Supercritical step: at the size `m + i = d + 1` (`d ≥ 2`), a window whose width `σ` satisfies
`d + 2 * winLo + s = binom (d + 1) 2` (i.e. `σ = d + s ≥ d`) is non-empty at the next size with width at
least `d`, i.e. at least `j − 1` there.  Only the lower end is used. -/
theorem width_step_supercritical (m a i d s : ℕ) (hd : 2 ≤ d) (hj : m + i = d + 1)
    (hσ : d + 2 * winLo m a i + s = (d + 1).choose 2) :
    (d + 1) + 2 * winLo m a (i + 1) ≤ (d + 2).choose 2 := by
  have hstep : winLo m a (i + 1)
      = ((m + i + 1) * winLo m a i + (m + i - 1) - 1) / (m + i - 1) := rfl
  have hd0 : 0 < m + i - 1 := by omega
  have hdiv : (m + i - 1) * winLo m a (i + 1) ≤ (m + i + 1) * winLo m a i + (m + i - 1) - 1 := by
    rw [hstep]
    exact Nat.mul_div_le _ _
  obtain ⟨t, ht⟩ : ∃ t, (m + i - 1) * winLo m a (i + 1) + t + 1
      = (m + i + 1) * winLo m a i + (m + i - 1) :=
    ⟨(m + i + 1) * winLo m a i + (m + i - 1) - 1 - (m + i - 1) * winLo m a (i + 1), by omega⟩
  rw [hj] at ht
  rw [show d + 1 - 1 = d from by omega, show d + 1 + 1 = d + 2 from by omega] at ht
  have h2C : 2 * (d + 1).choose 2 = d * (d + 1) := by
    have h := two_mul_choose_two (d - 1)
    have hm2 : d - 1 + 2 = d + 1 := by omega
    rw [hm2, show d - 1 + 1 = d from by omega] at h
    exact h.trans (mul_comm _ _)
  set A := winLo m a i with hAdef
  set L := winLo m a (i + 1) with hLdef
  have hkey : d * (2 * L + s + 1) + 2 * (t + s + 1) = d * ((d + 1).choose 2 + 2) := by
    linear_combination 2 * ht + (d + 2) * hσ + h2C
  have hlt : d * (2 * L + s + 1) < d * ((d + 1).choose 2 + 2) := by
    have h2 : 2 * (t + s + 1) ≥ 2 := by omega
    omega
  have hcancel : 2 * L + s + 1 < (d + 1).choose 2 + 2 := Nat.lt_of_mul_lt_mul_left hlt
  have hC : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := choose_two_succ _
  rw [hC]
  omega

/-! ### Two steps: from an odd size to the next odd size -/

/-- Two steps, dying side: from the odd size `2k + 1` with width `σ + 1 ≤ k − 1` to the odd size
`2k + 3`, where the width is `σ`; it is `σ` at the even size in between as well. -/
theorem width_two_step_down (m a i k σ : ℕ) (hk : 1 ≤ k) (hj : m + i = 2 * k + 1)
    (hkσ : σ + 2 ≤ k) (hA : 2 * winLo m a i + (σ + 1) = (m + i).choose 2) :
    2 * winLo m a (i + 1) + σ = (m + i + 1).choose 2
      ∧ 2 * winLo m a (i + 2) + σ = (m + i + 2).choose 2 := by
  have hs1 : winLo m a (i + 1) = winLo m a i + k + 1 :=
    width_odd_step_down m a i k (σ + 1) hk hj (by omega) (by rw [← hj]; exact hA)
  have hA' := hA
  rw [hj, choose_two_odd k] at hA'
  have hw1 : 2 * winLo m a (i + 1) + σ = (m + i + 1).choose 2 := by
    rw [hs1, show m + i + 1 = 2 * (k + 1) from by omega, choose_two_even (k + 1),
      show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
    nlinarith [hA']
  have hA2 : 2 * winLo m a (i + 1) + σ = (2 * (k + 1)).choose 2 := by
    rw [hw1, show m + i + 1 = 2 * (k + 1) from by omega]
  have hs2 : winLo m a (i + 2) = winLo m a (i + 1) + (k + 1) :=
    width_even_step m a (i + 1) (k + 1) σ (by omega) (by omega) (by omega) hA2
  refine ⟨hw1, ?_⟩
  rw [hs2, choose_two_succ]
  nlinarith [hw1]

/-- Two steps, growing side: from the odd size `2k + 1` with width `k ≤ σ ≤ 2k − 1` to the odd size
`2k + 3`, where the width is `σ + 1`; it is `σ + 1` at the even size in between as well. -/
theorem width_two_step_up (m a i k σ : ℕ) (hk : 1 ≤ k) (hj : m + i = 2 * k + 1)
    (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k) (hA : 2 * winLo m a i + σ = (m + i).choose 2) :
    2 * winLo m a (i + 1) + (σ + 1) = (m + i + 1).choose 2
      ∧ 2 * winLo m a (i + 2) + (σ + 1) = (m + i + 2).choose 2 := by
  have hs1 : winLo m a (i + 1) = winLo m a i + k :=
    width_odd_step_up m a i k σ hk hj hkσ (by omega) (by rw [← hj]; exact hA)
  have hA' := hA
  rw [hj, choose_two_odd k] at hA'
  have hw1 : 2 * winLo m a (i + 1) + (σ + 1) = (m + i + 1).choose 2 := by
    rw [hs1, show m + i + 1 = 2 * (k + 1) from by omega, choose_two_even (k + 1),
      show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
    nlinarith [hA']
  have hA2 : 2 * winLo m a (i + 1) + (σ + 1) = (2 * (k + 1)).choose 2 := by
    rw [hw1, show m + i + 1 = 2 * (k + 1) from by omega]
  have hs2 : winLo m a (i + 2) = winLo m a (i + 1) + (k + 1) :=
    width_even_step m a (i + 1) (k + 1) (σ + 1) (by omega) (by omega) (by omega) hA2
  refine ⟨hw1, ?_⟩
  rw [hs2, choose_two_succ]
  nlinarith [hw1]

/-! ### The dying regime -/

/-- Dying regime from an odd size `m + i₀ = 2k + 1` with width `σ ≤ k − 1`: the width is `σ − t` at the
sizes `m + i₀ + 2t` (`t ≤ σ`) and `σ − t − 1` at the sizes `m + i₀ + 2t + 1` (`t < σ`), the window is a
single integer at the size `m + i₀ + 2σ`, and it is empty by exactly one at the size `m + i₀ + 2σ + 1`. -/
theorem dying_from_odd (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (i₀ k σ : ℕ)
    (hk : 1 ≤ k) (hj : m + i₀ = 2 * k + 1) (hσ : σ + 1 ≤ k)
    (hA : 2 * winLo m a i₀ + σ = (m + i₀).choose 2) :
    (∀ t : ℕ, t ≤ σ → 2 * winLo m a (i₀ + 2 * t) + (σ - t) = (m + i₀ + 2 * t).choose 2) ∧
      (∀ t : ℕ, t + 1 ≤ σ →
        2 * winLo m a (i₀ + 2 * t + 1) + (σ - t - 1) = (m + i₀ + 2 * t + 1).choose 2) ∧
      winHi m b (i₀ + 2 * σ + 1) + 1 = winLo m a (i₀ + 2 * σ + 1) := by
  have key : ∀ t : ℕ, t + 1 ≤ σ →
      2 * winLo m a (i₀ + 2 * t) + (σ - t) = (m + i₀ + 2 * t).choose 2 →
      2 * winLo m a (i₀ + 2 * t + 1) + (σ - t - 1) = (m + i₀ + 2 * t + 1).choose 2 ∧
        2 * winLo m a (i₀ + 2 * t + 2) + (σ - t - 1) = (m + i₀ + 2 * t + 2).choose 2 := by
    intro t ht hprev
    have hprev' : 2 * winLo m a (i₀ + 2 * t) + (σ - t - 1 + 1) = (m + (i₀ + 2 * t)).choose 2 := by
      rw [show σ - t - 1 + 1 = σ - t from by omega, ← Nat.add_assoc]
      exact hprev
    have hodd : m + (i₀ + 2 * t) = 2 * (k + t) + 1 := by omega
    obtain ⟨hw1, hw2⟩ := width_two_step_down m a (i₀ + 2 * t) (k + t) (σ - t - 1) (by omega) hodd
      (by omega) hprev'
    exact ⟨by simpa [Nat.add_assoc] using hw1, by simpa [Nat.add_assoc] using hw2⟩
  have main : ∀ t : ℕ, t ≤ σ → 2 * winLo m a (i₀ + 2 * t) + (σ - t) = (m + i₀ + 2 * t).choose 2 := by
    intro t
    induction t with
    | zero => simpa using hA
    | succ t ih =>
      intro ht
      obtain ⟨hw1, hw2⟩ := key t ht (ih (by omega))
      have hw2' : 2 * winLo m a (i₀ + 2 * (t + 1)) + (σ - (t + 1))
          = (m + i₀ + 2 * (t + 1)).choose 2 := by
        rw [show i₀ + 2 * (t + 1) = i₀ + 2 * t + 2 from by ring,
          show σ - (t + 1) = σ - t - 1 from by omega,
          show m + i₀ + 2 * (t + 1) = m + i₀ + 2 * t + 2 from by ring]
        exact hw2
      exact hw2'
  refine ⟨main, fun t ht => (key t ht (main t (by omega))).1, ?_⟩
  · have hzero : m + (i₀ + 2 * σ) = 2 * (k + σ) + 1 := by omega
    have hw0 : 2 * winLo m a (i₀ + 2 * σ) = (2 * (k + σ) + 1).choose 2 := by
      have h := main σ (le_refl σ)
      rw [Nat.sub_self, Nat.add_zero, Nat.add_assoc] at h
      rw [h, hzero]
    have hs : winLo m a (i₀ + 2 * σ + 1) = winLo m a (i₀ + 2 * σ) + (k + σ) + 1 :=
      width_odd_step_down m a (i₀ + 2 * σ) (k + σ) 0 (by omega) hzero (by omega)
        (by rw [hw0, Nat.add_zero])
    have hdist : 2 * (winLo m a (i₀ + 2 * σ) + (k + σ) + 1)
        = 2 * winLo m a (i₀ + 2 * σ) + 2 * ((k + σ) + 1) := by ring
    have hdeath : 2 * winLo m a (i₀ + 2 * σ + 1) = (m + (i₀ + 2 * σ + 1)).choose 2 + 1 := by
      rw [hs, hdist, hw0, show m + (i₀ + 2 * σ + 1) = 2 * (k + σ) + 1 + 1 from by omega,
        choose_two_succ (2 * (k + σ) + 1), choose_two_odd (k + σ)]
      ring
    exact winHi_add_one_eq_winLo_of m a b hm hab (i₀ + 2 * σ + 1) hdeath

/-- Dying regime at an odd size `m = 2k + 1`: width `σ ≤ k − 1`, i.e. `σ < ⌊m/2⌋`; the window is empty at
the size `m + 2σ + 1`. -/
theorem dying_window_odd_thm (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hσ : σ + 1 ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 1) + 1 = winLo m a (2 * σ + 1) := by
  have hA0 : 2 * winLo m a 0 + σ = (m + 0).choose 2 := by
    simpa [winLo] using hA
  have h := (dying_from_odd m a b hm hab 0 k σ hk (by omega) hσ hA0).2.2
  simpa using h

/-- Dying regime at an even size `m = 2k + 2`: width `σ ≤ k`, i.e. `σ < ⌊m/2⌋`; the even step keeps the
width, the odd dynamics start at the size `m + 1 = 2(k + 1) + 1`, and the window is empty at the size
`m + 2σ + 2`. -/
theorem dying_window_even_thm (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 2) (hσ : σ ≤ k) (hA : 2 * a + σ = m.choose 2) :
    winHi m b (2 * σ + 2) + 1 = winLo m a (2 * σ + 2) := by
  have hA' : 2 * winLo m a 0 + σ = (2 * (k + 1)).choose 2 := by
    rw [show winLo m a 0 = a from rfl, show 2 * (k + 1) = 2 * k + 2 from by omega, ← hmk]
    exact hA
  have hs1 : winLo m a 1 = winLo m a 0 + (k + 1) :=
    width_even_step m a 0 (k + 1) σ (by omega) (by omega) (by omega) hA'
  have hA'' : 2 * winLo m a 0 + σ + (k + 1) = 2 * (k + 1) * (k + 1) := by
    rw [← choose_two_even' (k + 1), hA']
  have hA1 : 2 * winLo m a 1 + σ = (m + 1).choose 2 := by
    rw [hs1, show m + 1 = 2 * (k + 1) + 1 from by omega, choose_two_odd (k + 1)]
    nlinarith [hA'']
  have h := (dying_from_odd m a b hm hab 1 (k + 1) σ (by omega) (by omega) (by omega) hA1).2.2
  simpa only [show 1 + 2 * σ + 1 = 2 * σ + 2 from by omega] using h

/-! ### The subcritical and supercritical regimes -/

/-- Subcritical regime from an odd size `m + i₀ = 2k + 1` with `k ≤ σ ≤ 2k − 1`: the width is `σ + t`
at the sizes `m + i₀ + 2t` and `σ + t + 1` at the sizes `m + i₀ + 2t + 1`.  (That the window is non-empty
at every size is added in `subcritical_window_odd_thm`.) -/
theorem subcritical_from_odd (m a b : ℕ) (_hm : 3 ≤ m) (_hab : a + b = m.choose 2) (i₀ k σ : ℕ)
    (hk : 1 ≤ k) (hj : m + i₀ = 2 * k + 1) (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k)
    (hA : 2 * winLo m a i₀ + σ = (m + i₀).choose 2) :
    ∀ t : ℕ, 2 * winLo m a (i₀ + 2 * t) + (σ + t) = (m + i₀ + 2 * t).choose 2 ∧
      2 * winLo m a (i₀ + 2 * t + 1) + (σ + t + 1) = (m + i₀ + 2 * t + 1).choose 2 := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simpa using hA, ?_⟩
    simpa [Nat.zero_add, Nat.add_assoc] using (width_two_step_up m a i₀ k σ hk hj hkσ hσ hA).1
  | succ t ih =>
    have hodd : m + (i₀ + 2 * t) = 2 * (k + t) + 1 := by omega
    have hprev : 2 * winLo m a (i₀ + 2 * t) + (σ + t) = (m + (i₀ + 2 * t)).choose 2 := by
      convert ih.1 using 1
      ring_nf
    have hup := width_two_step_up m a (i₀ + 2 * t) (k + t) (σ + t) (by omega) hodd (by omega)
      (by omega) hprev
    have hw1 : 2 * winLo m a (i₀ + 2 * (t + 1)) + (σ + (t + 1))
        = (m + i₀ + 2 * (t + 1)).choose 2 := by
      simpa [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hup.2
    have hodd' : m + (i₀ + 2 * (t + 1)) = 2 * (k + (t + 1)) + 1 := by omega
    obtain ⟨hu1, hu2⟩ := width_two_step_up m a (i₀ + 2 * (t + 1)) (k + (t + 1)) (σ + (t + 1))
      (by omega) hodd' (by omega) (by omega) (by
        simpa [Nat.add_assoc] using hw1)
    exact ⟨hw1, by simpa [Nat.add_assoc] using hu1⟩

/-- Subcritical regime at an odd size `m = 2k + 1` (`k ≤ σ ≤ 2k − 1`): the width is `σ + t` at the
sizes `m + 2t` and `σ + t + 1` at the sizes `m + 2t + 1`; the window is non-empty at every size. -/
theorem subcritical_window_odd_thm (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ) (hk : 1 ≤ k)
    (hmk : m = 2 * k + 1) (hkσ : k ≤ σ) (hσ : σ + 1 ≤ 2 * k) (hA : 2 * a + σ = m.choose 2) :
    (∀ t : ℕ, 2 * winLo m a (2 * t) + (σ + t) = (m + 2 * t).choose 2 ∧
        2 * winLo m a (2 * t + 1) + (σ + t + 1) = (m + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i := by
  have h := subcritical_from_odd m a b hm hab 0 k σ hk (by omega) hkσ hσ (by simpa [winLo] using hA)
  have h1 : ∀ t : ℕ, 2 * winLo m a (2 * t) + (σ + t) = (m + 2 * t).choose 2 := fun t => by
    simpa [Nat.zero_add, Nat.add_assoc] using (h t).1
  have h2 : ∀ t : ℕ, 2 * winLo m a (2 * t + 1) + (σ + t + 1) = (m + 2 * t + 1).choose 2 := fun t => by
    simpa [Nat.zero_add, Nat.add_assoc] using (h t).2
  refine ⟨fun t => ⟨h1 t, h2 t⟩, ?_⟩
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  rcases ht with rfl | rfl
  · rw [winHi_le_winLo_iff m a b hm hab]
    have h := h1 t
    have h' : 2 * winLo m a (2 * t) + (σ + t) = (m + (2 * t)).choose 2 := by
      convert h using 1
    omega
  · rw [winHi_le_winLo_iff m a b hm hab]
    have h := h2 t
    have h' : 2 * winLo m a (2 * t + 1) + (σ + t + 1) = (m + (2 * t + 1)).choose 2 := by
      convert h using 1
    omega

/-- Subcritical regime at an even size `m = 2k + 2` (`k + 1 ≤ σ ≤ 2k`): the width is `σ` at the size
`m`, `σ + t` at the sizes `m + 1 + 2t` and `σ + t + 1` at the sizes `m + 1 + 2t + 1`; the window is
non-empty at every size. -/
theorem subcritical_window_even_thm (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (k σ : ℕ)
    (hk : 1 ≤ k) (hmk : m = 2 * k + 2) (hkσ : k + 1 ≤ σ) (hσ : σ + 2 ≤ 2 * k + 2)
    (hA : 2 * a + σ = m.choose 2) :
    (2 * winLo m a 1 + σ = (m + 1).choose 2 ∧
      ∀ t : ℕ, 2 * winLo m a (1 + 2 * t) + (σ + t) = (m + 1 + 2 * t).choose 2 ∧
        2 * winLo m a (1 + 2 * t + 1) + (σ + t + 1) = (m + 1 + 2 * t + 1).choose 2) ∧
      ∀ i : ℕ, winLo m a i ≤ winHi m b i := by
  have hA' : 2 * winLo m a 0 + σ = (2 * (k + 1)).choose 2 := by
    rw [show winLo m a 0 = a from rfl, show 2 * (k + 1) = 2 * k + 2 from by omega, ← hmk]
    exact hA
  have hs1 : winLo m a 1 = winLo m a 0 + (k + 1) :=
    width_even_step m a 0 (k + 1) σ (by omega) (by omega) (by omega) hA'
  have hA'' : 2 * winLo m a 0 + σ + (k + 1) = 2 * (k + 1) * (k + 1) := by
    rw [← choose_two_even' (k + 1), hA']
  have hA1 : 2 * winLo m a 1 + σ = (m + 1).choose 2 := by
    rw [hs1, show m + 1 = 2 * (k + 1) + 1 from by omega, choose_two_odd (k + 1)]
    nlinarith [hA'']
  have h := subcritical_from_odd m a b hm hab 1 (k + 1) σ (by omega) (by omega) (by omega) (by omega) hA1
  have h1 : ∀ t : ℕ, 2 * winLo m a (1 + 2 * t) + (σ + t) = (m + 1 + 2 * t).choose 2 := fun t => by
    simpa [Nat.add_assoc] using (h t).1
  have h2 : ∀ t : ℕ, 2 * winLo m a (1 + 2 * t + 1) + (σ + t + 1) = (m + 1 + 2 * t + 1).choose 2 :=
    fun t => by simpa [Nat.add_assoc] using (h t).2
  refine ⟨⟨hA1, fun t => ⟨h1 t, h2 t⟩⟩, ?_⟩
  intro i
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [winHi_le_winLo_iff m a b hm hab]
    have hz : 2 * winLo m a 0 + σ = m.choose 2 := by
      have h1 : (2 * (k + 1)).choose 2 = (2 * k + 2).choose 2 := by congr 1
      have h2 := hA'
      rw [hmk] at h2 ⊢
      exact h2.trans h1
    simp only [winLo, Nat.add_zero]
    omega
  · obtain ⟨t, ht⟩ : ∃ t, i = 1 + 2 * t ∨ i = 1 + 2 * t + 1 := ⟨(i - 1) / 2, by omega⟩
    rcases ht with rfl | rfl
    · rw [winHi_le_winLo_iff m a b hm hab]
      have h := h1 t
      have h' : 2 * winLo m a (1 + 2 * t) + (σ + t) = (m + (1 + 2 * t)).choose 2 := by
        convert h using 1
        ring_nf
      omega
    · rw [winHi_le_winLo_iff m a b hm hab]
      have h := h2 t
      have h' : 2 * winLo m a (1 + 2 * t + 1) + (σ + t + 1) = (m + (1 + 2 * t + 1)).choose 2 := by
        convert h using 1
        ring_nf
      omega

/-- Supercritical regime: a window of width `σ ≥ m − 1` at the size `m ≥ 3` is non-empty at every size,
and its width at the size `m + i` is at least `m + i − 1` (so it grows at every step). -/
theorem supercritical_window_thm (m a b : ℕ) (hm : 3 ≤ m) (hab : a + b = m.choose 2) (s : ℕ)
    (hσ : (m - 1) + 2 * a + s = m.choose 2) (i : ℕ) :
    (m + i - 1) + 2 * winLo m a i ≤ (m + i).choose 2 ∧ winLo m a i ≤ winHi m b i := by
  induction i with
  | zero =>
    rw [winHi_le_winLo_iff m a b hm hab, Nat.add_zero]
    constructor
    · simp only [winLo]
      have := hσ
      omega
    · simp only [winLo]
      have := hσ
      omega
  | succ i ih =>
    have hprev := ih.1
    obtain ⟨s', hs'⟩ : ∃ s', (m + i - 1) + 2 * winLo m a i + s' = (m + i).choose 2 :=
      ⟨(m + i).choose 2 - ((m + i - 1) + 2 * winLo m a i), by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, m + i - 1 = d := ⟨m + i - 1, rfl⟩
    have hmi : m + i = d + 1 := by omega
    have hstep := width_step_supercritical m a i d s' (by omega) hmi
      (by rw [hd, hmi] at hs'; exact hs')
    have hle : winLo m a (i + 1) ≤ winHi m b (i + 1) := by
      rw [winHi_le_winLo_iff m a b hm hab]
      have h2 : m + (i + 1) = d + 2 := by omega
      rw [h2]
      have hstep' := hstep
      omega
    constructor
    · have h1 : m + (i + 1) - 1 = d + 1 := by omega
      have h2 : m + (i + 1) = d + 2 := by omega
      rw [h1, h2]
      exact hstep
    · exact hle

/-! ### Consequences for `F` -/

/-- Every dying window gives a lower bound on `F`: if the `α`-window of size `m` lies in `[a, b]` and the
propagated window is empty at the size `j ≤ n`, then `m < F n α`. -/
theorem F_gt_of_dead_window (m a b j : ℕ) (hm : 3 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n)
    (hdead : winHi m b (j - m) + 1 ≤ winLo m a (j - m))
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) : m < F n α :=
  F_gt_of_window_dead_thm m a b j hm hmj hjn (by omega) hwin

/-- The `α`-window of size `m` for `0 ≤ α`: every integer strictly between `α · binom m 2` and
`(1 − α) · binom m 2` lies in `[⌊α · binom m 2⌋ + 1, binom m 2 − ⌊α · binom m 2⌋ − 1]`. -/
theorem window_of_alpha (m : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      (Nat.floor (α * (m.choose 2 : ℝ))) + 1 ≤ e ∧
        e + (Nat.floor (α * (m.choose 2 : ℝ))) + 2 ≤ m.choose 2 + 1 := by
  intro e ⟨h1, h2⟩
  have hC : (0 : ℝ) ≤ m.choose 2 := Nat.cast_nonneg _
  have hfl : (((Nat.floor (α * (m.choose 2 : ℝ))) : ℕ) : ℝ) ≤ α * (m.choose 2 : ℝ) :=
    Nat.floor_le (mul_nonneg hα hC)
  have h2' : (e : ℝ) < (m.choose 2 : ℝ) - α * (m.choose 2 : ℝ) := by
    have hr : (1 - α) * (m.choose 2 : ℝ) = m.choose 2 - α * (m.choose 2 : ℝ) := by ring
    rw [hr] at h2
    exact h2
  have hlo : ((Nat.floor (α * (m.choose 2 : ℝ))) : ℕ) < e := by
    have : ((Nat.floor (α * (m.choose 2 : ℝ))) : ℕ) < (e : ℝ) := lt_of_le_of_lt hfl h1
    exact_mod_cast this
  have hhi : (e : ℝ) + (Nat.floor (α * (m.choose 2 : ℝ))) < (m.choose 2 : ℝ) := by linarith
  constructor
  · omega
  · have h' : ((e + (Nat.floor (α * (m.choose 2 : ℝ))) : ℕ) : ℝ) < (m.choose 2 : ℝ) := by
      push_cast
      linarith
    have : e + (Nat.floor (α * (m.choose 2 : ℝ))) < m.choose 2 := by exact_mod_cast h'
    omega

variable {n : ℕ} {α : ℝ}

/-- Uniform dichotomy bound: for every `m ≥ 3` and every real `α` (there is no hypothesis `0 ≤ α`; for
`0 ≤ α` the hypothesis on the integers is `window_of_alpha`, and for `α < 0` it is false, so the theorem is
vacuous there): if every integer `e` with `α · binom m 2 < e < (1 − α) · binom m 2` lies in the symmetric
window `[f + 1, binom m 2 − f − 1]` (`f = ⌊α · binom m 2⌋`), whose width `σ = binom m 2 − 2f − 2` satisfies
`2σ < 2⌊m/2⌋`, then `m < F n α` once `n ≥ m + 2σ + 2`. -/
theorem F_gt_of_dichotomy_thm (m : ℕ) (α : ℝ) (hm : 3 ≤ m)
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      (Nat.floor (α * (m.choose 2 : ℝ))) + 1 ≤ e ∧
        e + (Nat.floor (α * (m.choose 2 : ℝ))) + 2 ≤ m.choose 2 + 1)
    (hσ : 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) < 2 * (m / 2))
    (hn : m + 2 * (m.choose 2 - 2 * (Nat.floor (α * (m.choose 2 : ℝ))) - 2) + 2 ≤ n) :
    m < F n α := by
  set f := (Nat.floor (α * (m.choose 2 : ℝ))) with hf
  set C := m.choose 2 with hC
  set σ := C - 2 * f - 2 with hσdef
  have hwin' : ∀ e : ℕ, (α * (C : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (C : ℝ)) →
      f + 1 ≤ e ∧ e + f + 2 ≤ C + 1 := hwin
  rcases Nat.lt_or_ge C (2 * f + 2) with hempty | hne
  · -- empty window: no integer lies strictly inside, so m < F n α for every n ≥ m
    have hno : ∀ e : ℕ, ¬ (α * (C : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (C : ℝ)) := by
      intro e he
      obtain ⟨h1, h2⟩ := hwin' e he
      omega
    exact F_gt_of_no_integer_thm (α := α) (m := m) (n := n) (by omega) (by omega) hno
  · -- non-empty window [f + 1, C - f - 1] of width σ
    have hσC : 2 * (f + 1) + σ = C := by dsimp [σ]; omega
    have hb : C - (f + 1) = f + 1 + σ := by dsimp [σ]; omega
    have hle2 : σ + 2 ≤ m / 2 + 2 := by omega
    have hbound : ∀ e : ℕ, (α * (C : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (C : ℝ)) →
        f + 1 ≤ e ∧ e ≤ C - (f + 1) := by
      intro e he
      obtain ⟨h1, h2⟩ := hwin' e he
      exact ⟨h1, by omega⟩
    have hmn : m + 2 * σ + 2 ≤ n := by
      have : σ ≤ C - 2 * f - 2 := by omega
      omega
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · -- even size m = 2k + 2
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 2 := ⟨m / 2 - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkσ : σ ≤ k := by omega
      have hdead : winHi m (C - (f + 1)) (2 * σ + 2) + 1 = winLo m (f + 1) (2 * σ + 2) :=
        dying_window_even_thm m (f + 1) (C - (f + 1)) hm (by omega) k σ hk1 hk hkσ hσC
      exact F_gt_of_dead_window m (f + 1) (C - (f + 1)) (m + 2 * σ + 2) hm (by omega) hmn
        (by rw [show m + 2 * σ + 2 - m = 2 * σ + 2 from by omega]; omega) hbound
    · -- odd size m = 2k + 1
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkσ : σ + 1 ≤ k := by omega
      have hdead : winHi m (C - (f + 1)) (2 * σ + 1) + 1 = winLo m (f + 1) (2 * σ + 1) :=
        dying_window_odd_thm m (f + 1) (C - (f + 1)) hm (by omega) k σ hk1 hk hkσ hσC
      have hmn' : m + 2 * σ + 1 ≤ n := by omega
      exact F_gt_of_dead_window m (f + 1) (C - (f + 1)) (m + 2 * σ + 1) hm (by omega) hmn'
        (by rw [show m + 2 * σ + 1 - m = 2 * σ + 1 from by omega]; omega) hbound

/-- The dichotomy bound in terms of `α`: for `0 ≤ α`, `m ≥ 3`, `(1 − 2α) · binom m 2 ≤ ⌊m/2⌋` and
`n ≥ m + 2⌊m/2⌋`, we have `m < F n α`. -/
theorem F_ge_of_dichotomy_thm (m : ℕ) (α : ℝ) (hα : 0 ≤ α) (hm : 3 ≤ m)
    (hαC : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ))
    (hn : m + 2 * (m / 2) ≤ n) : m < F n α := by
  have hC : (0 : ℝ) ≤ m.choose 2 := Nat.cast_nonneg _
  have hfl : α * (m.choose 2 : ℝ) < (Nat.floor (α * (m.choose 2 : ℝ))) + 1 := by
    have := Nat.lt_floor_add_one (α * (m.choose 2 : ℝ))
    exact_mod_cast this
  have hwin := window_of_alpha m α hα
  set f := (Nat.floor (α * (m.choose 2 : ℝ))) with hf
  have hreal : ((m.choose 2 - m / 2 : ℕ) : ℝ) < (2 * f + 2 : ℕ) := by
    have h1 : α * (m.choose 2 : ℝ) < (f : ℝ) + 1 := by exact_mod_cast hfl
    have h2 : (1 - 2 * α) * (m.choose 2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := hαC
    have h3 : (m.choose 2 : ℝ) - ((m / 2 : ℕ) : ℝ) < 2 * (f : ℝ) + 2 := by
      have h4 : (1 - 2 * α) * (m.choose 2 : ℝ)
          = (m.choose 2 : ℝ) - 2 * (α * (m.choose 2 : ℝ)) := by ring
      linarith
    have h5 : ((m.choose 2 - m / 2 : ℕ) : ℝ) = (m.choose 2 : ℝ) - ((m / 2 : ℕ) : ℝ) := by
      have hCle : m / 2 ≤ m.choose 2 := by
        rw [Nat.choose_two_right]
        have h2 : 2 ≤ m - 1 := by omega
        have h3 : m * 2 ≤ m * (m - 1) := Nat.mul_le_mul_left m h2
        have h4 : m ≤ m * 2 := by nlinarith
        exact Nat.div_le_div_right (by omega)
      rw [Nat.cast_sub hCle]
    rw [h5]
    push_cast
    linarith
  have hnat : m.choose 2 - m / 2 < 2 * f + 2 := by exact_mod_cast hreal
  have hσ : 2 * (m.choose 2 - 2 * f - 2) < 2 * (m / 2) := by omega
  have hn' : m + 2 * (m.choose 2 - 2 * f - 2) + 2 ≤ n := by omega
  exact F_gt_of_dichotomy_thm m α hm hwin hσ hn'

end Erdos563Struct

end
