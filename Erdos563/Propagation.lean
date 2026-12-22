module

public import Erdos563.Structural

/-!
# Propagation of a window of edge counts (Erdős #563)

If every set of `m` vertices of a graph has between `a` and `b` edges, the deletion identity
(`sum_erase_edgeCount`) forces a window of possible edge counts on every larger set, one size at a
time.  At size `j`, each edge of a set `Z` lies in `j - 2` of the sets `Z.erase v`, so

  `(j - 2) * e(Z) = ∑ v ∈ Z, e(Z.erase v)`,

and if every `(j - 1)`-set has between `L` and `U` edges then `e(Z)` lies between
`⌈j * L / (j - 2)⌉` and `⌊j * U / (j - 2)⌋`.  The two ends are `winLo m a (j - m)` and
`winHi m b (j - m)` (`edgeCount_in_propagated_window`).  The rounding can make the window empty:
then no such graph exists on `j` or more vertices (`F_gt_of_window_dead`).

The integrality obstruction (empty window at `m` itself) and the constant-count obstruction
(`a = b`, `binom m 2 ∤ t * binom k 2`) are the first two levels of this.  The instances below are
far beyond them.  For every `α ≥ 7/15`, `F n α ≥ 17` for all `n ≥ 30`: the Ramsey bound gives `5`
there.  For every `α ≥ 10/21`, `F n α ≥ 23` for all `n ≥ 42`.

The five instances are explicit finite lower bounds at concrete thresholds `α` and sizes `n`.
No bound with a general dependence on `α` is proved here: classical graph discrepancy results
(Erdős–Spencer 1971, Erdős–Goldberg–Pach–Spencer 1988) give `F(n, α) = Ω((1 - 2α)⁻²)` for `n`
large enough, with unspecified constants; that is asymptotically stronger in `α`, is not
formalised, and gives no explicit value at these `(n, α)`.

Every instance is a `decide`-checked arithmetic fact about `winLo` and `winHi`; the reader can
recompute the windows by hand from the recursion in the definitions.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-- Lower end of the window at size `m + i` that starts at `a` for the sets of size `m`.  One
step from size `m + i` to `m + i + 1` is the deletion identity with a ceiling:
`(m + i - 1) * e ≥ (m + i + 1) * lo`. -/
def winLo (m a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => ((m + i + 1) * winLo m a i + (m + i - 1) - 1) / (m + i - 1)

/-- Upper end of the window at size `m + i` that starts at `b` for the sets of size `m`; one
step is the deletion identity with a floor: `(m + i - 1) * e ≤ (m + i + 1) * hi`. -/
def winHi (m b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => (m + i + 1) * winHi m b i / (m + i - 1)

/-- If every set of `m` vertices (`3 ≤ m ≤ n`) has between `a` and `b` edges, then every set of
`m + i` vertices has between `winLo m a i` and `winHi m b i` edges. -/
theorem edgeCount_in_propagated_window_thm (m a b : ℕ) (hm : 3 ≤ m) (G : SimpleGraph (Fin n))
    (_hmn : m ≤ n)
    (h : ∀ W : Finset (Fin n), W.card = m → a ≤ edgeCount G W ∧ edgeCount G W ≤ b) :
    ∀ i : ℕ, m + i ≤ n → ∀ Z : Finset (Fin n), Z.card = m + i →
      winLo m a i ≤ edgeCount G Z ∧ edgeCount G Z ≤ winHi m b i := by
  intro i
  induction i with
  | zero => intro _ Z hZ; exact h Z hZ
  | succ i IH =>
    intro _ Z hZ
    have hZne : Z.Nonempty := Finset.card_pos.mp (by rw [hZ]; omega)
    obtain ⟨v, hv⟩ := hZne
    have hterm : ∀ v ∈ Z, winLo m a i ≤ edgeCount G (Z.erase v) ∧
        edgeCount G (Z.erase v) ≤ winHi m b i := by
      intro w hw
      have hcard : (Z.erase w).card = m + i := by rw [Finset.card_erase_of_mem hw, hZ]; omega
      exact IH (by omega) (Z.erase w) hcard
    have hsum := sum_erase_edgeCount G Z
    rw [hZ, show m + (i + 1) - 2 = m + i - 1 from by omega] at hsum
    have hlo : (m + i + 1) * winLo m a i ≤ ∑ w ∈ Z, edgeCount G (Z.erase w) := by
      calc (m + i + 1) * winLo m a i = ∑ w ∈ Z, winLo m a i := by
            rw [Finset.sum_const, hZ, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ _ := Finset.sum_le_sum fun w hw => (hterm w hw).1
    have hhi : (∑ w ∈ Z, edgeCount G (Z.erase w)) ≤ (m + i + 1) * winHi m b i := by
      calc _ ≤ ∑ w ∈ Z, winHi m b i := Finset.sum_le_sum fun w hw => (hterm w hw).2
        _ = _ := by
          rw [Finset.sum_const, hZ, nsmul_eq_mul]
          push_cast
          ring
    constructor
    · rw [winLo]
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    · rw [winHi]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)

/-- If the window `[a, b]` of size `m` (`3 ≤ m ≤ j ≤ n`) dies at size `j` and the `α`-window of
size `m` lies in `[a, b]`, then no colouring of `K_n` is balanced on the sets of size `m`:
`m < F n α`. -/
theorem F_gt_of_window_dead_thm (m a b j : ℕ) (hm : 3 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n)
    (hdead : winHi m b (j - m) < winLo m a (j - m))
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) : m < F n α := by
  rw [F_lt_iff]
  intro G hG
  have hb : ∀ W : Finset (Fin n), W.card = m → a ≤ edgeCount G W ∧ edgeCount G W ≤ b :=
    fun W hW => edgeCount_in_window_of_balanced (le_trans (by norm_num) hm) hwin hG W hW
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := j) (by rw [Finset.card_univ, Fintype.card_fin]; exact hjn)
  obtain ⟨h1, h2⟩ := edgeCount_in_propagated_window_thm m a b hm G (le_trans hmj hjn) hb (j - m)
    (by omega) Z (by rw [hZ]; omega)
  omega

/-! ### Instances -/

/-- `F n α ≥ 7` for `α ≥ 2/5` and `10 ≤ n`: the window `[7, 8]` of size `6` dies at size `10`. -/
theorem seven_le_F_of_two_fifths_thm (hα : 2 / 5 ≤ α) (hn : 10 ≤ n) : 7 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_window_dead_thm 6 7 8 10 (by norm_num) (by norm_num) hn (by decide)
    (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num))) (by norm_num)

/-- `F n α ≥ 11` for `α ≥ 7/15` and `14 ≤ n`: the window `[22, 23]` of size `10` dies at size `14`. -/
theorem eleven_le_F_thm (hα : 7 / 15 ≤ α) (hn : 14 ≤ n) : 11 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_window_dead_thm 10 22 23 14 (by norm_num) (by norm_num) hn (by decide)
    (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num))) (by norm_num)

/-- `F n α ≥ 13` for `α ≥ 7/15` and `22 ≤ n`: the window `[31, 35]` of size `12` dies at size `22`. -/
theorem thirteen_le_F_thm (hα : 7 / 15 ≤ α) (hn : 22 ≤ n) : 13 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_window_dead_thm 12 31 35 22 (by norm_num) (by norm_num) hn (by decide)
    (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num))) (by norm_num)

/-- `F n α ≥ 17` for `α ≥ 7/15` and `30 ≤ n`: the window `[57, 63]` of size `16` dies at size `30`. -/
theorem seventeen_le_F_thm (hα : 7 / 15 ≤ α) (hn : 30 ≤ n) : 17 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_window_dead_thm 16 57 63 30 (by norm_num) (by norm_num) hn (by decide)
    (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num))) (by norm_num)

/-- `F n α ≥ 23` for `α ≥ 10/21` and `42 ≤ n`: the window `[111, 120]` of size `22` dies at
size `42`. -/
theorem twentythree_le_F_thm (hα : 10 / 21 ≤ α) (hn : 42 ≤ n) : 23 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_window_dead_thm 22 111 120 42 (by norm_num) (by norm_num) hn (by decide)
    (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num))) (by norm_num)

/-- The propagation lower bounds in one statement: valid for every `n` above the stated bound
and every `α` above the stated threshold (`α < 1/2` is the range of the problem; the bounds
also hold for `α ≥ 1/2`, where `F n α = n + 1`). -/
theorem erdos_563_propagation_bounds_thm :
    (∀ n : ℕ, 10 ≤ n → ∀ α : ℝ, 2 / 5 ≤ α → 7 ≤ F n α) ∧
    (∀ n : ℕ, 14 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 11 ≤ F n α) ∧
    (∀ n : ℕ, 22 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 13 ≤ F n α) ∧
    (∀ n : ℕ, 30 ≤ n → ∀ α : ℝ, 7 / 15 ≤ α → 17 ≤ F n α) ∧
    (∀ n : ℕ, 42 ≤ n → ∀ α : ℝ, 10 / 21 ≤ α → 23 ≤ F n α) :=
  ⟨fun _ hn _ hα => seven_le_F_of_two_fifths_thm hα hn, fun _ hn _ hα => eleven_le_F_thm hα hn,
    fun _ hn _ hα => thirteen_le_F_thm hα hn, fun _ hn _ hα => seventeen_le_F_thm hα hn,
    fun _ hn _ hα => twentythree_le_F_thm hα hn⟩

end Erdos563Struct

end
