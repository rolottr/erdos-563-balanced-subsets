module

public import Erdos563.DoubleCount

/-!
# Structural bounds for `F(n, α)` (Erdős #563)

This file proves general facts about the upstream function `F n α` that need no computation.

* Basic structure: `F n α ≤ n + 1`, `2 ≤ F n α` for `1 ≤ n`, `3 ≤ F n α` for `2 ≤ n` and `0 ≤ α`,
  `F n α ≤ m ↔ ∃ G, HasBalancedSubsets n m α G`.
* Integrality obstruction (`F_gt_of_no_integer`, `2 ≤ m ≤ n`): if no integer lies strictly between
  `α * binom m 2` and `(1 - α) * binom m 2`, then `m < F n α`.
* Constant-count obstruction (`F_gt_of_constant_of_not_dvd`, `3 ≤ m ≤ k ≤ n`): if every integer of
  the window of size `m` is `t` and `binom m 2` does not divide `t * binom k 2`, then `m < F n α`.
* Instances: `F n α ≥ 5` for `α ≥ 1/3` and `6 ≤ n`; `F n α ≥ 6` for `α ≥ 2/5` and `6 ≤ n`;
  `F n α ≥ 7` for `α ≥ 7/15` and `6 ≤ n`; `F n α ≥ 8` for `α ≥ 10/21` and `7 ≤ n`.
* The exact jump at the top (`F_eq_succ_iff`): `F n α = n + 1` (the vacuous value) exactly when no
  integer `e ≤ binom n 2` satisfies `α * binom n 2 < e < (1 - α) * binom n 2`; the explicit
  corollaries for even and odd `binom n 2`, both for `n ≥ 2` (`F_eq_succ_iff_odd`, `F_eq_succ_iff_even`).
* The plateau at zero (`F_eq_zero_of_lt`): `F n α = F n 0` for `0 ≤ α < 1 / binom n 2` (`3 ≤ n`).
* `F` is not decreasing in `α` on `[0, 1/2]`.
* A monochromatic clique is not balanced for `α ≥ 0`.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-! ### Basic structure of `F` -/

/-- No set has more than `n` vertices: the threshold `n + 1` is vacuous. -/
theorem hasBalancedSubsets_succ (G : SimpleGraph (Fin n)) : HasBalancedSubsets n (n + 1) α G := by
  intro X hX
  have h1 : X.card ≤ n := by simpa using Finset.card_le_univ X
  omega

/-- A larger threshold is a weaker condition. -/
theorem hasBalancedSubsets_mono {G : SimpleGraph (Fin n)} {m m' : ℕ} (h : m ≤ m')
    (hm : HasBalancedSubsets n m α G) : HasBalancedSubsets n m' α G :=
  fun X hX => hm X (le_trans h hX)

theorem F_spec : ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n (F n α) α G :=
  (Nat.sInf_mem (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G})
    ⟨n + 1, ⟨Classical.arbitrary _, hasBalancedSubsets_succ _⟩⟩ :
    sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G}
      ∈ {m : ℕ | ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G})

theorem F_le_succ_thm : F n α ≤ n + 1 := by
  unfold F
  apply Nat.sInf_le
  show n + 1 ∈ {m : ℕ | ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G}
  exact ⟨Classical.arbitrary _, hasBalancedSubsets_succ _⟩

theorem F_le_iff {m : ℕ} :
    F n α ≤ m ↔ ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := F_spec (n := n) (α := α)
    exact ⟨G, hasBalancedSubsets_mono h hG⟩
  · intro h
    exact Nat.sInf_le h

theorem F_lt_iff {m : ℕ} :
    m < F n α ↔ ∀ G : SimpleGraph (Fin n), ¬ HasBalancedSubsets n m α G := by
  rw [← not_le, F_le_iff]
  simp only [not_exists]

theorem not_hasBalancedSubsets_zero (G : SimpleGraph (Fin n)) : ¬ HasBalancedSubsets n 0 α G := by
  intro h
  rw [hasBalancedSubsets_iff] at h
  obtain ⟨h1, h2⟩ := h ∅ (Nat.zero_le 0)
  rw [edgeCount_eq_zero (by simp)] at h1
  simp at h1

theorem not_hasBalancedSubsets_one (G : SimpleGraph (Fin n)) (a : Fin n) :
    ¬ HasBalancedSubsets n 1 α G := by
  intro h
  rw [hasBalancedSubsets_iff] at h
  obtain ⟨h1, h2⟩ := h {a} (Nat.le_refl 1)
  rw [edgeCount_eq_zero (by simp)] at h1
  simp at h1

theorem edgeCount_le_choose_two (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    edgeCount G X ≤ X.card.choose 2 := by
  classical
  rw [edgeCount_eq]
  exact le_trans (SimpleGraph.card_edgeFinset_le_card_choose_two) (by simp)

/-- A set of two vertices is never balanced for `0 ≤ α`: its one edge count is `0` or `1`. -/
theorem not_hasBalancedSubsets_two (hα : 0 ≤ α) (G : SimpleGraph (Fin n)) (a b : Fin n)
    (hab : a ≠ b) : ¬ HasBalancedSubsets n 2 α G := by
  intro h
  rw [hasBalancedSubsets_iff] at h
  have hc : ({a, b} : Finset (Fin n)).card = 2 := by simp [hab]
  obtain ⟨h1, h2⟩ := h {a, b} (by rw [hc])
  rw [hc, Nat.choose_two_right] at h1 h2
  norm_num at h1 h2
  have hle := edgeCount_le_choose_two G ({a, b} : Finset (Fin n))
  rw [hc] at hle
  norm_num at hle
  rcases Nat.lt_or_ge (edgeCount G {a, b}) 1 with hlt | hge
  · have hz : (edgeCount G {a, b} : ℝ) = 0 := by
      exact_mod_cast (show edgeCount G {a, b} = 0 by omega)
    rw [hz] at h1 h2
    linarith
  · have ho : (edgeCount G {a, b} : ℝ) = 1 := by
      exact_mod_cast (show edgeCount G {a, b} = 1 by omega)
    rw [ho] at h1 h2
    linarith

theorem F_zero : F 0 α = 1 := by
  apply le_antisymm (le_trans (F_le_succ_thm (n := 0)) (by norm_num))
  by_contra h
  obtain ⟨G, hG⟩ := F_le_iff.mp (show F 0 α ≤ 0 by omega)
  exact not_hasBalancedSubsets_zero G hG

theorem F_one : F 1 α = 2 := by
  apply le_antisymm (le_trans (F_le_succ_thm (n := 1)) (by norm_num))
  have h1 : 1 < F 1 α := by
    rw [F_lt_iff]
    intro G hG
    exact not_hasBalancedSubsets_one G ⟨0, Nat.zero_lt_one⟩ hG
  omega

theorem F_two (hα : 0 ≤ α) : F 2 α = 3 := by
  apply le_antisymm (le_trans (F_le_succ_thm (n := 2)) (by norm_num))
  have h1 : 2 < F 2 α := by
    rw [F_lt_iff]
    intro G hG
    have hab : (⟨0, by norm_num⟩ : Fin 2) ≠ ⟨1, by norm_num⟩ := by
      intro h
      have := congrArg Fin.val h
      norm_num at this
    exact not_hasBalancedSubsets_two hα G ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ hab hG
  omega

/-- For `1 ≤ n` the two smallest thresholds never work: `2 ≤ F n α`. -/
theorem two_le_F_thm (hn : 1 ≤ n) : 2 ≤ F n α := by
  by_contra h
  obtain ⟨G, hG⟩ := F_le_iff.mp (show F n α ≤ 1 by omega)
  exact not_hasBalancedSubsets_one G ⟨0, hn⟩ hG

/-- For `2 ≤ n` and `0 ≤ α` the three smallest thresholds never work: `3 ≤ F n α`. -/
theorem three_le_F_thm (hn : 2 ≤ n) (hα : 0 ≤ α) : 3 ≤ F n α := by
  by_contra h
  obtain ⟨G, hG⟩ := F_le_iff.mp (show F n α ≤ 2 by omega)
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  exact not_hasBalancedSubsets_two hα G ⟨0, by omega⟩ ⟨1, by omega⟩ hab hG

/-! ### The integrality obstruction -/

/-- If no integer lies strictly between `α * binom m 2` and `(1 - α) * binom m 2` (`2 ≤ m ≤ n`),
then no colouring is balanced on the sets of size at least `m`, so `m < F n α`. -/
theorem F_gt_of_no_integer_thm {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h : ∀ e : ℕ, ¬ (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ))) :
    m < F n α := by
  rw [F_lt_iff]
  intro G hG
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := m) (by rw [Finset.card_univ, Fintype.card_fin]; exact hmn)
  obtain ⟨h1, h2⟩ := (hasBalancedSubsets_iff_card_eq_thm hm G).mp hG X hX
  rw [hX] at h1 h2
  exact h (edgeCount G X) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- If the integers in the window of size `m` all lie in `[a, b]`, so does the edge count of
every set of `m` vertices of a balanced colouring. -/
theorem edgeCount_in_window_of_balanced {m a b : ℕ} (hm : 2 ≤ m)
    (hwin : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b) {G : SimpleGraph (Fin n)} (hG : HasBalancedSubsets n m α G)
    (W : Finset (Fin n)) (hW : W.card = m) : a ≤ edgeCount G W ∧ edgeCount G W ≤ b := by
  obtain ⟨h1, h2⟩ := (hasBalancedSubsets_iff_card_eq_thm hm G).mp hG W hW
  rw [hW] at h1 h2
  exact hwin (edgeCount G W) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A colouring whose sets of `m ≥ 2` vertices all have between `a` and `b` red edges, with
`[a, b]` inside the `α`-window of size `m`, is balanced on the sets of size at least `m`. -/
theorem hasBalancedSubsets_of_window {m a b : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n))
    (h : ∀ X : Finset (Fin n), X.card = m → a ≤ edgeCount G X ∧ edgeCount G X ≤ b)
    (hα : α * (m.choose 2 : ℝ) < (a : ℝ)) (hβ : (b : ℝ) < (1 - α) * (m.choose 2 : ℝ)) :
    HasBalancedSubsets n m α G := by
  rw [hasBalancedSubsets_iff_card_eq_thm hm G]
  intro X hX
  obtain ⟨h1, h2⟩ := h X hX
  unfold BalancedCard
  rw [hX]
  exact ⟨lt_of_lt_of_le hα (by exact_mod_cast h1), lt_of_le_of_lt (by exact_mod_cast h2) hβ⟩

/-! ### Windows of integers -/

/-- If `c ≤ α` and `(a - 1, b + 1)` bracket the two ends `(c * binom m 2, (1 - c) * binom m 2)`,
the `α`-window of size `m` lies in `[a, b]`. -/
theorem window_subset_of_le {c : ℝ} {m a b : ℕ} (hα : c ≤ α)
    (halo : ((a - 1 : ℕ) : ℝ) ≤ c * (m.choose 2 : ℝ))
    (hbhi : (1 - c) * (m.choose 2 : ℝ) ≤ ((b + 1 : ℕ) : ℝ)) :
    ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      a ≤ e ∧ e ≤ b := by
  intro e ⟨h1, h2⟩
  have hC : (0 : ℝ) ≤ (m.choose 2 : ℝ) := Nat.cast_nonneg _
  have hαc : c * (m.choose 2 : ℝ) ≤ α * (m.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hα hC
  have hsub : (1 - α) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - α * (m.choose 2 : ℝ) := by ring
  have hsubc : (1 - c) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - c * (m.choose 2 : ℝ) := by ring
  rw [hsub] at h2
  rw [hsubc] at hbhi
  have hlo : ((a - 1 : ℕ) : ℝ) < (e : ℝ) := lt_of_le_of_lt (le_trans halo hαc) h1
  have hhi : (e : ℝ) < ((b + 1 : ℕ) : ℝ) := by linarith
  have ea : (a - 1 : ℕ) < e := by exact_mod_cast hlo
  have eb : e < b + 1 := by exact_mod_cast hhi
  constructor <;> omega

/-- Empty window: if `c ≤ α`, `a - 1 ≤ c * binom m 2` and `(1 - c) * binom m 2 ≤ a`, then no
integer lies strictly inside the window of size `m`. -/
theorem no_integer_of_le {c : ℝ} {m a : ℕ} (hα : c ≤ α) (hC : (0 : ℝ) < (m.choose 2 : ℝ))
    (hlo : ((a - 1 : ℕ) : ℝ) ≤ c * (m.choose 2 : ℝ))
    (hhi : (1 - c) * (m.choose 2 : ℝ) ≤ (a : ℝ)) :
    ∀ e : ℕ, ¬ (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) := by
  intro e ⟨h1, h2⟩
  have hαc : c * (m.choose 2 : ℝ) ≤ α * (m.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hα (le_of_lt hC)
  have hsub : (1 - α) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - α * (m.choose 2 : ℝ) := by ring
  have hsubc : (1 - c) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - c * (m.choose 2 : ℝ) := by ring
  rw [hsub] at h2
  rw [hsubc] at hhi
  have e1 : (a - 1 : ℕ) < e := by exact_mod_cast (lt_of_le_of_lt (le_trans hlo hαc) h1)
  have hle : (e : ℝ) < (a : ℝ) := by linarith
  have e2 : e < a := by exact_mod_cast hle
  omega

theorem cast_choose_six : (((6 : ℕ).choose 2 : ℕ) : ℝ) = 15 := by
  rw [Nat.choose_two_right]
  norm_num

theorem cast_choose_seven : (((7 : ℕ).choose 2 : ℕ) : ℝ) = 21 := by
  rw [Nat.choose_two_right]
  norm_num

/-! ### The constant-count obstruction -/

/-- If every integer of the window of size `m` is `t` (`3 ≤ m ≤ k ≤ n`), and `binom m 2` does not
divide `t * binom k 2`, then `m < F n α`. -/
theorem F_gt_of_constant_of_not_dvd_thm (m k t : ℕ) (hm : 3 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n)
    (h : ∀ e : ℕ, (α * (m.choose 2 : ℝ) < (e : ℝ) ∧ (e : ℝ) < (1 - α) * (m.choose 2 : ℝ)) →
      e = t)
    (hd : ¬ m.choose 2 ∣ t * k.choose 2) : m < F n α := by
  rw [F_lt_iff]
  intro G hG
  have hconst : ∀ W : Finset (Fin n), W.card = m → edgeCount G W = t := by
    intro W hW
    obtain ⟨h1, h2⟩ := (hasBalancedSubsets_iff_card_eq_thm (by omega) G).mp hG W hW
    rw [hW] at h1 h2
    exact h (edgeCount G W) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; exact hkn)
  have heq := edgeCount_eq_of_constant m k t hm hmk G hconst Z hZ
  exact hd ⟨edgeCount G Z, by linarith [heq]⟩

/-- Every integer of the window of size `m` is `t` when `c ≤ α` and `(t - 1, t + 1)` bracket
`(c * binom m 2, (1 - c) * binom m 2)`.  So `m < F n α` whenever `binom m 2 ∤ t * binom k 2`
for some `m ≤ k ≤ n`. -/
theorem F_gt_of_singleton_window {c : ℝ} {m t k : ℕ} (hα : c ≤ α) (hm : 3 ≤ m) (hmk : m ≤ k)
    (hkn : k ≤ n)
    (halo : ((t - 1 : ℕ) : ℝ) ≤ c * (m.choose 2 : ℝ))
    (hbhi : (1 - c) * (m.choose 2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ))
    (hd : ¬ m.choose 2 ∣ t * k.choose 2) : m < F n α :=
  F_gt_of_constant_of_not_dvd_thm m k t hm hmk hkn
    (fun e he => by
      have hwin := window_subset_of_le hα halo hbhi e he
      omega)
    hd

/-- `F n α ≥ 5` for `α ≥ 1/3` and `6 ≤ n`: every `4`-set would have exactly `3` red edges. -/
theorem five_le_F_thm (hα : 1 / 3 ≤ α) (hn : 6 ≤ n) : 5 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_singleton_window (c := 1 / 3) (m := 4) (t := 3) (k := 6) hα
    (by norm_num) (by norm_num) hn (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by decide)) (by norm_num)

/-- `F n α ≥ 6` for `α ≥ 2/5` and `6 ≤ n`: every `5`-set would have exactly `5` red edges. -/
theorem six_le_F_thm (hα : 2 / 5 ≤ α) (hn : 6 ≤ n) : 6 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_singleton_window (c := 2 / 5) (m := 5) (t := 5) (k := 6) hα
    (by norm_num) (by norm_num) hn (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by decide)) (by norm_num)

/-- `F n α ≥ 7` for `α ≥ 7/15` and `6 ≤ n`: the window of size `6` is empty. -/
theorem seven_le_F_thm (hα : 7 / 15 ≤ α) (hn : 6 ≤ n) : 7 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_no_integer_thm (m := 6) (by norm_num) hn
    (no_integer_of_le (c := 7 / 15) (a := 8) hα (by rw [cast_choose_six]; norm_num)
      (by rw [cast_choose_six]; norm_num) (by rw [cast_choose_six]; norm_num))) (by norm_num)

/-- `F n α ≥ 8` for `α ≥ 10/21` and `7 ≤ n`: the window of size `7` is empty. -/
theorem eight_le_F_thm (hα : 10 / 21 ≤ α) (hn : 7 ≤ n) : 8 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_no_integer_thm (m := 7) (by norm_num) hn
    (no_integer_of_le (c := 10 / 21) (a := 11) hα (by rw [cast_choose_seven]; norm_num)
      (by rw [cast_choose_seven]; norm_num) (by rw [cast_choose_seven]; norm_num))) (by norm_num)

/-! ### Edge counts of the whole vertex set -/

theorem card_univ_fin (n : ℕ) : (Finset.univ : Finset (Fin n)).card = n := by simp

theorem edgeCount_univ_eq_card (G : SimpleGraph (Fin n)) :
    edgeCount G (Finset.univ : Finset (Fin n)) = G.edgeFinset.card := by
  classical
  rw [edgeCount_eq_card, Finset.filter_eq_self.mpr fun e _ => Finset.subset_univ e.toFinset]

/-- Every number of edges from `0` to `binom n 2` occurs on `Fin n`. -/
theorem exists_edgeCount_univ (n e : ℕ) (he : e ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), edgeCount G (Finset.univ : Finset (Fin n)) = e := by
  classical
  set D := (Finset.univ.image Sym2.diag : Finset (Sym2 (Fin n))) with hD
  have hDsub : D ⊆ Finset.univ.sym2 := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.diag_mem_sym2_iff.mpr (Finset.mem_univ a)
  have hcardD : D.card = n := by
    rw [hD, Finset.card_image_of_injective _ Sym2.diag_injective, Finset.card_univ, Fintype.card_fin]
  have hcardP : (Finset.univ.sym2 \ D).card = n.choose 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDsub, hcardD, Finset.card_sym2,
      Finset.card_univ, Fintype.card_fin]
    have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
    rw [h2, Nat.choose_one_right]
    omega
  obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.sym2 \ D) (show e ≤ (Finset.univ.sym2 \ D).card by rw [hcardP]; exact he)
  have hSdiag : ∀ z ∈ S, ¬ z.IsDiag := by
    intro z hz hdiag
    exact (Finset.mem_sdiff.mp (hSP hz)).2
      (Finset.mem_image.mpr ⟨z.diagElem hdiag, Finset.mem_univ _, Sym2.diag_diagElem hdiag⟩)
  refine ⟨SimpleGraph.fromEdgeSet (↑S), ?_⟩
  rw [edgeCount]
  have hset : {p : Sym2 (Fin n) | p ∈ (SimpleGraph.fromEdgeSet (↑S)).edgeSet ∧
      p.toFinset ⊆ (Finset.univ : Finset (Fin n))} = (↑S : Set (Sym2 (Fin n))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Sym2.mem_diagSet, Finset.subset_univ, and_true]
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hSdiag p h⟩
  rw [hset, Set.ncard_coe_finset]
  exact hSc

theorem hasBalancedSubsets_top_iff (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n n α G ↔ BalancedCard α G (Finset.univ : Finset (Fin n)) := by
  rw [hasBalancedSubsets_iff]
  constructor
  · intro h; exact h Finset.univ (by rw [card_univ_fin])
  · intro h X hX
    have hcard : X.card = (Finset.univ : Finset (Fin n)).card :=
      le_antisymm (Finset.card_le_univ X) (by rw [card_univ_fin]; exact hX)
    rw [Finset.eq_of_subset_of_card_le (Finset.subset_univ X) (by rw [hcard])]
    exact h

/-- `F n α ≤ n` exactly when some attainable edge count of the whole vertex set is balanced. -/
theorem F_le_top_iff :
    F n α ≤ n ↔ ∃ e : ℕ, e ≤ n.choose 2 ∧ α * (n.choose 2 : ℝ) < (e : ℝ) ∧
      (e : ℝ) < (1 - α) * (n.choose 2 : ℝ) := by
  rw [F_le_iff]
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨h1, h2⟩ := (hasBalancedSubsets_top_iff G).mp hG
    rw [card_univ_fin] at h1 h2
    exact ⟨edgeCount G Finset.univ,
      le_trans (edgeCount_le_choose_two G Finset.univ) (by rw [card_univ_fin]), h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨G, hG⟩ := exists_edgeCount_univ n e he
    refine ⟨G, (hasBalancedSubsets_top_iff G).mpr ⟨?_, ?_⟩⟩
    · rw [card_univ_fin, hG]; exact h1
    · rw [card_univ_fin, hG]; exact h2

/-! ### The jump at the top -/

theorem choose_two_pos (hn : 2 ≤ n) : 1 ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  simpa [mul_comm] using Nat.mul_le_mul (show 1 ≤ n - 1 by omega) (show 2 ≤ n by omega)

theorem cast_choose_two_pos (hn : 2 ≤ n) : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by
  exact_mod_cast choose_two_pos hn

theorem log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1 ; norm_num
  have := Real.log_two_gt_d9
  linarith

/-- The vacuous value `n + 1` occurs exactly when no integer edge count of `Fin n` is balanced. -/
theorem F_eq_succ_iff_thm :
    F n α = n + 1 ↔ ∀ e : ℕ, e ≤ n.choose 2 →
      (e : ℝ) ≤ α * (n.choose 2 : ℝ) ∨ (1 - α) * (n.choose 2 : ℝ) ≤ (e : ℝ) := by
  constructor
  · intro h e he
    by_cases h1 : (e : ℝ) ≤ α * (n.choose 2 : ℝ)
    · exact Or.inl h1
    · right
      by_contra hcon
      have h2 : (e : ℝ) < (1 - α) * (n.choose 2 : ℝ) := not_le.mp hcon
      have : F n α ≤ n := F_le_top_iff.mpr ⟨e, he, not_le.mp h1, h2⟩
      rw [h] at this
      exact Nat.not_succ_le_self n this
  · intro h
    by_contra hcon
    have hle : F n α ≤ n := by
      have h1 := F_le_succ_thm (n := n) (α := α)
      rw [eq_comm] at hcon
      omega
    obtain ⟨e, he, h1, h2⟩ := F_le_top_iff.mp hle
    rcases h e he with h3 | h3
    · exact absurd h3 (by linarith)
    · exact absurd h3 (by linarith)

/-- The edge case of the problem page: at `α = 1/2` the condition is contradictory, so `F n α`
is the vacuous value `n + 1`. -/
theorem F_half_thm : F n (1 / 2) = n + 1 := by
  rw [F_eq_succ_iff_thm]
  intro e he
  by_contra hcon
  have h1 : (e : ℝ) ≤ (1 / 2 : ℝ) * (n.choose 2 : ℝ) := by
    by_contra h
    have hpos : (e : ℝ) > (1 / 2 : ℝ) * (n.choose 2 : ℝ) := not_le.mp h
    exact hcon (Or.inr (by linarith))
  exact hcon (Or.inl h1)

theorem cast_div_two_of_even {C : ℕ} (hC : C % 2 = 0) :
    (((C / 2 : ℕ) : ℕ) : ℝ) = (1 / 2 : ℝ) * (C : ℝ) := by
  have h' : (((2 * (C / 2) + C % 2 : ℕ) : ℕ) : ℝ) = ((C : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_add_mod C 2
  rw [hC] at h'
  push_cast at h'
  linarith

theorem cast_div_two_of_odd {C : ℕ} (hC : C % 2 = 1) :
    (((C / 2 : ℕ) : ℕ) : ℝ) = (C : ℝ) / 2 - 1 / 2 := by
  have h' : (((2 * (C / 2) + C % 2 : ℕ) : ℕ) : ℝ) = ((C : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_add_mod C 2
  rw [hC] at h'
  push_cast at h'
  linarith

/-- For even `binom n 2` (`n ≥ 2`) the whole vertex set is balanced with `binom n 2 / 2` edges:
`F n α ≤ n` for every `α < 1/2`. -/
theorem F_le_of_even (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 0) (hα : α < 1 / 2) : F n α ≤ n := by
  rw [F_le_top_iff]
  have hc0 : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have := cast_choose_two_pos hn
    linarith
  have hq : (((n.choose 2 : ℕ) / 2 : ℕ) : ℝ) = (1 / 2 : ℝ) * (n.choose 2 : ℝ) :=
    cast_div_two_of_even hC
  have hsub : (1 - α) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - α * (n.choose 2 : ℝ) := by ring
  have h1 : α * (n.choose 2 : ℝ) < (1 / 2 : ℝ) * (n.choose 2 : ℝ) :=
    mul_lt_mul_of_pos_right hα hc0
  refine ⟨n.choose 2 / 2, Nat.div_le_self _ _, ?_, ?_⟩
  · rw [hq]; exact h1
  · rw [hsub, hq]
    linarith

/-- Below the jump the whole vertex set is balanced with `binom n 2 / 2` edges. -/
theorem F_le_of_lt (hn : 2 ≤ n) (hα : α < 1 / 2 - 1 / (2 * (n.choose 2 : ℝ))) : F n α ≤ n := by
  have hc := cast_choose_two_pos hn
  have hc0 : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith
  have hpos : (0 : ℝ) < 1 / (2 * (n.choose 2 : ℝ)) := by positivity
  have hhalf : α < 1 / 2 := by linarith
  by_cases hC : n.choose 2 % 2 = 0
  · exact F_le_of_even hn hC hhalf
  · have hC' : n.choose 2 % 2 = 1 := by omega
    have hq : (((n.choose 2 : ℕ) / 2 : ℕ) : ℝ) = (n.choose 2 : ℝ) / 2 - 1 / 2 :=
      cast_div_two_of_odd hC'
    rw [F_le_top_iff]
    refine ⟨n.choose 2 / 2, Nat.div_le_self _ _, ?_, ?_⟩
    · have h1 : α * (n.choose 2 : ℝ) < (1 / 2 - 1 / (2 * (n.choose 2 : ℝ))) * (n.choose 2 : ℝ) :=
        mul_lt_mul_of_pos_right hα hc0
      have h2 : (1 / 2 - 1 / (2 * (n.choose 2 : ℝ))) * (n.choose 2 : ℝ)
          = (n.choose 2 : ℝ) / 2 - 1 / 2 := by
        field_simp
      linarith
    · have hsub : (1 - α) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - α * (n.choose 2 : ℝ) := by ring
      have h1 : α * (n.choose 2 : ℝ) < (1 / 2 : ℝ) * (n.choose 2 : ℝ) :=
        mul_lt_mul_of_pos_right hhalf hc0
      have hid : (1 / 2 : ℝ) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) / 2 := by ring
      rw [hid] at h1
      rw [hsub]
      linarith

theorem F_eq_succ_of_odd_ge (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 1)
    (hα : 1 / 2 - 1 / (2 * (n.choose 2 : ℝ)) ≤ α) : F n α = n + 1 := by
  rw [F_eq_succ_iff_thm]
  intro e he
  have hc := cast_choose_two_pos hn
  have hc0 : (n.choose 2 : ℝ) ≠ 0 := by linarith
  have hsub : (1 - α) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - α * (n.choose 2 : ℝ) := by ring
  have hth : (1 / 2 - 1 / (2 * (n.choose 2 : ℝ))) * (n.choose 2 : ℝ)
      = (n.choose 2 : ℝ) / 2 - 1 / 2 := by
    field_simp
  have hle : (n.choose 2 : ℝ) / 2 - 1 / 2 ≤ α * (n.choose 2 : ℝ) := by
    rw [← hth]
    exact mul_le_mul_of_nonneg_right hα (by positivity)
  by_cases hcase : 2 * e < n.choose 2
  · left
    have he2 : ((e : ℕ) : ℝ) * 2 + 1 ≤ ((n.choose 2 : ℕ) : ℝ) := by
      have hthis : 2 * e + 1 ≤ n.choose 2 := by omega
      have h : (((2 * e + 1 : ℕ) : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hthis
      push_cast at h
      linarith
    linarith
  · right
    have hcase' : n.choose 2 + 1 ≤ 2 * e := by omega
    have he2 : ((n.choose 2 : ℕ) : ℝ) + 1 ≤ ((e : ℕ) : ℝ) * 2 := by
      have h : (((n.choose 2 + 1 : ℕ) : ℕ) : ℝ) ≤ ((2 * e : ℕ) : ℝ) := by exact_mod_cast hcase'
      push_cast at h
      linarith
    rw [hsub]
    linarith

/-- For odd `binom n 2` (`n ≥ 2`) the jump of `F n α` from `≤ n` to `n + 1` is at
`1/2 - 1/(2 * binom n 2)`. -/
theorem F_eq_succ_iff_odd_thm (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 1) :
    F n α = n + 1 ↔ 1 / 2 - 1 / (2 * (n.choose 2 : ℝ)) ≤ α := by
  constructor
  · intro h
    by_contra hcon
    have : F n α ≤ n := F_le_of_lt hn (by linarith)
    rw [h] at this
    exact Nat.not_succ_le_self n this
  · intro h
    exact F_eq_succ_of_odd_ge hn hC h

/-- For even `binom n 2` (`n ≥ 2`) the jump is at `1/2`: `F n α ≤ n` for every `α < 1/2`.  The
bound `n ≥ 2` is necessary: at `n = 0` and `n = 1`, `binom n 2 = 0` is even, yet `F n α = n + 1`
for every `α`. -/
theorem F_eq_succ_iff_even_thm (hn : 2 ≤ n) (hC : n.choose 2 % 2 = 0) :
    F n α = n + 1 ↔ 1 / 2 ≤ α := by
  constructor
  · intro h
    by_contra hcon
    have : F n α ≤ n := F_le_of_even hn hC (by linarith)
    rw [h] at this
    exact Nat.not_succ_le_self n this
  · intro h
    rw [F_eq_succ_iff_thm]
    intro e he
    have hc0 : (0 : ℝ) < (n.choose 2 : ℝ) := by
      have := cast_choose_two_pos hn
      linarith
    have he' : ((e : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast he
    have hp := mul_le_mul_of_nonneg_right h (le_of_lt hc0)
    by_cases hlow : (e : ℝ) ≤ (n.choose 2 : ℝ) / 2
    · left
      nlinarith
    · right
      nlinarith

/-! ### The plateau at zero -/

/-- For `0 ≤ α` with `α * binom |X| 2 < 1` (`|X| ≥ 3`), a set is `α`-balanced exactly when it is
`0`-balanced: it has at least one edge and at least one non-edge. -/
theorem balancedCard_iff_zero_of_lt (hα : 0 ≤ α) {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (_hX : 3 ≤ X.card) (hαX : α * (X.card.choose 2 : ℝ) < 1) :
    BalancedCard α G X ↔ BalancedCard 0 G X := by
  have hαC : 0 ≤ α * (X.card.choose 2 : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
  have hsub : (1 - α) * (X.card.choose 2 : ℝ)
      = (X.card.choose 2 : ℝ) - α * (X.card.choose 2 : ℝ) := by ring
  unfold BalancedCard
  simp only [zero_mul, sub_zero, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hsub] at h2
    by_cases hz : edgeCount G X = 0
    · rw [hz] at h1
      simp at h1
      linarith
    · have he : (1 : ℝ) ≤ (edgeCount G X : ℝ) := by
        exact_mod_cast (show 1 ≤ edgeCount G X by omega)
      refine ⟨lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) he, ?_⟩
      by_contra hcon
      have hle : ((X.card.choose 2 : ℕ) : ℝ) ≤ (edgeCount G X : ℝ) := by
        exact_mod_cast (not_lt.mp hcon)
      linarith
  · rintro ⟨h1, h2⟩
    have hz : 0 < edgeCount G X := by exact_mod_cast h1
    have he : (1 : ℝ) ≤ (edgeCount G X : ℝ) := by exact_mod_cast (show 1 ≤ edgeCount G X by omega)
    have hlt' : edgeCount G X + 1 ≤ X.card.choose 2 := by exact_mod_cast h2
    have hle : ((edgeCount G X : ℕ) : ℝ) + 1 ≤ (X.card.choose 2 : ℝ) := by exact_mod_cast hlt'
    rw [hsub]
    constructor <;> linarith

/-- For `0 ≤ α < 1 / binom n 2` and `3 ≤ n`: `F n α = F n 0`. -/
theorem F_eq_zero_of_lt_thm (hn : 3 ≤ n) (hα0 : 0 ≤ α)
    (hα : α < 1 / (n.choose 2 : ℝ)) : F n α = F n 0 := by
  have hC : (1 : ℕ) ≤ n.choose 2 := choose_two_pos (by omega)
  have hC0 : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hC
  have hmul : ∀ m : ℕ, 3 ≤ m → m ≤ n → α * (m.choose 2 : ℝ) < 1 := by
    intro m hm hmn
    have hmC : (m.choose 2 : ℕ) ≤ n.choose 2 := Nat.choose_mono 2 hmn
    have hmC' : ((m.choose 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hmC
    have hmC0 : (0 : ℝ) < (m.choose 2 : ℝ) := by
      have : 0 < m.choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this
    calc α * (m.choose 2 : ℝ) < (1 / (n.choose 2 : ℝ)) * (m.choose 2 : ℝ) :=
          mul_lt_mul_of_pos_right hα hmC0
      _ ≤ (1 / (n.choose 2 : ℝ)) * (n.choose 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hmC' (by positivity)
      _ = 1 := by field_simp
  have key : ∀ G : SimpleGraph (Fin n), ∀ m : ℕ,
      HasBalancedSubsets n m α G ↔ HasBalancedSubsets n m 0 G := by
    intro G m
    by_cases hm : 3 ≤ m
    · by_cases hmn : m ≤ n
      · rw [hasBalancedSubsets_iff_card_eq_thm (by omega) G, hasBalancedSubsets_iff_card_eq_thm (by omega) G]
        constructor
        · intro h X hX
          have h3 : 3 ≤ X.card := by rw [hX]; exact hm
          have hx : α * (X.card.choose 2 : ℝ) < 1 := hmul X.card h3 (by rw [hX]; exact hmn)
          exact (balancedCard_iff_zero_of_lt hα0 h3 hx).mp (h X hX)
        · intro h X hX
          have h3 : 3 ≤ X.card := by rw [hX]; exact hm
          have hx : α * (X.card.choose 2 : ℝ) < 1 := hmul X.card h3 (by rw [hX]; exact hmn)
          exact (balancedCard_iff_zero_of_lt hα0 h3 hx).mpr (h X hX)
      · have vac : ∀ β : ℝ, HasBalancedSubsets n m β G := by
          intro β X hX
          have hle : X.card ≤ n := by simpa using Finset.card_le_univ X
          omega
        exact ⟨fun _ => vac 0, fun _ => vac α⟩
    · have hex : ∃ a b : Fin n, a ≠ b := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
        intro h
        have := congrArg Fin.val h
        norm_num at this⟩
      obtain ⟨a, b, hab⟩ := hex
      have hfalse : ∀ β : ℝ, 0 ≤ β → ¬ HasBalancedSubsets n m β G := by
        intro β hβ h
        rcases Nat.lt_or_ge m 1 with hlt | hge
        · have hm0 : m = 0 := by omega
          rw [hm0] at h
          exact not_hasBalancedSubsets_zero G h
        · rcases Nat.lt_or_ge m 2 with hlt2 | hge2
          · have hm1 : m = 1 := by omega
            rw [hm1] at h
            exact not_hasBalancedSubsets_one G ⟨0, by omega⟩ h
          · have hm2' : m = 2 := by omega
            rw [hm2'] at h
            exact not_hasBalancedSubsets_two hβ G a b hab h
      exact ⟨fun h => absurd h (hfalse α hα0), fun h => absurd h (hfalse 0 (by norm_num))⟩
  apply le_antisymm
  · obtain ⟨G, hG⟩ := F_spec (n := n) (α := 0)
    exact F_le_iff.mpr ⟨G, (key G (F n 0)).mpr hG⟩
  · obtain ⟨G, hG⟩ := F_spec (n := n) (α := α)
    exact F_le_iff.mpr ⟨G, (key G (F n α)).mp hG⟩

/-! ### Monotonicity in `α` -/

/-- `F n α` is not decreasing in `α`. -/
theorem F_mono_alpha_thm {α' : ℝ} (hαα : α ≤ α') : F n α ≤ F n α' := by
  obtain ⟨G, hG⟩ := F_spec (n := n) (α := α')
  refine F_le_iff.mpr ⟨G, ?_⟩
  rw [hasBalancedSubsets_iff] at hG ⊢
  intro X hX
  obtain ⟨h1, h2⟩ := hG X hX
  have hC : (0 : ℝ) ≤ (X.card.choose 2 : ℝ) := Nat.cast_nonneg _
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hαα hC) h1, ?_⟩
  have hle : (1 - α') * (X.card.choose 2 : ℝ) ≤ (1 - α) * (X.card.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hαα 1) hC
  exact lt_of_lt_of_le h2 hle

/-! ### Monochromatic cliques are not balanced -/

theorem edgeCount_eq_choose_two_of_clique {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) : edgeCount G X = X.card.choose 2 := by
  classical
  have hcl : G.IsClique (↑X : Set (Fin n)) := by
    rw [SimpleGraph.isClique_iff]
    intro a ha b hb hab
    exact hX a ha b hb hab
  have htop : G.induce (↑X : Set (Fin n)) = ⊤ := SimpleGraph.induce_eq_top.mpr hcl
  have hE : (G.induce (↑X : Set (Fin n))).edgeFinset
      = (⊤ : SimpleGraph ↥(↑X : Set (Fin n))).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rw [htop]
  rw [edgeCount_eq, hE, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

theorem edgeCount_eq_zero_of_anti {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) : edgeCount G X = 0 := by
  rw [edgeCount_eq_sum]
  refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he)
    have haX : a ∈ X := by
      have h' := h
      rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at h'
      exact h'.1
    have hbX : b ∈ X := by
      have h' := h
      rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at h'
      exact h'.2
    exact hX a haX b hbX (G.ne_of_adj hadj) hadj

/-- A monochromatic clique on at least two vertices is not balanced for `α ≥ 0`. -/
theorem not_balancedCard_of_mono_clique {G : SimpleGraph (Fin n)} (hα : 0 ≤ α) {X : Finset (Fin n)}
    (_hX2 : 2 ≤ X.card)
    (hX : (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∨ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b)) :
    ¬ BalancedCard α G X := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le _hX2
  unfold BalancedCard
  rw [hj]
  have hC : (0 : ℕ) < (2 + j).choose 2 := Nat.choose_pos (by omega)
  have hC0 : (0 : ℝ) < (((2 + j).choose 2 : ℕ) : ℝ) := by exact_mod_cast hC
  have hprod : (0 : ℝ) ≤ α * (((2 + j).choose 2 : ℕ) : ℝ) := mul_nonneg hα (le_of_lt hC0)
  have hsub : (1 - α) * (((2 + j).choose 2 : ℕ) : ℝ)
      = (((2 + j).choose 2 : ℕ) : ℝ) - α * (((2 + j).choose 2 : ℕ) : ℝ) := by ring
  rcases hX with hc | hc
  · intro hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [edgeCount_eq_choose_two_of_clique hc, hj, hsub] at h2
    linarith
  · intro hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [edgeCount_eq_zero_of_anti hc] at h1
    norm_num at h1
    linarith

end Erdos563Struct

end
