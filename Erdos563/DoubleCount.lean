module

public import Erdos563.Definitions

/-!
# Double counting for the edge counts inside the subsets of a set (Erdős #563)

The edge count of a set `Z` of `k + 1` vertices is the sum of the edge counts of the sets
`Z.erase v`, `v ∈ Z`, divided by `k - 1`: each edge of `Z` lies in `k - 1` of them.  This is the
deletion identity `sum_erase_edgeCount`.  It gives two heredity facts.

* `balancedCard_of_card_eq`: if every set of `m ≥ 2` vertices is balanced, so is every larger
  set (double counting; the upstream definition quantifies over sets of size at least `m`, so
  it is equivalent to a statement about sets of size exactly `m`).
* `edgeCount_eq_of_constant`: if every set of `m ≥ 3` vertices has exactly `t` edges, then every
  set of `k ≥ m` vertices has `t * k.choose 2 / m.choose 2` edges.  If that is not an integer,
  no such graph exists.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

section DoubleCount

variable {n : ℕ}

theorem edgeCount_eq_sum (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) :
    edgeCount G Y = ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ Y then 1 else 0 := by
  classical
  rw [edgeCount_eq_card, Finset.card_filter]

theorem edgeCount_eq_zero {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} (hX : X.card < 2) :
    edgeCount G X = 0 := by
  rw [edgeCount_eq_sum]
  refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => ?_
  have h2 : e.toFinset.card = 2 := by
    rw [Sym2.card_toFinset, ite_eq_right (SimpleGraph.not_isDiag_of_mem_edgeFinset he)]
  have hle : e.toFinset.card ≤ X.card := Finset.card_le_card h
  rw [h2] at hle
  omega

/-- Deletion identity: each edge of `Z` lies in exactly `Z.card - 2` of the sets `Z.erase v`. -/
theorem sum_erase_edgeCount (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) :
    (∑ v ∈ Z, edgeCount G (Z.erase v)) = (Z.card - 2) * edgeCount G Z := by
  classical
  have key : ∀ e ∈ G.edgeFinset, (∑ v ∈ Z, if e.toFinset ⊆ Z.erase v then (1:ℕ) else 0)
      = (Z.card - 2) * (if e.toFinset ⊆ Z then 1 else 0) := by
    intro e he
    by_cases hsub : e.toFinset ⊆ Z
    · have h2 : e.toFinset.card = 2 := by
        rw [Sym2.card_toFinset, ite_eq_right (SimpleGraph.not_isDiag_of_mem_edgeFinset he)]
      rw [ite_eq_left hsub, mul_one]
      have hv : ∀ v ∈ Z, (if e.toFinset ⊆ Z.erase v then (1:ℕ) else 0)
          = (if v ∉ e.toFinset then 1 else 0) := by
        intro v hv
        by_cases hc : e.toFinset ⊆ Z.erase v
        · rw [ite_eq_left hc, ite_eq_left]
          intro hv'
          exact (Finset.mem_erase.mp (hc hv')).1 rfl
        · rw [ite_eq_right hc, ite_eq_right]
          intro hv'
          exact hc (Finset.subset_erase.mpr ⟨hsub, hv'⟩)
      rw [Finset.sum_congr rfl hv, ← Finset.card_filter, Finset.filter_not]
      have hf : Z.filter (fun a => a ∈ e.toFinset) = e.toFinset := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hf, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h2]
    · rw [ite_eq_right hsub, mul_zero]
      refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h => ?_
      exact hsub (Finset.Subset.trans h (Finset.erase_subset v Z))
  rw [edgeCount_eq_sum G Z, Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => edgeCount_eq_sum G (Z.erase v)), Finset.sum_comm]
  exact Finset.sum_congr rfl key

/-- `2 * (j + 2).choose 2 = (j + 2) * (j + 1)` over the naturals. -/
theorem two_mul_choose_two (j : ℕ) : 2 * (j + 2).choose 2 = (j + 2) * (j + 1) := by
  rw [Nat.choose_two_right]
  have hd : (2 : ℕ) ∣ (j + 2) * (j + 1) := by
    obtain ⟨c, hc⟩ : ∃ c, j = 2 * c ∨ j = 2 * c + 1 := ⟨j / 2, by omega⟩
    rcases hc with rfl | rfl
    · show (2 : ℕ) ∣ 2 * (c + 1) * (2 * c + 1)
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 (c + 1)) _
    · show (2 : ℕ) ∣ (2 * c + 1 + 2) * (2 * (c + 1))
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 (c + 1)) _
  rw [show (j + 2 - 1 : ℕ) = j + 1 from by omega, Nat.mul_div_cancel' hd]

theorem cast_choose_two' (j : ℕ) :
    (((j + 2).choose 2 : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) / 2 := by
  rw [Nat.cast_choose_two]
  have h : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by simp
  rw [h]
  ring

/-- The `k`-subsets of a set of `k + 1` vertices are the sets `Z.erase v`, `v ∈ Z`. -/
theorem sum_powersetCard_edgeCount (G : SimpleGraph (Fin n)) {k : ℕ} (Z : Finset (Fin n))
    (hZ : Z.card = k + 1) :
    (∑ W ∈ Z.powersetCard k, edgeCount G W) = (k - 1) * edgeCount G Z := by
  classical
  have h2 : (∑ v ∈ Z, edgeCount G (Z.erase v)) = ∑ W ∈ Z.powersetCard k, edgeCount G W := by
    refine Finset.sum_bij (fun v _ => Z.erase v) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset v Z, by rw [Finset.card_erase_of_mem hv, hZ]; omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      exact (Finset.erase_inj Z hv₁).mp heq
    · intro W hW
      obtain ⟨hWZ, hWc⟩ := Finset.mem_powersetCard.mp hW
      obtain ⟨a, haW, hains⟩ := Finset.ssubset_iff.mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨hWZ, fun h => by rw [h] at hWc; omega⟩)
      have haZ : a ∈ Z := hains (Finset.mem_insert_self a W)
      have hins : insert a W = Z :=
        Finset.eq_of_subset_of_card_le hains (by rw [Finset.card_insert_of_notMem haW, hWc, hZ])
      exact ⟨a, haZ, by rw [← hins, Finset.erase_insert haW]⟩
  have hk2 : Z.card - 2 = k - 1 := by rw [hZ]; omega
  rw [← h2, sum_erase_edgeCount, hk2]

/-- Heredity step: if the `k`-subsets of `Z` are balanced, so is `Z` (`|Z| = k + 1`). -/
theorem balancedCard_succ {α : ℝ} {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (Z : Finset (Fin n)) (hZ : Z.card = k + 1)
    (h : ∀ W ∈ Z.powersetCard k, BalancedCard α G W) : BalancedCard α G Z := by
  have hkj : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, rfl⟩ := hkj
  classical
  unfold BalancedCard at h ⊢
  rw [hZ]
  have hZne : Z.Nonempty := Finset.card_pos.mp (by rw [hZ]; exact Nat.succ_pos _)
  obtain ⟨v, hv⟩ := hZne
  have hnonempty : (Z.powersetCard (j + 2)).Nonempty :=
    ⟨Z.erase v, Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset v Z, by rw [Finset.card_erase_of_mem hv, hZ]; omega⟩⟩
  have hcard : (Z.powersetCard (j + 2)).card = j + 3 := by
    rw [Finset.card_powersetCard, hZ, Nat.choose_succ_self_right]
  have hsum' : (∑ W ∈ Z.powersetCard (j + 2), edgeCount G W) = (j + 1) * edgeCount G Z := by
    have h1 := sum_powersetCard_edgeCount G Z hZ
    rw [show (j + 2 - 1 : ℕ) = j + 1 from by omega] at h1
    exact h1
  have hsum : (∑ W ∈ Z.powersetCard (j + 2), (edgeCount G W : ℝ))
      = ((j + 1 : ℕ) : ℝ) * (edgeCount G Z : ℝ) := by
    push_cast
    exact_mod_cast hsum'
  have hlo := Finset.sum_lt_sum_of_nonempty (s := Z.powersetCard (j + 2)) hnonempty
    (f := fun W => α * (((j + 2).choose 2 : ℕ) : ℝ)) (g := fun W => (edgeCount G W : ℝ))
    (fun W hW => by
      have hw := (h W hW).1
      rw [(Finset.mem_powersetCard.mp hW).2] at hw
      exact hw)
  have hhi := Finset.sum_lt_sum_of_nonempty (s := Z.powersetCard (j + 2)) hnonempty
    (f := fun W => (edgeCount G W : ℝ)) (g := fun W => (1 - α) * (((j + 2).choose 2 : ℕ) : ℝ))
    (fun W hW => by
      have hw := (h W hW).2
      rw [(Finset.mem_powersetCard.mp hW).2] at hw
      exact hw)
  rw [Finset.sum_const, hcard, nsmul_eq_mul, hsum] at hlo hhi
  have hid : (((j + 3 : ℕ) : ℝ)) * (((j + 2).choose 2 : ℕ) : ℝ)
      = ((j + 1 : ℕ) : ℝ) * (((j + 3).choose 2 : ℕ) : ℝ) := by
    rw [cast_choose_two', cast_choose_two']
    push_cast
    ring
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hkey : ((j + 3 : ℕ) : ℝ) * (α * (((j + 2).choose 2 : ℕ) : ℝ))
      = ((j + 1 : ℕ) : ℝ) * (α * (((j + 3).choose 2 : ℕ) : ℝ)) := by
    linear_combination α * hid
  have hkey2 : ((j + 3 : ℕ) : ℝ) * ((1 - α) * (((j + 2).choose 2 : ℕ) : ℝ))
      = ((j + 1 : ℕ) : ℝ) * ((1 - α) * (((j + 3).choose 2 : ℕ) : ℝ)) := by
    linear_combination (1 - α) * hid
  show α * (((j + 3 : ℕ).choose 2 : ℕ) : ℝ) < (edgeCount G Z : ℝ) ∧
    (edgeCount G Z : ℝ) < (1 - α) * (((j + 3 : ℕ).choose 2 : ℕ) : ℝ)
  constructor
  · by_contra hcon
    have hle : ((j + 1 : ℕ) : ℝ) * (edgeCount G Z : ℝ) ≤
        ((j + 1 : ℕ) : ℝ) * (α * (((j + 3).choose 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) (le_of_lt hj)
    linarith
  · by_contra hcon
    have hle : ((j + 1 : ℕ) : ℝ) * ((1 - α) * (((j + 3).choose 2 : ℕ) : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) * (edgeCount G Z : ℝ) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) (le_of_lt hj)
    linarith

/-- Double counting heredity: if every set of exactly `m ≥ 2` vertices is balanced, so is every
set of at least `m` vertices. -/
theorem balancedCard_of_card_eq {α : ℝ} {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n))
    (h : ∀ W : Finset (Fin n), W.card = m → BalancedCard α G W) :
    ∀ (k : ℕ), m ≤ k → ∀ Z : Finset (Fin n), Z.card = k → BalancedCard α G Z := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro Z hZ; exact h Z hZ
  | succ k hk IH =>
    intro Z hZ
    exact balancedCard_succ (le_trans hm hk) G Z hZ
      (fun W hW => IH W (Finset.mem_powersetCard.mp hW).2)

/-- The upstream condition on sets of size at least `m` is the condition on sets of size `m`. -/
theorem hasBalancedSubsets_iff_card_eq_thm {α : ℝ} {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m α G ↔ ∀ X : Finset (Fin n), X.card = m → BalancedCard α G X := by
  rw [hasBalancedSubsets_iff]
  constructor
  · intro h X hX; exact h X (le_of_eq hX.symm)
  · intro h X hX
    exact balancedCard_of_card_eq hm G h X.card hX X rfl

/-- Constant-count heredity: if every set of `m ≥ 3` vertices has exactly `t` edges, then every
set of `k ≥ m` vertices satisfies `m.choose 2 * edgeCount = t * k.choose 2`. -/
theorem edgeCount_eq_of_constant (m k t : ℕ) (hm : 3 ≤ m) (hk : m ≤ k) (G : SimpleGraph (Fin n))
    (h : ∀ W : Finset (Fin n), W.card = m → edgeCount G W = t) :
    ∀ Z : Finset (Fin n), Z.card = k → m.choose 2 * edgeCount G Z = t * k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => intro Z hZ; rw [h Z hZ]; ring
  | succ k hk IH =>
    have hkj : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    obtain ⟨j, rfl⟩ := hkj
    intro Z hZ
    have hsum := sum_powersetCard_edgeCount G Z hZ
    rw [show (j + 3 - 1 : ℕ) = j + 2 from by omega] at hsum
    have hsum' : m.choose 2 * (∑ W ∈ Z.powersetCard (j + 3), edgeCount G W)
        = (j + 4) * (t * (j + 3).choose 2) := by
      rw [Finset.mul_sum,
        Finset.sum_congr rfl (fun W hW => IH W (Finset.mem_powersetCard.mp hW).2),
        Finset.sum_const, Finset.card_powersetCard, hZ, Nat.choose_succ_self_right, nsmul_eq_mul]
      rfl
    have hid : (j + 2) * (j + 4).choose 2 = (j + 4) * (j + 3).choose 2 := by
      have h1 : 2 * (j + 4).choose 2 = (j + 4) * (j + 3) := by
        simpa only [show (j + 4 : ℕ) = j + 2 + 2 from by omega,
          show (j + 3 : ℕ) = j + 2 + 1 from by omega] using two_mul_choose_two (j + 2)
      have h2 : 2 * (j + 3).choose 2 = (j + 3) * (j + 2) := by
        simpa only [show (j + 3 : ℕ) = j + 1 + 2 from by omega,
          show (j + 2 : ℕ) = j + 1 + 1 from by omega] using two_mul_choose_two (j + 1)
      have key : 2 * ((j + 2) * (j + 4).choose 2) = 2 * ((j + 4) * (j + 3).choose 2) := by
        calc 2 * ((j + 2) * (j + 4).choose 2) = (j + 2) * (2 * (j + 4).choose 2) := by ring
          _ = (j + 2) * ((j + 4) * (j + 3)) := by rw [h1]
          _ = (j + 4) * ((j + 3) * (j + 2)) := by ring
          _ = (j + 4) * (2 * (j + 3).choose 2) := by rw [← h2]
          _ = 2 * ((j + 4) * (j + 3).choose 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) key
    have hkey : (j + 2) * (m.choose 2 * edgeCount G Z) = (j + 2) * (t * (j + 4).choose 2) := by
      calc (j + 2) * (m.choose 2 * edgeCount G Z)
          = m.choose 2 * ((j + 2) * edgeCount G Z) := by ring
        _ = m.choose 2 * (∑ W ∈ Z.powersetCard (j + 3), edgeCount G W) := by rw [hsum]
        _ = (j + 4) * (t * (j + 3).choose 2) := hsum'
        _ = t * ((j + 4) * (j + 3).choose 2) := by ring
        _ = t * ((j + 2) * (j + 4).choose 2) := by rw [hid]
        _ = (j + 2) * (t * (j + 4).choose 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hkey

end DoubleCount

end Erdos563Struct

end
