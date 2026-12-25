module

public import Erdos563.DoubleCount

/-!
# Second moment of the edge counts of the `j`-subsets (Erdős #563)
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ}

/-- The `j`-subsets of `Fin n`. -/
def subsets (n j : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard j

theorem mem_subsets {X : Finset (Fin n)} : X ∈ subsets n j ↔ X.card = j := by
  simp [subsets, Finset.mem_powersetCard]

theorem card_subsets (n j : ℕ) : (subsets n j).card = n.choose j := by
  simp [subsets, Finset.card_powersetCard]

theorem sum_boole_nat {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  classical
  rw [Finset.sum_ite (M := ℕ), Finset.sum_const_zero, add_zero, Finset.sum_const (M := ℕ)]
  simp

theorem sum_comm_het {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → β → M) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y :=
  @Finset.sum_comm β M α _ s t f

theorem sum_comm13_het {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → M) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z)
      = ∑ z ∈ u, ∑ y ∈ t, ∑ x ∈ s, f x y z := by
  calc (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z)
      = ∑ y ∈ t, ∑ x ∈ s, ∑ z ∈ u, f x y z :=
        sum_comm_het s t (fun x y => ∑ z ∈ u, f x y z)
    _ = ∑ y ∈ t, ∑ z ∈ u, ∑ x ∈ s, f x y z := by
        refine Finset.sum_congr rfl ?_
        intro y _
        exact sum_comm_het s u (fun x z => f x y z)
    _ = ∑ z ∈ u, ∑ y ∈ t, ∑ x ∈ s, f x y z :=
        sum_comm_het t u (fun y z => ∑ x ∈ s, f x y z)

/-- The number of `j`-subsets containing a fixed `k`-set. -/
theorem card_subsets_superset (s : Finset (Fin n)) (hs : s.card = k) (hk : k ≤ j) :
    ((subsets n j).filter (fun X => s ⊆ X)).card = (n - k).choose (j - k) := by
  classical
  rw [subsets]
  rw [Finset.card_filter_powersetCard_subset (s := s) (t := Finset.univ) (n := j)
    (Finset.subset_univ s) (by rw [hs]; exact hk)]
  simp [hs]

/-- Sum of the edge counts over all `j`-subsets. -/
theorem sum_edgeCount_subsets (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 2 ≤ j) :
    (∑ X ∈ subsets n j, edgeCount G X) = G.edgeFinset.card * (n - 2).choose (j - 2) := by
  classical
  have h1 : ∀ X ∈ subsets n j, edgeCount G X
      = ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ X then (1 : ℕ) else 0 :=
    fun X _ => edgeCount_eq_sum G X
  calc (∑ X ∈ subsets n j, edgeCount G X)
      = ∑ e ∈ G.edgeFinset, ∑ X ∈ subsets n j,
          if e.toFinset ⊆ X then (1 : ℕ) else 0 := by
        rw [Finset.sum_congr rfl h1]
        exact sum_comm_het (subsets n j) G.edgeFinset
          (fun X e => if e.toFinset ⊆ X then (1 : ℕ) else 0)
    _ = ∑ e ∈ G.edgeFinset, (n - 2).choose (j - 2) := by
        refine Finset.sum_congr rfl ?_
        intro e he
        have hcard : e.toFinset.card = 2 := by
          rw [Sym2.card_toFinset, ite_eq_right (SimpleGraph.not_isDiag_of_mem_edgeFinset he)]
        have hcount := card_subsets_superset (n := n) (j := j) e.toFinset hcard (by omega)
        have hsum : (∑ X ∈ subsets n j, if e.toFinset ⊆ X then (1 : ℕ) else 0)
            = ((subsets n j).filter (fun X => e.toFinset ⊆ X)).card := by
          rw [sum_boole_nat]
        rw [hsum, hcount]
    _ = G.edgeFinset.card * (n - 2).choose (j - 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        norm_cast

/-! ### Ordered adjacent pairs of edges -/

theorem card_toFinset_of_mem_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
  rw [Sym2.card_toFinset, ite_eq_right (SimpleGraph.not_isDiag_of_mem_edgeFinset he)]

theorem choose_two_mul (n j : ℕ) (hj : 2 ≤ j) :
    (n.choose j) * (j * (j - 1)) = (n * (n - 1)) * ((n - 2).choose (j - 2)) := by
  have h := Nat.choose_mul (n := n) (k := j) (s := 2) hj
  have h2j := Nat.two_mul_choose_two j
  have h2n := Nat.two_mul_choose_two n
  calc n.choose j * (j * (j - 1)) = n.choose j * (2 * j.choose 2) := by rw [h2j]
    _ = 2 * (n.choose j * j.choose 2) := by ring
    _ = 2 * (n.choose 2 * (n - 2).choose (j - 2)) := by rw [h]
    _ = (2 * n.choose 2) * (n - 2).choose (j - 2) := by ring
    _ = (n * (n - 1)) * (n - 2).choose (j - 2) := by rw [h2n]

/-- Ordered pairs of distinct edges sharing a vertex. -/
noncomputable def adjacentPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n) × Sym2 (Fin n)) :=
  G.edgeFinset.offDiag.filter (fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)

theorem adjacentPairs_card (G : SimpleGraph (Fin n)) :
    (adjacentPairs G).card = ∑ v : Fin n, G.degree v * (G.degree v - 1) := by
  classical
  have h1 : (adjacentPairs G).card
      = ∑ p ∈ G.edgeFinset.offDiag,
          (if (p.1.toFinset ∩ p.2.toFinset).Nonempty then (1 : ℕ) else 0) := by
    rw [adjacentPairs, sum_boole_nat]
  have h2 : ∀ p ∈ G.edgeFinset.offDiag,
      (if (p.1.toFinset ∩ p.2.toFinset).Nonempty then (1 : ℕ) else 0)
        = ∑ v : Fin n, if v ∈ p.1 ∧ v ∈ p.2 then (1 : ℕ) else 0 := by
    intro p hp
    rw [Finset.sum_ite (M := ℕ), Finset.sum_const_zero, add_zero, Finset.sum_const (M := ℕ)]
    have hfilter : (Finset.univ.filter (fun v => v ∈ p.1 ∧ v ∈ p.2))
        = p.1.toFinset ∩ p.2.toFinset := by
      ext v
      simp [Sym2.mem_toFinset]
    rw [hfilter]
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hcard : (p.1.toFinset ∩ p.2.toFinset).card ≤ 1 := by
      have hsub : p.1.toFinset ∩ p.2.toFinset ⊆ p.1.toFinset := Finset.inter_subset_left
      have h2 : p.1.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hp).1
      have hsub2 : p.1.toFinset ∩ p.2.toFinset ⊆ p.2.toFinset := Finset.inter_subset_right
      have hne' : p.1.toFinset ≠ p.2.toFinset := by
        intro heq
        exact hne (Sym2.ext fun x => by
          rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq])
      have hle2 : (p.1.toFinset ∩ p.2.toFinset).card ≤ 2 := by
        calc (p.1.toFinset ∩ p.2.toFinset).card ≤ p.1.toFinset.card := Finset.card_le_card hsub
          _ = 2 := h2
      by_contra hcon
      have hcard2 : (p.1.toFinset ∩ p.2.toFinset).card = 2 := by omega
      have heq1 : p.1.toFinset ∩ p.2.toFinset = p.1.toFinset := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [hcard2, h2]
      have heq2 : p.1.toFinset ∩ p.2.toFinset = p.2.toFinset := by
        apply Finset.eq_of_subset_of_card_le hsub2
        rw [hcard2, card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hp).2.1]
      exact hne' (heq1.symm.trans heq2)
    by_cases hnon : (p.1.toFinset ∩ p.2.toFinset).Nonempty
    · have : (p.1.toFinset ∩ p.2.toFinset).card = 1 := by
        have := Finset.card_pos.mpr hnon
        omega
      rw [ite_eq_left hnon, this]
      simp
    · have : (p.1.toFinset ∩ p.2.toFinset).card = 0 := by
        exact Finset.card_eq_zero.mpr (by simpa using hnon)
      rw [ite_eq_right hnon, this]
      simp
  rw [h1]
  calc (∑ p ∈ G.edgeFinset.offDiag,
        (if (p.1.toFinset ∩ p.2.toFinset).Nonempty then (1 : ℕ) else 0))
      = ∑ p ∈ G.edgeFinset.offDiag,
          ∑ v : Fin n, if v ∈ p.1 ∧ v ∈ p.2 then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        exact h2 p hp
    _ = ∑ v : Fin n, ∑ p ∈ G.edgeFinset.offDiag,
        if v ∈ p.1 ∧ v ∈ p.2 then (1 : ℕ) else 0 := by
        exact sum_comm_het G.edgeFinset.offDiag Finset.univ
          (fun p v => if v ∈ p.1 ∧ v ∈ p.2 then (1 : ℕ) else 0)
    _ = ∑ v : Fin n, ((G.incidenceFinset v).offDiag).card := by
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [sum_boole_nat]
        congr 1
        rw [SimpleGraph.incidenceFinset_eq_filter]
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨⟨h1, by simpa using h4.1⟩, ⟨h2, by simpa using h4.2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
          exact ⟨⟨h1, h3, h5⟩, ⟨by simpa using h2, by simpa using h4⟩⟩
    _ = ∑ v : Fin n, G.degree v * (G.degree v - 1) := by
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [Finset.offDiag_card, SimpleGraph.card_incidenceFinset_eq_degree, Nat.mul_sub, mul_one]

/-- The number of `j`-subsets containing two given edges. -/
theorem count_subsets_two_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)}
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hj : 4 ≤ j) :
    (∑ X ∈ subsets n j, (if e.toFinset ⊆ X then (1 : ℕ) else 0) *
        (if f.toFinset ⊆ X then (1 : ℕ) else 0))
      = (n - (e.toFinset ∪ f.toFinset).card).choose (j - (e.toFinset ∪ f.toFinset).card) := by
  classical
  have hcard : (e.toFinset ∪ f.toFinset).card ≤ 4 := by
    have h1 := card_toFinset_of_mem_edgeFinset he
    have h2 := card_toFinset_of_mem_edgeFinset hf
    calc (e.toFinset ∪ f.toFinset).card ≤ e.toFinset.card + f.toFinset.card :=
          Finset.card_union_le _ _
      _ = 4 := by omega
  have hle : (e.toFinset ∪ f.toFinset).card ≤ j := by omega
  have hcount := card_subsets_superset (n := n) (j := j) (e.toFinset ∪ f.toFinset) rfl hle
  have hprod : ∀ X : Finset (Fin n),
      (if e.toFinset ⊆ X then (1 : ℕ) else 0) * (if f.toFinset ⊆ X then (1 : ℕ) else 0)
        = if e.toFinset ∪ f.toFinset ⊆ X then (1 : ℕ) else 0 := by
    intro X
    by_cases h : e.toFinset ∪ f.toFinset ⊆ X
    · rw [ite_eq_left h]
      obtain ⟨h1, h2⟩ := Finset.union_subset_iff.mp h
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h]
      by_cases h1 : e.toFinset ⊆ X
      · by_cases h2 : f.toFinset ⊆ X
        · exact absurd (Finset.union_subset_iff.mpr ⟨h1, h2⟩) h
        · simp [h2]
      · simp [h1]
  rw [Finset.sum_congr rfl (fun X _ => hprod X), sum_boole_nat, hcount]

theorem inter_card_of_adjacent {n : ℕ} {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)}
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hne : e ≠ f)
    (h : (e.toFinset ∩ f.toFinset).Nonempty) : (e.toFinset ∩ f.toFinset).card = 1 := by
  have hsub : e.toFinset ∩ f.toFinset ⊆ e.toFinset := Finset.inter_subset_left
  have hsub2 : e.toFinset ∩ f.toFinset ⊆ f.toFinset := Finset.inter_subset_right
  have h1 : e.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset he
  have h2 : f.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset hf
  have hle2 : (e.toFinset ∩ f.toFinset).card ≤ 2 := by
    calc (e.toFinset ∩ f.toFinset).card ≤ e.toFinset.card := Finset.card_le_card hsub
      _ = 2 := h1
  have hle : (e.toFinset ∩ f.toFinset).card ≤ 1 := by
    by_contra hcon
    have hcard2 : (e.toFinset ∩ f.toFinset).card = 2 := by omega
    have heq1 : e.toFinset ∩ f.toFinset = e.toFinset := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard2, h1]
    have heq2 : e.toFinset ∩ f.toFinset = f.toFinset := by
      apply Finset.eq_of_subset_of_card_le hsub2
      rw [hcard2, h2]
    exact hne (Sym2.ext fun x => by
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq1.symm.trans heq2])
  have hpos : 0 < (e.toFinset ∩ f.toFinset).card := Finset.card_pos.mpr h
  omega

/-- The second moment of the edge counts over the `j`-subsets. -/
theorem sum_edgeCount_sq_subsets_thm (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (∑ X ∈ subsets n j, (edgeCount G X)^2)
      = G.edgeFinset.card * (n - 2).choose (j - 2)
        + (adjacentPairs G).card * (n - 3).choose (j - 3)
        + ((G.edgeFinset.offDiag.card - (adjacentPairs G).card) * (n - 4).choose (j - 4)) := by
  classical
  have h1 : ∀ X ∈ subsets n j, (edgeCount G X)^2
      = ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset,
          (if e.toFinset ⊆ X then (1 : ℕ) else 0) * (if f.toFinset ⊆ X then (1 : ℕ) else 0) := by
    intro X _
    rw [edgeCount_eq_sum G X, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl h1]
  rw [sum_comm13_het (subsets n j) G.edgeFinset G.edgeFinset
    (fun X e f => (if e.toFinset ⊆ X then (1 : ℕ) else 0) *
      (if f.toFinset ⊆ X then (1 : ℕ) else 0))]
  have h2 : ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset,
      (∑ X ∈ subsets n j, (if f.toFinset ⊆ X then (1 : ℕ) else 0) *
          (if e.toFinset ⊆ X then (1 : ℕ) else 0))
        = (n - (e.toFinset ∪ f.toFinset).card).choose
            (j - (e.toFinset ∪ f.toFinset).card) := by
    intro e he f hf
    calc (∑ X ∈ subsets n j, (if f.toFinset ⊆ X then (1 : ℕ) else 0) *
          (if e.toFinset ⊆ X then (1 : ℕ) else 0))
        = ∑ X ∈ subsets n j, (if e.toFinset ⊆ X then (1 : ℕ) else 0) *
            (if f.toFinset ⊆ X then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro X _
          ring
      _ = (n - (e.toFinset ∪ f.toFinset).card).choose
            (j - (e.toFinset ∪ f.toFinset).card) := count_subsets_two_edges he hf hj
  rw [Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun f hf => h2 e he f hf))]
  rw [← Finset.sum_product (s := G.edgeFinset) (t := G.edgeFinset)
    (f := fun p => (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
      (j - (p.1.toFinset ∪ p.2.toFinset).card))]
  rw [← Finset.diag_union_offDiag]
  rw [Finset.sum_union (Finset.disjoint_diag_offDiag G.edgeFinset)]
  have hdiag : (∑ p ∈ G.edgeFinset.diag,
      (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
        (j - (p.1.toFinset ∪ p.2.toFinset).card))
      = G.edgeFinset.card * (n - 2).choose (j - 2) := by
    rw [Finset.diag, Finset.sum_map]
    simp
    have h3 : ∀ x ∈ G.edgeFinset,
        (n - x.toFinset.card).choose (j - x.toFinset.card) = (n - 2).choose (j - 2) := by
      intro x hx
      have hcard : x.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset hx
      rw [hcard]
    rw [Finset.sum_congr rfl (fun x hx => h3 x hx), Finset.sum_const, nsmul_eq_mul]
    norm_cast
  have hoff : (∑ p ∈ G.edgeFinset.offDiag,
      (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
        (j - (p.1.toFinset ∪ p.2.toFinset).card))
      = (adjacentPairs G).card * (n - 3).choose (j - 3)
        + ((G.edgeFinset.offDiag.card - (adjacentPairs G).card) * (n - 4).choose (j - 4)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := G.edgeFinset.offDiag)
      (p := fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)
      (f := fun p => (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
        (j - (p.1.toFinset ∪ p.2.toFinset).card))]
    have hA : G.edgeFinset.offDiag.filter (fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)
        = adjacentPairs G := rfl
    rw [hA]
    have hadj : ∀ p ∈ adjacentPairs G,
        (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
          (j - (p.1.toFinset ∪ p.2.toFinset).card) = (n - 3).choose (j - 3) := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hmem.1).2.2
      have hinter : (p.1.toFinset ∩ p.2.toFinset).card = 1 :=
        inter_card_of_adjacent (Finset.mem_offDiag.mp hmem.1).1 (Finset.mem_offDiag.mp hmem.1).2.1
          hne hmem.2
      have hcard : (p.1.toFinset ∪ p.2.toFinset).card = 3 := by
        have h1 := card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hmem.1).1
        have h2 := card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hmem.1).2.1
        have h := Finset.card_union_add_card_inter p.1.toFinset p.2.toFinset
        omega
      rw [hcard]
    rw [Finset.sum_congr rfl (fun p hp => hadj p hp), Finset.sum_const, nsmul_eq_mul]
    have hnot : ∀ p ∈ G.edgeFinset.offDiag.filter (fun p => ¬(p.1.toFinset ∩ p.2.toFinset).Nonempty),
        (n - (p.1.toFinset ∪ p.2.toFinset).card).choose
          (j - (p.1.toFinset ∪ p.2.toFinset).card) = (n - 4).choose (j - 4) := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hmem.1).2.2
      have hinter : (p.1.toFinset ∩ p.2.toFinset).card = 0 := by
        exact Finset.card_eq_zero.mpr (by simpa using hmem.2)
      have hcard : (p.1.toFinset ∪ p.2.toFinset).card = 4 := by
        have h1 := card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hmem.1).1
        have h2 := card_toFinset_of_mem_edgeFinset (Finset.mem_offDiag.mp hmem.1).2.1
        have h := Finset.card_union_add_card_inter p.1.toFinset p.2.toFinset
        omega
      rw [hcard]
    rw [Finset.sum_congr rfl (fun p hp => hnot p hp), Finset.sum_const, nsmul_eq_mul]
    have hcard2 : (G.edgeFinset.offDiag.filter (fun p => ¬(p.1.toFinset ∩ p.2.toFinset).Nonempty)).card
        = G.edgeFinset.offDiag.card - (adjacentPairs G).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := G.edgeFinset.offDiag)
        (p := fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)
      change (G.edgeFinset.offDiag.filter (fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)).card +
        (G.edgeFinset.offDiag.filter (fun p => ¬(p.1.toFinset ∩ p.2.toFinset).Nonempty)).card
        = G.edgeFinset.offDiag.card at h
      rw [show G.edgeFinset.offDiag.filter (fun p => (p.1.toFinset ∩ p.2.toFinset).Nonempty)
        = adjacentPairs G from rfl] at h
      omega
    rw [hcard2]
    norm_cast
  rw [hdiag, hoff]
  ring

/-- The first moment, cast to the integers. -/
theorem sum_edgeCount_cast (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 2 ≤ j) :
    (∑ X ∈ subsets n j, (edgeCount G X : ℤ))
      = (G.edgeFinset.card : ℤ) * (((n - 2).choose (j - 2) : ℕ) : ℤ) := by
  exact_mod_cast sum_edgeCount_subsets G j hj

/-- The second moment, cast to the integers. -/
theorem sum_edgeCount_sq_cast (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (∑ X ∈ subsets n j, ((edgeCount G X : ℕ) : ℤ)^2)
      = (G.edgeFinset.card : ℤ) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
        + ((adjacentPairs G).card : ℤ) * (((n - 3).choose (j - 3) : ℕ) : ℤ)
        + ((G.edgeFinset.offDiag.card - (adjacentPairs G).card : ℕ) : ℤ)
            * (((n - 4).choose (j - 4) : ℕ) : ℤ) := by
  exact_mod_cast sum_edgeCount_sq_subsets_thm G j hj

/-- The sum of squared deviations of the edge counts from their mean. -/
noncomputable def Q (G : SimpleGraph (Fin n)) (j : ℕ) : ℤ :=
  ∑ X ∈ subsets n j,
    (((n * (n - 1) : ℕ) : ℤ) * (edgeCount G X : ℤ)
      - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))^2

theorem descFactorial_two' (n : ℕ) : n.descFactorial 2 = n * (n - 1) := by
  show n.descFactorial (1 + 1) = n * (n - 1)
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  ring

theorem descFactorial_three' (n : ℕ) : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  show n.descFactorial (2 + 1) = n * (n - 1) * (n - 2)
  rw [Nat.descFactorial_succ, descFactorial_two']
  ring

theorem descFactorial_four' (n : ℕ) :
    n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  show n.descFactorial (3 + 1) = n * (n - 1) * (n - 2) * (n - 3)
  rw [Nat.descFactorial_succ, descFactorial_three']
  ring

theorem choose_three_mul (n j : ℕ) (hj : 3 ≤ j) :
    (n.choose j) * (j * (j - 1) * (j - 2))
      = (n * (n - 1) * (n - 2)) * ((n - 3).choose (j - 3)) := by
  have h := Nat.choose_mul (n := n) (k := j) (s := 3) hj
  have h3j : 6 * j.choose 3 = j * (j - 1) * (j - 2) := by
    have h : j.descFactorial 3 = 6 * j.choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
    rw [← h, descFactorial_three']
  have h3n : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h : n.descFactorial 3 = 6 * n.choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
    rw [← h, descFactorial_three']
  calc n.choose j * (j * (j - 1) * (j - 2)) = n.choose j * (6 * j.choose 3) := by rw [h3j]
    _ = 6 * (n.choose j * j.choose 3) := by ring
    _ = 6 * (n.choose 3 * (n - 3).choose (j - 3)) := by rw [h]
    _ = (6 * n.choose 3) * (n - 3).choose (j - 3) := by ring
    _ = (n * (n - 1) * (n - 2)) * (n - 3).choose (j - 3) := by rw [h3n]

theorem choose_four_mul (n j : ℕ) (hj : 4 ≤ j) :
    (n.choose j) * (j * (j - 1) * (j - 2) * (j - 3))
      = (n * (n - 1) * (n - 2) * (n - 3)) * ((n - 4).choose (j - 4)) := by
  have h := Nat.choose_mul (n := n) (k := j) (s := 4) hj
  have h4j : 24 * j.choose 4 = j * (j - 1) * (j - 2) * (j - 3) := by
    have h : j.descFactorial 4 = 24 * j.choose 4 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
    rw [← h, descFactorial_four']
  have h4n : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have h : n.descFactorial 4 = 24 * n.choose 4 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num
    rw [← h, descFactorial_four']
  calc n.choose j * (j * (j - 1) * (j - 2) * (j - 3))
      = n.choose j * (24 * j.choose 4) := by rw [h4j]
    _ = 24 * (n.choose j * j.choose 4) := by ring
    _ = 24 * (n.choose 4 * (n - 4).choose (j - 4)) := by rw [h]
    _ = (24 * n.choose 4) * (n - 4).choose (j - 4) := by ring
    _ = (n * (n - 1) * (n - 2) * (n - 3)) * (n - 4).choose (j - 4) := by rw [h4n]

theorem cauchy_degrees_thm (G : SimpleGraph (Fin n)) :
    4 * (G.edgeFinset.card : ℤ) ^ 2 ≤ (n : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
      + 2 * (n : ℤ) * (G.edgeFinset.card : ℤ) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G) (V := Fin n)
  have hsq := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin n))) (f := fun v => G.degree v)
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hdeg : (∑ v : Fin n, (G.degree v)^2)
      = (∑ v : Fin n, G.degree v * (G.degree v - 1)) + 2 * G.edgeFinset.card := by
    have h : ∀ v : Fin n, (G.degree v)^2 = G.degree v * (G.degree v - 1) + G.degree v := by
      intro v
      cases Nat.eq_zero_or_pos (G.degree v) with
      | inl h0 => simp [h0]
      | inr h0 =>
        have h1 : G.degree v - 1 + 1 = G.degree v := by omega
        calc (G.degree v)^2 = G.degree v * G.degree v := by ring
          _ = G.degree v * ((G.degree v - 1) + 1) := by rw [h1]
          _ = G.degree v * (G.degree v - 1) + G.degree v := by ring
    rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_add_distrib, ← hsum]
  rw [hcard, hsum, hdeg] at hsq
  push_cast at hsq ⊢
  nlinarith

theorem Q_eq (G : SimpleGraph (Fin n)) (j : ℕ) :
    Q G j = (((n * (n - 1) : ℕ) : ℤ))^2 * (∑ X ∈ subsets n j, ((edgeCount G X : ℕ) : ℤ)^2)
      - 2 * (((n * (n - 1) : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
          * (∑ X ∈ subsets n j, (edgeCount G X : ℤ)))
      + ((j * (j - 1) : ℕ) : ℤ)^2 * (G.edgeFinset.card : ℤ)^2 * (((n.choose j : ℕ) : ℤ)) := by
  classical
  unfold Q
  have h : ∀ X ∈ subsets n j,
      (((n * (n - 1) : ℕ) : ℤ) * (edgeCount G X : ℤ)
          - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))^2
        = (((n * (n - 1) : ℕ) : ℤ))^2 * ((edgeCount G X : ℕ) : ℤ)^2
          - 2 * (((n * (n - 1) : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ)
              * (G.edgeFinset.card : ℤ) * (edgeCount G X : ℤ))
          + ((j * (j - 1) : ℕ) : ℤ)^2 * (G.edgeFinset.card : ℤ)^2 := by
    intro X _
    push_cast
    ring
  rw [Finset.sum_congr rfl h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ X ∈ subsets n j,
      (((n * (n - 1) : ℕ) : ℤ))^2 * ((edgeCount G X : ℕ) : ℤ)^2)
      = (((n * (n - 1) : ℕ) : ℤ))^2 * (∑ X ∈ subsets n j, ((edgeCount G X : ℕ) : ℤ)^2) := by
    rw [Finset.mul_sum]
  have h2 : (∑ X ∈ subsets n j,
      2 * (((n * (n - 1) : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
        * (edgeCount G X : ℤ)))
      = 2 * (((n * (n - 1) : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
          * (∑ X ∈ subsets n j, (edgeCount G X : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.mul_sum]
  have h3 : (∑ X ∈ subsets n j,
      ((j * (j - 1) : ℕ) : ℤ)^2 * (G.edgeFinset.card : ℤ)^2)
      = ((j * (j - 1) : ℕ) : ℤ)^2 * (G.edgeFinset.card : ℤ)^2 * (((n.choose j : ℕ) : ℤ)) := by
    rw [Finset.sum_const (M := ℤ) (s := subsets n j)
      (b := ((j * (j - 1) : ℕ) : ℤ) ^ 2 * (G.edgeFinset.card : ℤ) ^ 2), card_subsets]
    push_cast
    ring
  rw [h1, h2, h3]

/-- The upper bound on `Q` from the windows. -/
theorem Q_upper_thm (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j)
    (σj σn : ℕ)
    (hwin : ∀ X ∈ subsets n j,
      2 * (edgeCount G X : ℕ) ≤ (j.choose 2 : ℕ) + σj
      ∧ (j.choose 2 : ℕ) ≤ 2 * (edgeCount G X : ℕ) + σj)
    (hE1 : 2 * (G.edgeFinset.card : ℕ) ≤ (n.choose 2 : ℕ) + σn)
    (hE2 : (n.choose 2 : ℕ) ≤ 2 * (G.edgeFinset.card : ℕ) + σn) :
    4 * ((j * (j - 1) : ℕ) : ℤ) * Q G j
      ≤ (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
              + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
  have hC2 : ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ)
      = ((n * (n - 1) : ℕ) : ℤ) * (((n - 2).choose (j - 2) : ℕ) : ℤ) := by
    have h := choose_two_mul n j (by omega)
    exact_mod_cast h
  have hJ2 : (0 : ℤ) ≤ ((j * (j - 1) : ℕ) : ℤ) := by positivity
  have hsum : 4 * Q G j
      ≤ ((n.choose j : ℕ) : ℤ) * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
          + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
    unfold Q
    rw [Finset.mul_sum]
    calc (∑ X ∈ subsets n j, 4 * ((((n * (n - 1) : ℕ) : ℤ)) * (edgeCount G X : ℤ)
          - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))^2)
        ≤ ∑ X ∈ subsets n j, ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
          refine Finset.sum_le_sum ?_
          intro X hX
          have hX1 := (hwin X hX).1
          have hX2 := (hwin X hX).2
          have hX1z : ((2 * edgeCount G X : ℕ) : ℤ) ≤ ((j.choose 2 + σj : ℕ) : ℤ) := by
            exact_mod_cast hX1
          have hX2z : ((j.choose 2 : ℕ) : ℤ) ≤ ((2 * edgeCount G X + σj : ℕ) : ℤ) := by
            exact_mod_cast hX2
          have hE1z : ((2 * G.edgeFinset.card : ℕ) : ℤ) ≤ ((n.choose 2 + σn : ℕ) : ℤ) := by
            exact_mod_cast hE1
          have hE2z : ((n.choose 2 : ℕ) : ℤ) ≤ ((2 * G.edgeFinset.card + σn : ℕ) : ℤ) := by
            exact_mod_cast hE2
          have hconst : (((n * (n - 1) : ℕ) : ℤ)) * ((j.choose 2 : ℕ) : ℤ)
              = ((j * (j - 1) : ℕ) : ℤ) * ((n.choose 2 : ℕ) : ℤ) := by
            have h1 : (2 * (n.choose 2) : ℕ) = n * (n - 1) := Nat.two_mul_choose_two n
            have h2 : (2 * (j.choose 2) : ℕ) = j * (j - 1) := Nat.two_mul_choose_two j
            have h1' : (2 : ℤ) * ((n.choose 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
              norm_cast
            have h2' : (2 : ℤ) * ((j.choose 2 : ℕ) : ℤ) = ((j * (j - 1) : ℕ) : ℤ) := by
              norm_cast
            calc (((n * (n - 1) : ℕ) : ℤ)) * ((j.choose 2 : ℕ) : ℤ)
                = (2 * ((n.choose 2 : ℕ) : ℤ)) * ((j.choose 2 : ℕ) : ℤ) := by rw [← h1']
              _ = (2 * ((j.choose 2 : ℕ) : ℤ)) * ((n.choose 2 : ℕ) : ℤ) := by ring
              _ = ((j * (j - 1) : ℕ) : ℤ) * ((n.choose 2 : ℕ) : ℤ) := by rw [h2']
          have hkey : 2 * ((((n * (n - 1) : ℕ) : ℤ)) * (edgeCount G X : ℤ)
                - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))
              = (((n * (n - 1) : ℕ) : ℤ)) * (2 * (edgeCount G X : ℤ) - (j.choose 2 : ℕ) : ℤ)
                - ((j * (j - 1) : ℕ) : ℤ) * (2 * (G.edgeFinset.card : ℤ) - (n.choose 2 : ℕ) : ℤ) := by
            linear_combination hconst
          have hlo : -((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
                + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))
              ≤ 2 * ((((n * (n - 1) : ℕ) : ℤ)) * (edgeCount G X : ℤ)
                - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)) := by
            nlinarith [hkey, hX1z, hX2z, hE1z, hE2z]
          have hhi : 2 * ((((n * (n - 1) : ℕ) : ℤ)) * (edgeCount G X : ℤ)
                - ((j * (j - 1) : ℕ) : ℤ) * (G.edgeFinset.card : ℤ))
              ≤ (((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
                + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ) := by
            nlinarith [hkey, hX1z, hX2z, hE1z, hE2z]
          have hsq := sq_le_sq' hlo hhi
          nlinarith [hsq]
      _ = ((n.choose j : ℕ) : ℤ) * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
          + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
        rw [Finset.sum_const (M := ℤ) (s := subsets n j)
          (b := ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2), card_subsets]
        push_cast
        ring
  calc 4 * ((j * (j - 1) : ℕ) : ℤ) * Q G j
      = ((j * (j - 1) : ℕ) : ℤ) * (4 * Q G j) := by ring
    _ ≤ ((j * (j - 1) : ℕ) : ℤ)
        * (((n.choose j : ℕ) : ℤ) * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2) :=
      mul_le_mul_of_nonneg_left hsum hJ2
    _ = (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
        * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
            + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by
      calc ((j * (j - 1) : ℕ) : ℤ)
            * (((n.choose j : ℕ) : ℤ) * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
                + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2)
          = (((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ))
              * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
                + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by ring
        _ = (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
              * ((((n * (n - 1) : ℕ) : ℤ)) * ((σj : ℕ) : ℤ)
                + ((j * (j - 1) : ℕ) : ℤ) * ((σn : ℕ) : ℤ))^2 := by rw [hC2]

/-- The variance is nonnegative. -/
theorem Q_nonneg (G : SimpleGraph (Fin n)) (j : ℕ) : 0 ≤ Q G j := by
  unfold Q
  positivity

/-- The algebraic core of `Q_identity_thm`: once the three binomial relations are used, the identity is
a polynomial identity in `n`, `j`, `E` and `T` (here `E ^ 2 - E - T` is the number of ordered pairs
of disjoint edges). -/
theorem Q_identity_core (nZ jZ E T C C2 C3 C4 : ℤ)
    (hC2z : nZ * (nZ - 1) * C2 = C * (jZ * (jZ - 1)))
    (hC3z : nZ * (nZ - 1) * (nZ - 2) * C3 = C * (jZ * (jZ - 1)) * (jZ - 2))
    (hC4z : nZ * (nZ - 1) * (nZ - 2) * (nZ - 3) * C4 = C * (jZ * (jZ - 1)) * (jZ - 2) * (jZ - 3)) :
    (nZ - 2) * (nZ - 3)
        * ((nZ * (nZ - 1)) ^ 2 * (E * C2 + T * C3 + (E ^ 2 - E - T) * C4)
          - 2 * (nZ * (nZ - 1) * (jZ * (jZ - 1)) * E * (E * C2))
          + (jZ * (jZ - 1)) ^ 2 * E ^ 2 * C)
      = nZ * (nZ - 1) * C2 * (nZ - jZ) * (nZ - jZ - 1) * E * (nZ * (nZ - 1) - 2 * E)
        + C * (jZ * (jZ - 1)) * (jZ - 2) * (nZ - jZ) * (nZ - 1)
            * (nZ * T + 2 * nZ * E - 4 * E ^ 2) := by
  linear_combination
    ((nZ - 2) * (nZ - 3) * E * (nZ * (nZ - 1) - 2 * (jZ * (jZ - 1)) * E)
        - (nZ - jZ) * (nZ - jZ - 1) * E * (nZ * (nZ - 1) - 2 * E)) * hC2z
      + ((nZ - 3) * (nZ * (nZ - 1)) * T) * hC3z
      + ((nZ * (nZ - 1)) * (E ^ 2 - E - T)) * hC4z

/-- The exact identity behind the lower bound: `(n-2)(n-3)` times the variance of the edge counts
of the `j`-subsets is the fluctuation `E (N2 - 2E)` of the edge count of `G` itself, plus the
degree term `n·T + 2nE - 4E²` of `cauchy_degrees_thm`. -/
theorem Q_identity_thm (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) (hjn : j + 1 ≤ n) :
    (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j
      = (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
        + ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * (((j - 2 : ℕ) : ℤ))
            * (((n - j : ℕ) : ℤ)) * (((n - 1 : ℕ) : ℤ))
            * (((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
                + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
                - 4 * (G.edgeFinset.card : ℤ) ^ 2) := by
  have hQ := Q_eq G j
  have hS1 := sum_edgeCount_cast G j (by omega)
  have hS2 := sum_edgeCount_sq_cast G j hj
  have hA : ((adjacentPairs G).card : ℤ)
      = ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ) := by
    exact_mod_cast adjacentPairs_card G
  have hD : ((G.edgeFinset.offDiag.card - (adjacentPairs G).card : ℕ) : ℤ)
      = (G.edgeFinset.card : ℤ) ^ 2 - (G.edgeFinset.card : ℤ)
        - ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ) := by
    have h := Finset.offDiag_card G.edgeFinset
    have hsub : (adjacentPairs G).card ≤ G.edgeFinset.offDiag.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hle : G.edgeFinset.card ≤ G.edgeFinset.card * G.edgeFinset.card := by
      rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | h0
      · simp [h0]
      · exact Nat.le_mul_of_pos_right _ h0
    rw [Nat.cast_sub hsub, h, Nat.cast_sub hle, hA]
    push_cast
    ring
  rw [hA, hD] at hS2
  rw [hQ, hS1, hS2]
  -- the truncated subtractions, as integer subtractions
  have cn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have cn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have cn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have cnj : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
  have cnj1 : ((n - j - 1 : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) - 1 := by omega
  have cj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  have cj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
  have cj3 : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
  have cN2 : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    simp only [Nat.cast_mul, cn1]
  have cJ2 : ((j * (j - 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
    simp only [Nat.cast_mul, cj1]
  -- the three binomial relations, as integers
  have h2 : (((n.choose j * (j * (j - 1) : ℕ) : ℕ) : ℤ))
      = (((n * (n - 1) * (n - 2).choose (j - 2) : ℕ) : ℤ)) := by
    exact_mod_cast choose_two_mul n j (by omega)
  have h3 : (((n.choose j * (j * (j - 1) * (j - 2) : ℕ) : ℕ) : ℤ))
      = (((n * (n - 1) * (n - 2) * (n - 3).choose (j - 3) : ℕ) : ℤ)) := by
    exact_mod_cast choose_three_mul n j (by omega)
  have h4 : (((n.choose j * (j * (j - 1) * (j - 2) * (j - 3) : ℕ) : ℕ) : ℤ))
      = (((n * (n - 1) * (n - 2) * (n - 3) * (n - 4).choose (j - 4) : ℕ) : ℤ)) := by
    exact_mod_cast choose_four_mul n j hj
  simp only [Nat.cast_mul, cn1, cn2, cn3, cj1, cj2, cj3] at h2 h3 h4
  have hC2z : (n : ℤ) * ((n : ℤ) - 1) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
      = ((n.choose j : ℕ) : ℤ) * ((j : ℤ) * ((j : ℤ) - 1)) := h2.symm
  have hC3z : (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (((n - 3).choose (j - 3) : ℕ) : ℤ)
      = ((n.choose j : ℕ) : ℤ) * ((j : ℤ) * ((j : ℤ) - 1)) * ((j : ℤ) - 2) := by
    linear_combination -h3
  have hC4z : (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)
      * (((n - 4).choose (j - 4) : ℕ) : ℤ)
      = ((n.choose j : ℕ) : ℤ) * ((j : ℤ) * ((j : ℤ) - 1)) * ((j : ℤ) - 2) * ((j : ℤ) - 3) := by
    linear_combination -h4
  rw [cN2, cJ2, cn1, cn2, cn3, cnj, cnj1, cj2]
  linear_combination Q_identity_core (n : ℤ) (j : ℤ) (G.edgeFinset.card : ℤ)
    ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ) ((n.choose j : ℕ) : ℤ)
    (((n - 2).choose (j - 2) : ℕ) : ℤ) (((n - 3).choose (j - 3) : ℕ) : ℤ)
    (((n - 4).choose (j - 4) : ℕ) : ℤ) hC2z hC3z hC4z

/-- The lower bound on `Q`: the variance of the edge counts of the `j`-subsets is at least the
fluctuation of the edge count of `G` itself.  Valid for every `j ≥ 4`; for `j + 1 ≥ n` the smaller side
vanishes (it carries the factor `n − j − 1`). -/
theorem Q_lower_thm (G : SimpleGraph (Fin n)) (j : ℕ) (hj : 4 ≤ j) :
    (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
        * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
        * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
      ≤ (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j := by
  rcases Nat.lt_or_ge j n with hlt | hge
  · have hid := Q_identity_thm G j hj (by omega)
    have hX : (0 : ℤ) ≤ ((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
        + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ) - 4 * (G.edgeFinset.card : ℤ) ^ 2 := by
      linarith [cauchy_degrees_thm G]
    have hf : (0 : ℤ) ≤ ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * ((j - 2 : ℕ) : ℤ)
        * ((n - j : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) := by positivity
    have ht2 : (0 : ℤ) ≤ ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * ((j - 2 : ℕ) : ℤ)
        * ((n - j : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ)
        * (((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
            + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ) - 4 * (G.edgeFinset.card : ℤ) ^ 2) :=
      mul_nonneg hf hX
    calc (((n * (n - 1) : ℕ) : ℤ)) * (((n - 2).choose (j - 2) : ℕ) : ℤ)
          * (((n - j : ℕ) : ℤ)) * (((n - j - 1 : ℕ) : ℤ))
          * (G.edgeFinset.card : ℤ) * (((n * (n - 1) : ℕ) : ℤ) - 2 * (G.edgeFinset.card : ℤ))
        = (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j
            - ((n.choose j : ℕ) : ℤ) * ((j * (j - 1) : ℕ) : ℤ) * ((j - 2 : ℕ) : ℤ)
                * ((n - j : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ)
                * (((n : ℕ) : ℤ) * ((∑ v : Fin n, G.degree v * (G.degree v - 1) : ℕ) : ℤ)
                    + 2 * ((n : ℕ) : ℤ) * (G.edgeFinset.card : ℤ)
                    - 4 * (G.edgeFinset.card : ℤ) ^ 2) := by
          rw [hid]
          ring
      _ ≤ (((n - 2 : ℕ) : ℤ)) * (((n - 3 : ℕ) : ℤ)) * Q G j := by linarith
  · have h0 : ((n - j : ℕ) : ℤ) = 0 := by omega
    simp only [h0, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Q_nonneg G j)

end Erdos563Struct

end
