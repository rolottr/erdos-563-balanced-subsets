module

public import Erdos563.Propagation

/-!
# Lower bounds for `F(n, α)` from Ramsey theory (Erdős #563)

* `es_aux`: the Erdős–Szekeres bound.  Every graph on `(k + l - 2).choose (k - 1)` vertices has
  a clique of `k` vertices or an independent set of `l` vertices.
* `exists_mono_clique`: every 2-colouring of `K_n` with `(2k - 2).choose (k - 1) ≤ n` has a
  monochromatic `k`-clique, which is not balanced for `α ≥ 0`.
* `F_gt_log`: `log n / log 4 < F n α` for every `1 ≤ n` and `0 ≤ α`.  This
  is the classical lower bound `c log n ≤ F(n, α)` with the explicit constant `c = 1 / log 4`.
* `hasBalancedSubsets_zero_iff`: for `α = 0` the condition says that no set of `m` vertices is
  a clique or an independent set; so `F(n, 0)` is the inverse of the diagonal Ramsey number.
-/

@[expose] public section

open scoped Classical

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-- Erdős–Szekeres: every graph on `(k + l - 2).choose (k - 1)` vertices has a `k`-clique or an
independent `l`-set.  Strong induction on `k + l`; the vertex type changes in the recursive
calls, so it is quantified inside. -/
theorem es_aux_thm : ∀ N k l : ℕ, k + l = N → ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V), 1 ≤ k → 1 ≤ l → (k + l - 2).choose (k - 1) ≤ Fintype.card V →
    ∃ X : Finset V, (X.card = k ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∨
      (X.card = l ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro k l hkl V _ _ G hk hl hN
    have hpos : 0 < Fintype.card V := by
      have h1 : 0 < (k + l - 2).choose (k - 1) := Nat.choose_pos (by omega)
      exact lt_of_lt_of_le h1 hN
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
    by_cases hk2 : 2 ≤ k
    · by_cases hl2 : 2 ≤ l
      · -- main step: split the neighbours of `v`
        set A : Finset V := Finset.univ.filter (fun w => G.Adj v w) with hA
        set B : Finset V := Finset.univ.filter (fun w => ¬ G.Adj v w ∧ w ≠ v) with hB
        have hA' : ∀ w : V, w ∈ A ↔ G.Adj v w := by
          intro w
          simp [hA]
        have hB' : ∀ w : V, w ∈ B ↔ (¬ G.Adj v w ∧ w ≠ v) := by
          intro w
          simp [hB]
        have hvA : v ∉ A := by
          rw [hA']
          exact G.irrefl
        have hvB : v ∉ B := by
          rw [hB']
          exact fun h => h.2 rfl
        have h1 : A ∪ B = Finset.univ.erase v := by
          ext w
          rw [Finset.mem_union, Finset.mem_erase]
          simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro (hadj | ⟨_, hne⟩)
            · exact (G.ne_of_adj hadj).symm
            · exact hne
          · intro hne
            by_cases hadj : G.Adj v w
            · exact Or.inl hadj
            · exact Or.inr ⟨hadj, hne⟩
        have h2 : Disjoint A B := by
          rw [Finset.disjoint_right]
          intro w hw1 hw2
          have key : ∀ w : V, w ∈ B → w ∉ A := by
            intro w hwB hwA
            exact ((hB' w).mp hwB).1 ((hA' w).mp hwA)
          exact key w hw1 hw2
        have hcard : A.card + B.card = Fintype.card V - 1 := by
          calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint h2).symm
            _ = (Finset.univ.erase v).card := by rw [h1]
            _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ v)
        have hp := Nat.choose_succ_succ' (k + l - 3) (k - 2)
        rw [show (k + l - 3 + 1 : ℕ) = k + l - 2 from by omega,
          show (k - 2 + 1 : ℕ) = k - 1 from by omega] at hp
        rcases (show (k + l - 3).choose (k - 2) ≤ A.card ∨ (k + l - 3).choose (k - 1) ≤ B.card by
            omega) with hA_le | hB_le
        · -- many neighbours: a (k-1)-clique among them, or an independent l-set
          obtain ⟨X', hX'⟩ := ih (k - 1 + l) (by omega) (k - 1) l rfl (↥(A : Set V))
            (G.induce (A : Set V)) (by omega) hl
            (by have e1 : (k - 1 + l - 2 : ℕ) = k + l - 3 := by omega
                have e2 : (k - 1 - 1 : ℕ) = k - 2 := by omega
                rw [e1, e2]
                simpa using hA_le)
          have hmemA : ∀ x : ↥(A : Set V), (↑x : V) ∈ A := fun x => x.2
          rcases hX' with ⟨hc, hcl⟩ | ⟨hc, hind⟩
          · have hvX : v ∉ X'.map (Function.Embedding.subtype _) := by
              intro hvX
              obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp hvX
              have hvA' : v ∈ A := by rw [← hxr]; exact hmemA x
              exact hvA hvA'
            refine ⟨insert v (X'.map (Function.Embedding.subtype _)), Or.inl ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem hvX, Finset.card_map, hc]
              have hk1 : 1 ≤ k := by omega
              omega
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with hav | haX
              · rcases Finset.mem_insert.mp hb with hbv | hbX
                · exact absurd (hav.trans hbv.symm) hab
                · obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hbX
                  have hadj : G.Adj v ↑y := (hA' ↑y).mp (hmemA y)
                  rw [← hyr, hav]
                  exact hadj
              · obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp haX
                rcases Finset.mem_insert.mp hb with hbv | hbX
                · have hadj : G.Adj v ↑x := (hA' ↑x).mp (hmemA x)
                  rw [← hxr, hbv]
                  exact (G.adj_comm ↑x v).mpr hadj
                · obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hbX
                  rw [← hxr, ← hyr]
                  have hxy : x ≠ y := by
                    intro h
                    apply hab
                    rw [← hxr, ← hyr, h]
                  exact SimpleGraph.induce_adj.mp (hcl x hx y hy hxy)
          · refine ⟨X'.map (Function.Embedding.subtype _), Or.inr ⟨by
              rw [Finset.card_map]; exact hc, ?_⟩⟩
            intro a ha b hb hab
            obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp ha
            obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hb
            rw [← hxr, ← hyr]
            have hxy : x ≠ y := by
              intro h
              apply hab
              rw [← hxr, ← hyr, h]
            exact fun hadj => hind x hx y hy hxy (SimpleGraph.induce_adj.mpr hadj)
        · -- many non-neighbours: a k-clique, or an independent (l-1)-set among them
          obtain ⟨X', hX'⟩ := ih (k + (l - 1)) (by omega) k (l - 1) rfl (↥(B : Set V))
            (G.induce (B : Set V)) hk (by omega)
            (by rw [show (k + (l - 1) - 2 : ℕ) = k + l - 3 from by omega]
                simpa using hB_le)
          have hmemB : ∀ x : ↥(B : Set V), (↑x : V) ∈ B := fun x => x.2
          rcases hX' with ⟨hc, hcl⟩ | ⟨hc, hind⟩
          · refine ⟨X'.map (Function.Embedding.subtype _), Or.inl ⟨by
              rw [Finset.card_map]; exact hc, ?_⟩⟩
            intro a ha b hb hab
            obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp ha
            obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hb
            rw [← hxr, ← hyr]
            have hxy : x ≠ y := by
              intro h
              apply hab
              rw [← hxr, ← hyr, h]
            exact SimpleGraph.induce_adj.mp (hcl x hx y hy hxy)
          · have hvX : v ∉ X'.map (Function.Embedding.subtype _) := by
              intro hvX
              obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp hvX
              have hvB' : v ∈ B := by rw [← hxr]; exact hmemB x
              exact hvB hvB'
            refine ⟨insert v (X'.map (Function.Embedding.subtype _)), Or.inr ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem hvX, Finset.card_map, hc]
              have hl1 : 1 ≤ l := by omega
              omega
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with hav | haX
              · rcases Finset.mem_insert.mp hb with hbv | hbX
                · exact absurd (hav.trans hbv.symm) hab
                · obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hbX
                  have hnadj : ¬ G.Adj v ↑y := ((hB' ↑y).mp (hmemB y)).1
                  rw [← hyr, hav]
                  exact hnadj
              · obtain ⟨x, hx, hxr⟩ := Finset.mem_map.mp haX
                rcases Finset.mem_insert.mp hb with hbv | hbX
                · have hnadj : ¬ G.Adj v ↑x := ((hB' ↑x).mp (hmemB x)).1
                  rw [← hxr, hbv]
                  exact fun hadj' => hnadj (G.adj_comm ↑x v |>.mp hadj')
                · obtain ⟨y, hy, hyr⟩ := Finset.mem_map.mp hbX
                  rw [← hxr, ← hyr]
                  have hxy : x ≠ y := by
                    intro h
                    apply hab
                    rw [← hxr, ← hyr, h]
                  exact fun hadj => hind x hx y hy hxy (SimpleGraph.induce_adj.mpr hadj)
      · -- l = 1: a single vertex is an independent set
        have hl1 : l = 1 := by omega
        subst hl1
        exact ⟨{v}, Or.inr ⟨Finset.card_singleton v, by
          intro a ha b hb hab
          exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab⟩⟩
    · -- k = 1: a single vertex is a clique
      have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨{v}, Or.inl ⟨Finset.card_singleton v, by
        intro a ha b hb hab
        exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab⟩⟩

/-- Every 2-colouring of `K_n` with `(2k - 2).choose (k - 1) ≤ n` has a monochromatic
`k`-clique. -/
theorem exists_mono_clique (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 2 ≤ k)
    (hn : (2 * k - 2).choose (k - 1) ≤ n) :
    ∃ X : Finset (Fin n), X.card = k ∧
      ((∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∨ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b)) := by
  obtain ⟨X, h⟩ := es_aux_thm (k + k) k k rfl (Fin n) G (by omega) (by omega)
    (by rw [Fintype.card_fin, show (k + k - 2 : ℕ) = 2 * k - 2 from by omega]; exact hn)
  rcases h with ⟨hc, h1⟩ | ⟨hc, h2⟩
  · exact ⟨X, hc, Or.inl h1⟩
  · exact ⟨X, hc, Or.inr h2⟩

/-- A balanced colouring for `α ≥ 0` has no monochromatic clique of size `m ≥ 2`. -/
theorem not_hasBalancedSubsets_of_mono_clique (G : SimpleGraph (Fin n)) {m : ℕ} (hm : 2 ≤ m)
    (hn : (2 * m - 2).choose (m - 1) ≤ n) (hα : 0 ≤ α) : ¬ HasBalancedSubsets n m α G := by
  intro hG
  obtain ⟨X, hXc, hX⟩ := exists_mono_clique G hm hn
  rw [hasBalancedSubsets_iff] at hG
  exact not_balancedCard_of_mono_clique hα (by rw [hXc]; exact hm) hX (hG X (le_of_eq hXc.symm))

/-- `F n α ≥ 4` for `6 ≤ n` and `0 ≤ α`: every 2-colouring of `K_6` has a monochromatic
triangle, which is not balanced. -/
theorem four_le_F_ramsey_thm (hn : 6 ≤ n) (hα : 0 ≤ α) : 4 ≤ F n α := by
  have h : 3 < F n α := by
    rw [F_lt_iff]
    intro G hG
    exact not_hasBalancedSubsets_of_mono_clique G (m := 3) (by norm_num) hn hα hG
  omega

/-- Lower bound on the Ramsey side: a balanced colouring for `α ≥ 0` has fewer than
`(2m - 2).choose (m - 1)` vertices. -/
theorem card_lt_choose_of_hasBalancedSubsets (G : SimpleGraph (Fin n)) {m : ℕ} (hm : 2 ≤ m)
    (_hmn : m ≤ n) (hα : 0 ≤ α) (hG : HasBalancedSubsets n m α G) :
    n < (2 * m - 2).choose (m - 1) := by
  by_contra hcon
  exact not_hasBalancedSubsets_of_mono_clique G hm (not_lt.mp hcon) hα hG

/-- Explicit lower bound: `n < 4 ^ (m - 1)`. -/
theorem card_lt_pow_of_hasBalancedSubsets_thm (G : SimpleGraph (Fin n)) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hα : 0 ≤ α) (hG : HasBalancedSubsets n m α G) : n < 4 ^ (m - 1) := by
  calc n < (2 * m - 2).choose (m - 1) := card_lt_choose_of_hasBalancedSubsets G hm hmn hα hG
    _ ≤ 2 ^ (2 * m - 2) := Nat.choose_le_two_pow _ _
    _ = 4 ^ (m - 1) := by
      rw [show (2 * m - 2 : ℕ) = 2 * (m - 1) from by omega, pow_mul]
      norm_num

/-- The classical lower bound with an explicit constant: `log n / log 4 < F n α` for `1 ≤ n`
and `0 ≤ α`. -/
theorem F_gt_log_thm (hn : 1 ≤ n) (hα : 0 ≤ α) : Real.log n / Real.log 4 < (F n α : ℝ) := by
  obtain ⟨G, hG⟩ := F_spec (n := n) (α := α)
  have hm2 : 2 ≤ F n α := two_le_F_thm hn
  have h1 : (1 : ℝ) < Real.log 4 := log_four_gt_one
  by_cases hmn : F n α ≤ n
  · have h2 : n < 4 ^ (F n α - 1) := card_lt_pow_of_hasBalancedSubsets_thm G hm2 hmn hα hG
    have h3 : Real.log n < Real.log (4 ^ (F n α - 1)) := by
      exact (Real.log_lt_log_iff (by exact_mod_cast hn) (by positivity)).mpr (by exact_mod_cast h2)
    rw [Real.log_pow] at h3
    rw [div_lt_iff₀ (lt_trans zero_lt_one h1)]
    have h4 : ((F n α - 1 : ℕ) : ℝ) ≤ (F n α : ℝ) := by
      exact_mod_cast Nat.sub_le (F n α) 1
    calc Real.log n < ((F n α - 1 : ℕ) : ℝ) * Real.log 4 := h3
      _ ≤ (F n α : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_right h4 (by linarith)
  · have hm3 : n + 1 ≤ F n α := by
      have hle := F_le_succ_thm (n := n) (α := α)
      omega
    have hlog : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hn)
    rw [div_lt_iff₀ (lt_trans zero_lt_one h1)]
    have h5 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h7 : ((n + 1 : ℕ) : ℝ) * Real.log 4 ≤ ((F n α : ℕ) : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm3) (by linarith)
    have h8 : ((n + 1 : ℕ) : ℝ) * 1 < ((n + 1 : ℕ) : ℝ) * Real.log 4 :=
      mul_lt_mul_of_pos_left h1 (by push_cast; linarith)
    push_cast at h7 h8
    linarith

/-! ### The case `α = 0` and Ramsey numbers -/

theorem edgeCount_pos_of_adj {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ X) (hb : b ∈ X) (hadj : G.Adj a b) : 0 < edgeCount G X := by
  classical
  rw [edgeCount_eq_card]
  refine Finset.card_pos.mpr ⟨s(a, b), ?_⟩
  simp only [Finset.mem_filter]
  exact ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj), by
    simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]⟩

theorem edgeCount_top (_G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    edgeCount (⊤ : SimpleGraph (Fin n)) X = X.card.choose 2 :=
  edgeCount_eq_choose_two_of_clique (fun a _ b _ hab => (SimpleGraph.top_adj a b).mpr hab)

theorem edgeCount_lt_choose_two_of_not_clique {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    edgeCount G X < X.card.choose 2 := by
  classical
  refine lt_of_lt_of_le ?_ (le_of_eq (edgeCount_top G X))
  rw [edgeCount_eq_card, edgeCount_eq_card]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff.mpr ⟨s(a, b), ?_, ?_⟩
  · simp only [Finset.mem_filter]
    exact fun h => hnadj ((SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp h.1))
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_filter] at he ⊢
    rcases he with rfl | ⟨h1, h2⟩
    · refine ⟨SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_edgeSet (⊤ : SimpleGraph (Fin n))).mpr
          ((SimpleGraph.top_adj a b).mpr hab)), ?_⟩
      simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]
    · induction e using Sym2.ind with
      | _ x y =>
        exact ⟨SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.mem_edgeSet (⊤ : SimpleGraph (Fin n))).mpr
            ((SimpleGraph.top_adj x y).mpr (G.ne_of_adj
              ((SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp h1))))), h2⟩

/-- For `α = 0` the condition on a set `X` says: `X` is neither a clique nor an independent set. -/
theorem balancedCard_zero_iff (G : SimpleGraph (Fin n)) {X : Finset (Fin n)} :
    BalancedCard 0 G X ↔ (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ G.Adj a b) ∧
      ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) := by
  rw [BalancedCard]
  simp only [zero_mul, sub_zero, one_mul, Nat.cast_lt, Nat.cast_pos]
  constructor
  · rintro ⟨hpos, hlt⟩
    constructor
    · by_contra hcon
      push Not at hcon
      rw [edgeCount_eq_zero_of_anti hcon] at hpos
      exact absurd hpos (Nat.not_succ_le_zero 0)
    · intro hcl
      rw [edgeCount_eq_choose_two_of_clique hcl] at hlt
      exact absurd hlt (lt_irrefl _)
  · rintro ⟨⟨a, ha, b, hb, hab, hadj⟩, hcl⟩
    push Not at hcl
    obtain ⟨c, hc, d, hd, hcd, hnadj⟩ := hcl
    exact ⟨edgeCount_pos_of_adj ha hb hadj, edgeCount_lt_choose_two_of_not_clique hc hd hcd hnadj⟩

/-- `F(n, 0)` is the least `m` such that some colouring of `K_n` has no monochromatic `m`-clique
(no `m`-clique in either colour). -/
theorem hasBalancedSubsets_zero_iff_thm {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n m 0 G ↔ ∀ X : Finset (Fin n), X.card = m →
      ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∧ ¬ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b) := by
  rw [hasBalancedSubsets_iff_card_eq_thm hm G]
  constructor
  · intro h X hX
    obtain ⟨h1, h2⟩ := (balancedCard_zero_iff G).mp (h X hX)
    refine ⟨h2, ?_⟩
    intro hind
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := h1
    exact hind a ha b hb hab hadj
  · intro h X hX
    obtain ⟨h1, h2⟩ := h X hX
    rw [balancedCard_zero_iff G]
    refine ⟨?_, h1⟩
    by_contra hcon
    push Not at hcon
    exact h2 hcon

end Erdos563Struct

end
