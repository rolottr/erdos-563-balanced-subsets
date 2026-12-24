module

public import Erdos563.Table

/-!
# The last bracketed cell of the table: `F(8, α) = 7` on `[2/5, 7/15)` (Erdős #563)

On `[2/5, 7/15)` the window of a set of `6` vertices is `{7, 8}`: `α * binom 6 2 ≥ 6` and `(1 - α) * binom 6 2 > 8`.
A colouring witnessing `F(8, α) ≤ 6` would have `7` or `8` red edges in every set of `6` vertices, and no
graph on `8` vertices does (`no_six_set_window_eight_thm`).  Hence `7 ≤ F 8 α` there, and with the colouring
of `F_eight_le_seven` the cell is `F(8, α) = 7` (`F_eight_seven_of_two_fifths_thm`); for every `α ≥ 2/5` the
lower bound `7 ≤ F 8 α` holds (`seven_le_F_eight_thm`), and the table of thirty cells is exact
(`erdos_563_exact_small_values_complete_thm`).

The proof of `no_six_set_window_eight_thm` is a short argument on degrees:

* the window `[7, 8]` of size `6` propagates to `[10, 11]` at size `7` and to `[14, 14]` at size `8`;
* deleting a vertex `v` removes `d(v)` edges (`edgeCount_eq_erase_add_nbrCount`), so the whole graph has
  `14` edges and every `7`-set has `10` or `11`: every degree is `3` or `4`; the handshake identity
  (`sum_nbrCount_eq_two_mul`) gives four vertices `A` of degree `4` and four vertices `B` of degree `3`;
* for two vertices `u ≠ v` the `6`-set without them has `14 - d(u) - d(v) + [uv]` edges
  (`edgeCount_erase_pair`), which must be `7` or `8`: two vertices of `A` are adjacent and two vertices of
  `B` are not;
* so every neighbour of a vertex of `B` lies in `A` (it has `3` neighbours in `A`), `A` is a clique with
  `6` edges, and a set of `6` vertices made of `A` and two vertices of `B` has at least `6 + 3 + 3` edges
  (`edgeCount_union_ge`): more than `8`.

The exhaustive computations of the two submissions of 21 December 2026 found the value; the hand proof of
one of them counts the edges between `A` and `B` twice.  The step here is different.
-/

@[expose] public section

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-! ### Neighbours and edge counts -/

section Neighbours

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The number of neighbours of `v` inside the vertex set `X`. -/
def nbrCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (X.filter fun u => G.Adj v u).card

theorem toFinset_pair_subset {a b : Fin n} {X : Finset (Fin n)} (ha : a ∈ X) (hb : b ∈ X) :
    (s(a, b) : Sym2 (Fin n)).toFinset ⊆ X := by
  intro x hx
  rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem mem_toFinset_pair_left (a b : Fin n) : a ∈ (s(a, b) : Sym2 (Fin n)).toFinset :=
  Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))

theorem mem_toFinset_pair_right (a b : Fin n) : b ∈ (s(a, b) : Sym2 (Fin n)).toFinset :=
  Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl))

/-- Deleting `v` from `X` removes exactly the edges from `v` to the other vertices of `X`. -/
theorem edgeCount_eq_erase_add_nbrCount {X : Finset (Fin n)} {v : Fin n} (hv : v ∈ X) :
    edgeCount G X = edgeCount G (X.erase v) + nbrCount G X v := by
  classical
  have hsub : G.edgeFinset.filter (fun e : Sym2 (Fin n) => e.toFinset ⊆ X.erase v) ⊆
      G.edgeFinset.filter (fun e : Sym2 (Fin n) => e.toFinset ⊆ X) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
      Finset.Subset.trans (Finset.mem_filter.mp he).2 (Finset.erase_subset v X)⟩
  have hbij : (X.filter fun u => G.Adj v u).card =
      (G.edgeFinset.filter (fun e : Sym2 (Fin n) => e.toFinset ⊆ X) \
        G.edgeFinset.filter (fun e : Sym2 (Fin n) => e.toFinset ⊆ X.erase v)).card := by
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v u := (Finset.mem_filter.mp hu).2
      have he : (s(v, u) : Sym2 (Fin n)) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hadj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr he, toFinset_pair_subset hv (Finset.mem_filter.mp hu).1⟩, ?_⟩
      intro h
      exact (Finset.notMem_erase v X) ((Finset.mem_filter.mp h).2 (mem_toFinset_pair_left v u))
    · intro u₁ h₁ u₂ h₂ h
      have hadj₂ : G.Adj v u₂ := (Finset.mem_filter.mp h₂).2
      have hmem : u₂ ∈ (s(v, u₁) : Sym2 (Fin n)) := by
        rw [h]
        exact Sym2.mem_iff.mpr (Or.inr rfl)
      rcases Sym2.mem_iff.mp hmem with h' | h'
      · exact absurd h'.symm (G.ne_of_adj hadj₂)
      · exact h'.symm
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heE, heX⟩ := Finset.mem_filter.mp he1
      have hnot : ¬ e.toFinset ⊆ X.erase v := fun hsub => he2 (Finset.mem_filter.mpr ⟨heE, hsub⟩)
      obtain ⟨a, ha, hane⟩ := Finset.not_subset.mp hnot
      have haX : a ∈ X := heX ha
      have hav : a = v := by
        by_contra hne
        exact hane (Finset.mem_erase.mpr ⟨hne, haX⟩)
      subst hav
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heE
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp ha) with hvx | hvx
        · exact ⟨y, Finset.mem_filter.mpr ⟨heX (mem_toFinset_pair_right x y), by rw [hvx]; exact hadj⟩,
          by rw [hvx]⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨heX (mem_toFinset_pair_left x y), by rw [hvx]; exact hadj.symm⟩,
          by rw [hvx]; exact Sym2.eq_swap⟩
  rw [edgeCount_eq_card, edgeCount_eq_card]
  unfold nbrCount
  rw [← Finset.card_sdiff_add_card_eq_card hsub, ← hbij, Nat.add_comm]

/-- Handshake on a set of at least two vertices: the numbers of neighbours inside `X` add up to twice the
number of edges inside `X`. -/
theorem sum_nbrCount_eq_two_mul (X : Finset (Fin n)) (hX : 2 ≤ X.card) :
    (∑ v ∈ X, nbrCount G X v) = 2 * edgeCount G X := by
  have hdel := sum_erase_edgeCount G X
  have e2 : (∑ v ∈ X, edgeCount G X) = ∑ v ∈ X, (edgeCount G (X.erase v) + nbrCount G X v) :=
    Finset.sum_congr rfl fun v hv => edgeCount_eq_erase_add_nbrCount G hv
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at e2
  rw [hdel, Nat.sub_mul] at e2
  have hle : 2 * edgeCount G X ≤ X.card * edgeCount G X := Nat.mul_le_mul_right _ hX
  generalize hP : X.card * edgeCount G X = P at e2 hle
  omega

/-- The `6`-set type identity: for two distinct vertices `u, v` of `X`, the edges of `X` are those of
`X \\ {u, v}`, the `d_X(v)` edges at `v`, the `d_X(u)` edges at `u`, except that the edge `uv`, if any, is
counted twice. -/
theorem edgeCount_erase_pair (u v : Fin n) {X : Finset (Fin n)} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    edgeCount G X + (if G.Adj u v then 1 else 0) =
      edgeCount G ((X.erase v).erase u) + nbrCount G X v + nbrCount G X u := by
  have h1 := edgeCount_eq_erase_add_nbrCount G hv
  have h2 := edgeCount_eq_erase_add_nbrCount G (show u ∈ X.erase v from Finset.mem_erase.mpr ⟨huv, hu⟩)
  have h3 : nbrCount G (X.erase v) u + (if G.Adj u v then 1 else 0) = nbrCount G X u := by
    unfold nbrCount
    rw [Finset.filter_erase]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ite_true]
      have hv : v ∈ X.filter (fun w => G.Adj u w) := Finset.mem_filter.mpr ⟨hv, hadj⟩
      rw [Finset.card_erase_of_mem hv]
      exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨v, hv⟩)
    · simp only [hadj, ite_false]
      simp [hadj]
  omega

/-- Adding to `X` vertices outside `X` adds at least their edges into `X`. -/
theorem edgeCount_union_ge (X : Finset (Fin n)) : ∀ Y : Finset (Fin n), (∀ y ∈ Y, y ∉ X) →
    edgeCount G X + ∑ y ∈ Y, nbrCount G X y ≤ edgeCount G (X ∪ Y) := by
  intro Y
  induction Y using Finset.induction_on with
  | empty => intro _; simp
  | insert y Y hy ih =>
    intro hY
    have hyX : y ∉ X := hY y (Finset.mem_insert_self y Y)
    have hnot : y ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hyX (fun h' => hy h')
    rw [Finset.union_insert, Finset.sum_insert hy]
    have hstep : edgeCount G (insert y (X ∪ Y)) = edgeCount G (X ∪ Y) + nbrCount G (insert y (X ∪ Y)) y := by
      have h := edgeCount_eq_erase_add_nbrCount G (X := insert y (X ∪ Y)) (v := y) (Finset.mem_insert_self y _)
      rwa [Finset.erase_insert hnot] at h
    have hmono : nbrCount G X y ≤ nbrCount G (insert y (X ∪ Y)) y := by
      unfold nbrCount
      refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
      exact Finset.Subset.trans (Finset.subset_union_left (s₂ := Y)) (Finset.subset_insert y _)
    have hih := ih fun z hz => hY z (Finset.mem_insert_of_mem hz)
    omega

end Neighbours

/-! ### No graph on eight vertices has `7` or `8` edges in every `6`-set -/

/-- No graph on `Fin 8` has `7` or `8` edges in every set of `6` vertices. -/
theorem no_six_set_window_eight_thm : ∀ G : SimpleGraph (Fin 8),
    ¬ (∀ X : Finset (Fin 8), X.card = 6 → 7 ≤ edgeCount G X ∧ edgeCount G X ≤ 8) := by
  intro G h6
  classical
  have eL1 : winLo 6 7 1 = 10 := by decide
  have eL2 : winLo 6 7 2 = 14 := by decide
  have eU1 : winHi 6 8 1 = 11 := by decide
  have eU2 : winHi 6 8 2 = 14 := by decide
  have hprop := edgeCount_in_propagated_window_thm 6 7 8 (by norm_num) G (by norm_num) h6
  have h8 : edgeCount G (Finset.univ : Finset (Fin 8)) = 14 := by
    have h := hprop 2 (by norm_num) Finset.univ (by simp)
    rw [eL2, eU2] at h
    obtain ⟨h1, h2⟩ := h
    omega
  have h7 : ∀ v : Fin 8, 10 ≤ edgeCount G ((Finset.univ : Finset (Fin 8)).erase v) ∧
      edgeCount G ((Finset.univ : Finset (Fin 8)).erase v) ≤ 11 := by
    intro v
    have h := hprop 1 (by norm_num) ((Finset.univ : Finset (Fin 8)).erase v) (by simp)
    rw [eL1, eU1] at h
    exact h
  obtain ⟨d, hd⟩ : ∃ d : Fin 8 → ℕ, ∀ v : Fin 8, d v = nbrCount G (Finset.univ : Finset (Fin 8)) v :=
    ⟨fun v => nbrCount G (Finset.univ : Finset (Fin 8)) v, fun _ => rfl⟩
  -- every degree is 3 or 4
  have hdv : ∀ v : Fin 8, d v = 3 ∨ d v = 4 := by
    intro v
    have hdel := edgeCount_eq_erase_add_nbrCount G (X := (Finset.univ : Finset (Fin 8))) (v := v)
      (Finset.mem_univ v)
    rw [h8, ← hd v] at hdel
    have h := h7 v
    omega
  -- the degrees add up to 28, so exactly four vertices have degree 4
  have hsum : (∑ v : Fin 8, d v) = 28 := by
    have hs : (∑ v : Fin 8, d v) = ∑ v : Fin 8, nbrCount G (Finset.univ : Finset (Fin 8)) v :=
      Finset.sum_congr rfl fun v _ => hd v
    rw [hs, sum_nbrCount_eq_two_mul G (Finset.univ : Finset (Fin 8)) (by simp), h8]
  set A : Finset (Fin 8) := Finset.univ.filter fun v => d v = 4 with hA
  set B : Finset (Fin 8) := Finset.univ.filter fun v => d v = 3 with hB
  have hAmem : ∀ v : Fin 8, v ∈ A ↔ d v = 4 := by
    intro v
    rw [hA]
    simp
  have hBmem : ∀ v : Fin 8, v ∈ B ↔ d v = 3 := by
    intro v
    rw [hB]
    simp
  have hAcard : A.card = 4 := by
    have hs : (∑ v : Fin 8, d v) = (∑ v : Fin 8, (3 + if d v = 4 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases hdv v with h | h <;> rw [h] <;> simp
    rw [hs, Finset.sum_add_distrib, ← Finset.card_filter, ← hA] at hsum
    simp at hsum
    omega
  -- two vertices of degree 4 are adjacent, two of degree 3 are not
  have hpair : ∀ u v : Fin 8, u ≠ v →
      14 + (if G.Adj u v then 1 else 0) = edgeCount G (((Finset.univ : Finset (Fin 8)).erase v).erase u) + d v + d u := by
    intro u v huv
    have h := edgeCount_erase_pair G u v (Finset.mem_univ u) (Finset.mem_univ v) huv
    rw [h8, ← hd v, ← hd u] at h
    exact h
  have hAA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → G.Adj u w := by
    intro u hu w hw huw
    have h := hpair u w huw
    rw [(hAmem u).mp hu, (hAmem w).mp hw] at h
    have h6w := h6 ((Finset.univ.erase w).erase u) (by simp [huw])
    by_contra hcon
    simp only [hcon, ite_false] at h
    omega
  have hBB : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have h := hpair u w (G.ne_of_adj hadj)
    rw [(hBmem u).mp hu, (hBmem w).mp hw] at h
    have h6w := h6 ((Finset.univ.erase w).erase u) (by simp [G.ne_of_adj hadj])
    simp only [hadj, ite_true] at h
    omega
  -- four vertices of degree 3
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a haA haB
    have h4 := (hAmem a).mp haA
    have h3 := (hBmem a).mp haB
    omega
  have huniv : A ∪ B = (Finset.univ : Finset (Fin 8)) :=
    Finset.eq_univ_of_forall fun v => by
      rcases hdv v with h | h
      · exact Finset.mem_union_right _ ((hBmem v).mpr h)
      · exact Finset.mem_union_left _ ((hAmem v).mpr h)
  have hBcard : B.card = 4 := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, hAcard] at h
    simp at h
    omega
  -- every neighbour of a vertex of B lies in A
  have hNB : ∀ w ∈ B, ∀ u : Fin 8, G.Adj w u → u ∈ A := by
    intro w hw u hadj
    rcases hdv u with h | h
    · exact (hBB u ((hBmem u).mpr h) w hw hadj.symm).elim
    · exact (hAmem u).mpr h
  have hnA : ∀ w ∈ B, nbrCount G A w = 3 := by
    intro w hw
    have h1 : A.filter (fun u => G.Adj w u) = (Finset.univ : Finset (Fin 8)).filter (fun u => G.Adj w u) := by
      apply Finset.ext
      intro u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, hu⟩
        exact ⟨Finset.mem_univ u, hu⟩
      · rintro ⟨-, hu⟩
        exact ⟨hNB w hw u hu, hu⟩
    have h2 : nbrCount G (Finset.univ : Finset (Fin 8)) w = 3 := by
      rw [← hd w]
      exact (hBmem w).mp hw
    unfold nbrCount
    rw [h1]
    exact h2
  -- A is a clique with 6 edges, and A with two vertices of B is a 6-set with at least 12 edges
  have hclique : edgeCount G A = 6 := by
    rw [edgeCount_eq_choose_two_of_clique (X := A) (fun a ha b hb hab => hAA a ha b hb hab), hAcard]
    decide
  obtain ⟨t, htB, ht2⟩ := Finset.exists_subset_card_eq (s := B) (n := 2) (by omega)
  have hdisjAt : Disjoint A t :=
    Finset.disjoint_left.mpr fun a haA hat => (Finset.disjoint_left.mp hdisj haA) (htB hat)
  have hcard : (A ∪ t).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisjAt, hAcard, ht2]
  have hsumt : ∑ y ∈ t, nbrCount G A y = 6 := by
    rw [show ∑ y ∈ t, nbrCount G A y = ∑ y ∈ t, 3 from Finset.sum_congr rfl fun y hy => hnA y (htB hy)]
    simp [ht2]
  have hgeo := edgeCount_union_ge G A t
    (fun y hy hAy => (Finset.disjoint_left.mp hdisjAt hAy) hy)
  obtain ⟨-, h7b⟩ := h6 (A ∪ t) hcard
  rw [hclique, hsumt] at hgeo
  omega

/-! ### The cell and the complete table -/

/-- `F(8, α) ≥ 7` for every `α ≥ 2/5`. -/
theorem seven_le_F_eight_thm (hα : 2 / 5 ≤ α) : 7 ≤ F 8 α := by
  by_cases hα' : α < 7 / 15
  · by_contra hcon
    obtain ⟨G, hG⟩ := F_le_iff.mp (show F 8 α ≤ 6 by omega)
    exact no_six_set_window_eight_thm G fun X hX =>
      (edgeCount_in_window_of_balanced (m := 6) (a := 7) (b := 8) (by norm_num)
        (window_subset_of_le hα (by rw [Nat.choose_two_right]; norm_num)
          (by rw [Nat.choose_two_right]; norm_num)) hG X hX)
  · have h715 : 7 / 15 ≤ α := by linarith
    by_cases hα'' : α < 10 / 21
    · exact (F_eight_seven h715 hα'').ge
    · have h1021 : 10 / 21 ≤ α := by linarith
      by_cases hα3 : α < 1 / 2
      · have h := F_eight_eight h1021 hα3
        omega
      · have h := F_mono_alpha_thm (n := 8) (α := 1 / 2) (α' := α) (not_lt.mp hα3)
        rw [F_half_thm] at h
        omega

/-- The last cell: `F(8, α) = 7` on `[2/5, 7/15)`. -/
theorem F_eight_seven_of_two_fifths_thm (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : F 8 α = 7 :=
  le_antisymm (F_eight_le_seven hα (by linarith)) (seven_le_F_eight_thm hα)

/-- The table of `3 ≤ n ≤ 8` in one statement, all `30` cells exact. -/
theorem erdos_563_exact_small_values_complete_thm :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 3 → F 3 α = 3 ∧ F 4 α = 3 ∧ F 5 α = 3 ∧ F 6 α = 4 ∧
      F 7 α = 4 ∧ F 8 α = 4) ∧
    (∀ α : ℝ, 1 / 3 ≤ α → α < 2 / 5 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 5 ∧
      F 7 α = 5 ∧ F 8 α = 5) ∧
    (∀ α : ℝ, 2 / 5 ≤ α → α < 7 / 15 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 6 ∧
      F 7 α = 6 ∧ F 8 α = 7) ∧
    (∀ α : ℝ, 7 / 15 ≤ α → α < 10 / 21 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 7 ∧ F 8 α = 7) ∧
    (∀ α : ℝ, 10 / 21 ≤ α → α < 1 / 2 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 7 ∧
      F 7 α = 8 ∧ F 8 α = 8) :=
  ⟨fun α h0 h1 => ⟨F_three h0 h1, F_four h0 h1, F_five h0 h1, F_six h0 h1, F_seven h0 h1,
    F_eight h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top h0 (by linarith), F_four_top h0 (by linarith),
      F_five_top h0 (by linarith), F_six_five h0 h1, F_seven_five h0 h1, F_eight_five h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top (by linarith) (by linarith), F_four_top (by linarith) (by linarith),
      F_five_top (by linarith) (by linarith), F_six_six h0 h1, F_seven_six h0 h1,
      F_eight_seven_of_two_fifths_thm h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top (by linarith) (by linarith), F_four_top (by linarith) (by linarith),
      F_five_top (by linarith) (by linarith), F_six_seven (by linarith) (by linarith),
      F_seven_seven h0 h1, F_eight_seven h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top (by linarith) (by linarith), F_four_top (by linarith) (by linarith),
      F_five_top (by linarith) (by linarith), F_six_seven (by linarith) (by linarith),
      F_seven_eight h0 h1, F_eight_eight h0 h1⟩⟩

end Erdos563Struct

end
