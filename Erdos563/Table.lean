module

public import Erdos563.Ramsey

/-!
# Exact values of `F(n, α)` for small `n` (Erdős #563)

Every value below is exact, except the bracket `6 ≤ F ≤ 7` of the last row.  A lower bound
`m < F n α` comes from a general obstruction (`three_le_F`, `four_le_F`, `five_le_F`, `six_le_F`,
`seven_le_F`, `eight_le_F`, or the jump theorem `F_eq_succ_iff_odd`).  An upper bound `F n α ≤ m`
comes from an explicit colouring whose sets of `m` vertices have between `a` and `b` red edges; the
bound is checked by `decide` (`F_le_of_witness`), and by the heredity theorem nothing else needs to
be checked.

| `n` | `F(n, α)` on `[0, 1/3)` | `[1/3, 2/5)` | `[2/5, 7/15)` | `[7/15, 10/21)` | `[10/21, 1/2)` |
|---|---|---|---|---|---|
| 3, 4, 5 | 3 | 4 | 4 | 4 | 4 |
| 6 | 4 | 5 | 6 | 7 | 7 |
| 7 | 4 | 5 | 6 | 7 | 8 |
| 8 | 4 | 5 | `6 ≤ F ≤ 7` | 7 | 8 |

`erdos_563_exact_small_values` at the end of the file states all thirty cells of this table.

For `n = 8` and `α ∈ [2/5, 7/15)` the search (`tools/erdos563_finite_values.py`) finds
`F(8, α) = 7`; that lower bound rests on the exhaustive enumeration and is not proved here.
The search also verifies that the Paley graph on `17` vertices has `1` to `5` edges in every
`4`-set (so `F(17, α) = 4` for `α < 1/6`); that is not formalised here: the kernel evaluation of
the `2380` four-sets exceeded the memory limit of the computation.
-/

@[expose] public section

namespace Erdos563Struct

variable {n : ℕ} {α : ℝ}

/-- The graph on `Fin n` whose red edges are the pairs of the finset `E`.  The adjacency is
decidable by construction, so `decide` evaluates the filtered edge finset of a concrete graph. -/
def graphOfEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj a b := s(a, b) ∈ E ∧ a ≠ b
  symm := ⟨fun a b h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun a h => h.2 rfl⟩

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) : DecidableRel (graphOfEdges E).Adj :=
  fun a b => show Decidable (s(a, b) ∈ E ∧ a ≠ b) from inferInstance

/-! ### Helper bounds -/

/-- `α * binom m 2 < a` when `α < c` and `c * binom m 2 ≤ a`. -/
theorem window_lo_of_lt {c : ℝ} {m a : ℕ} (hα : α < c) (hC : (0 : ℝ) < (m.choose 2 : ℝ))
    (hca : c * (m.choose 2 : ℝ) ≤ (a : ℝ)) : α * (m.choose 2 : ℝ) < (a : ℝ) :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right hα hC) hca

/-- `b < (1 - α) * binom m 2` when `α < c` and `b ≤ (1 - c) * binom m 2`. -/
theorem window_hi_of_lt {c : ℝ} {m b : ℕ} (hα : α < c) (hC : (0 : ℝ) < (m.choose 2 : ℝ))
    (hcb : ((b : ℕ) : ℝ) ≤ (1 - c) * (m.choose 2 : ℝ)) : (b : ℝ) < (1 - α) * (m.choose 2 : ℝ) := by
  have hlt : α * (m.choose 2 : ℝ) < c * (m.choose 2 : ℝ) := mul_lt_mul_of_pos_right hα hC
  have h1 : (1 - α) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - α * (m.choose 2 : ℝ) := by ring
  have h2 : (1 - c) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) - c * (m.choose 2 : ℝ) := by ring
  rw [h2] at hcb
  rw [h1]
  linarith

/-- A colouring whose sets of `m` vertices have between `a` and `b` red edges gives `F n α ≤ m`
for every `α < c`, as soon as `c * binom m 2 ≤ a` and `b ≤ (1 - c) * binom m 2`. -/
theorem F_le_of_witness {m a b : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n))
    (h : ∀ X : Finset (Fin n), X.card = m → a ≤ edgeCount G X ∧ edgeCount G X ≤ b)
    {c : ℝ} (hC : (0 : ℝ) < (m.choose 2 : ℝ))
    (hlo : c * (m.choose 2 : ℝ) ≤ (a : ℝ)) (hhi : ((b : ℕ) : ℝ) ≤ (1 - c) * (m.choose 2 : ℝ))
    {α : ℝ} (hα : α < c) : F n α ≤ m :=
  F_le_iff.mpr ⟨G, hasBalancedSubsets_of_window hm G h (window_lo_of_lt hα hC hlo)
    (window_hi_of_lt hα hC hhi)⟩

/-- `F n α ≥ 4` for `α ≥ 1/3` and `3 ≤ n`: the window of size `3` is empty. -/
theorem four_le_F_thm (hα : 1 / 3 ≤ α) (hn : 3 ≤ n) : 4 ≤ F n α :=
  lt_of_lt_of_le (F_gt_of_no_integer_thm (m := 3) (by norm_num) hn
    (no_integer_of_le (c := 1 / 3) (m := 3) (a := 2) hα (by rw [Nat.choose_two_right]; norm_num)
      (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num)))
    (by norm_num)

theorem cast_choose_three : (((3 : ℕ).choose 2 : ℕ) : ℝ) = 3 := by norm_num

/-- A `decide`-checked window of the filtered edge finset is a window of `edgeCount`. -/
theorem window_of_dec {n m a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      a ≤ (G.edgeFinset.filter fun e : Sym2 (Fin n) => e.toFinset ⊆ X).card ∧
        (G.edgeFinset.filter fun e : Sym2 (Fin n) => e.toFinset ⊆ X).card ≤ b) :
    ∀ X : Finset (Fin n), X.card = m → a ≤ edgeCount G X ∧ edgeCount G X ≤ b := by
  intro X hX
  obtain ⟨h1, h2⟩ := h X (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hX⟩)
  rw [edgeCount_eq_card]
  exact ⟨h1, h2⟩

/-! ### The colourings -/

/-- One red edge on `Fin 3`. -/
@[reducible] def edge3 : SimpleGraph (Fin 3) := graphOfEdges {s(0, 1)}

theorem edge3_window' : ∀ X ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3,
    1 ≤ (edge3.edgeFinset.filter fun e : Sym2 (Fin 3) => e.toFinset ⊆ X).card ∧
      (edge3.edgeFinset.filter fun e : Sym2 (Fin 3) => e.toFinset ⊆ X).card ≤ 1 := by
  decide

theorem edge3_window : ∀ X : Finset (Fin 3), X.card = 3 →
    1 ≤ edgeCount edge3 X ∧ edgeCount edge3 X ≤ 1 :=
  window_of_dec edge3 edge3_window'

/-- The path `0-1-2-3` on `Fin 4`. -/
@[reducible] def path4 : SimpleGraph (Fin 4) := graphOfEdges {s(0, 1), s(1, 2), s(2, 3)}

theorem path4_window' : ∀ X ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
    1 ≤ (path4.edgeFinset.filter fun e : Sym2 (Fin 4) => e.toFinset ⊆ X).card ∧
      (path4.edgeFinset.filter fun e : Sym2 (Fin 4) => e.toFinset ⊆ X).card ≤ 2 := by
  decide

theorem path4_window : ∀ X : Finset (Fin 4), X.card = 3 →
    1 ≤ edgeCount path4 X ∧ edgeCount path4 X ≤ 2 :=
  window_of_dec path4 path4_window'

/-- The star at `0` on `Fin 4`: `3` red edges. -/
@[reducible] def star4 : SimpleGraph (Fin 4) := graphOfEdges {s(0, 1), s(0, 2), s(0, 3)}

theorem star4_four' : ∀ X ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4,
    3 ≤ (star4.edgeFinset.filter fun e : Sym2 (Fin 4) => e.toFinset ⊆ X).card ∧
      (star4.edgeFinset.filter fun e : Sym2 (Fin 4) => e.toFinset ⊆ X).card ≤ 3 := by
  decide

theorem star4_four : ∀ X : Finset (Fin 4), X.card = 4 →
    3 ≤ edgeCount star4 X ∧ edgeCount star4 X ≤ 3 :=
  window_of_dec star4 star4_four'

/-- The 5-cycle on `Fin 5`. -/
@[reducible] def pentagon : SimpleGraph (Fin 5) :=
  graphOfEdges {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4)}

theorem pentagon_three' : ∀ X ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
    1 ≤ (pentagon.edgeFinset.filter fun e : Sym2 (Fin 5) => e.toFinset ⊆ X).card ∧
      (pentagon.edgeFinset.filter fun e : Sym2 (Fin 5) => e.toFinset ⊆ X).card ≤ 2 := by
  decide

theorem pentagon_three : ∀ X : Finset (Fin 5), X.card = 3 →
    1 ≤ edgeCount pentagon X ∧ edgeCount pentagon X ≤ 2 :=
  window_of_dec pentagon pentagon_three'

theorem pentagon_four' : ∀ X ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
    3 ≤ (pentagon.edgeFinset.filter fun e : Sym2 (Fin 5) => e.toFinset ⊆ X).card ∧
      (pentagon.edgeFinset.filter fun e : Sym2 (Fin 5) => e.toFinset ⊆ X).card ≤ 3 := by
  decide

theorem pentagon_four : ∀ X : Finset (Fin 5), X.card = 4 →
    3 ≤ edgeCount pentagon X ∧ edgeCount pentagon X ≤ 3 :=
  window_of_dec pentagon pentagon_four'

/-- Two red triangles `012` and `345` on `Fin 6`; every other edge is blue. -/
@[reducible] def twoTriangles : SimpleGraph (Fin 6) :=
  graphOfEdges {s(0, 1), s(0, 2), s(1, 2), s(3, 4), s(3, 5), s(4, 5)}

theorem twoTriangles_four' : ∀ X ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
    2 ≤ (twoTriangles.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ∧
      (twoTriangles.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ≤ 3 := by
  decide

theorem twoTriangles_four : ∀ X : Finset (Fin 6), X.card = 4 →
    2 ≤ edgeCount twoTriangles X ∧ edgeCount twoTriangles X ≤ 3 :=
  window_of_dec twoTriangles twoTriangles_four'

theorem twoTriangles_five' : ∀ X ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5,
    4 ≤ (twoTriangles.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ∧
      (twoTriangles.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ≤ 4 := by
  decide

theorem twoTriangles_five : ∀ X : Finset (Fin 6), X.card = 5 →
    4 ≤ edgeCount twoTriangles X ∧ edgeCount twoTriangles X ≤ 4 :=
  window_of_dec twoTriangles twoTriangles_five'

/-- The star at `0` plus the edges `12` and `13` on `Fin 6`: `7` red edges. -/
@[reducible] def sevenEdges : SimpleGraph (Fin 6) :=
  graphOfEdges {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3)}

theorem sevenEdges_six' : ∀ X ∈ (Finset.univ : Finset (Fin 6)).powersetCard 6,
    7 ≤ (sevenEdges.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ∧
      (sevenEdges.edgeFinset.filter fun e : Sym2 (Fin 6) => e.toFinset ⊆ X).card ≤ 7 := by
  decide

theorem sevenEdges_six : ∀ X : Finset (Fin 6), X.card = 6 →
    7 ≤ edgeCount sevenEdges X ∧ edgeCount sevenEdges X ≤ 7 :=
  window_of_dec sevenEdges sevenEdges_six'

/-- A graph with `11` edges on `Fin 7`: every `4`-set has `2` to `4` edges. -/
@[reducible] def sevenEleven : SimpleGraph (Fin 7) :=
  graphOfEdges {s(0, 2), s(0, 3), s(0, 4), s(0, 6), s(1, 4), s(1, 5), s(1, 6), s(2, 5), s(2, 6),
    s(3, 4), s(3, 5)}

set_option maxRecDepth 5000 in
theorem sevenEleven_four' : ∀ X ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
    2 ≤ (sevenEleven.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ∧
      (sevenEleven.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ≤ 4 := by
  decide

theorem sevenEleven_four : ∀ X : Finset (Fin 7), X.card = 4 →
    2 ≤ edgeCount sevenEleven X ∧ edgeCount sevenEleven X ≤ 4 :=
  window_of_dec sevenEleven sevenEleven_four'

/-- The complete bipartite graph with parts `{0, 1, 2}` and `{3, 4, 5, 6}` on `Fin 7`. -/
@[reducible] def bipartite34 : SimpleGraph (Fin 7) :=
  graphOfEdges {s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(1, 3), s(1, 4), s(1, 5), s(1, 6), s(2, 3),
    s(2, 4), s(2, 5), s(2, 6)}

set_option maxRecDepth 5000 in
theorem bipartite34_five' : ∀ X ∈ (Finset.univ : Finset (Fin 7)).powersetCard 5,
    4 ≤ (bipartite34.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ∧
      (bipartite34.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ≤ 6 := by
  decide

theorem bipartite34_five : ∀ X : Finset (Fin 7), X.card = 5 →
    4 ≤ edgeCount bipartite34 X ∧ edgeCount bipartite34 X ≤ 6 :=
  window_of_dec bipartite34 bipartite34_five'

/-- The `7`-cycle `0-1-2-3-4-5-6-0` plus the chords `0-3`, `1-4`, `2-5` on `Fin 7`. -/
@[reducible] def hepta : SimpleGraph (Fin 7) :=
  graphOfEdges {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(0, 6), s(0, 3), s(1, 4),
    s(2, 5)}

set_option maxRecDepth 5000 in
theorem hepta_six' : ∀ X ∈ (Finset.univ : Finset (Fin 7)).powersetCard 6,
    7 ≤ (hepta.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ∧
      (hepta.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ≤ 8 := by
  decide

theorem hepta_six : ∀ X : Finset (Fin 7), X.card = 6 →
    7 ≤ edgeCount hepta X ∧ edgeCount hepta X ≤ 8 :=
  window_of_dec hepta hepta_six'

set_option maxRecDepth 5000 in
theorem hepta_seven' : ∀ X ∈ (Finset.univ : Finset (Fin 7)).powersetCard 7,
    10 ≤ (hepta.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ∧
      (hepta.edgeFinset.filter fun e : Sym2 (Fin 7) => e.toFinset ⊆ X).card ≤ 10 := by
  decide

theorem hepta_seven : ∀ X : Finset (Fin 7), X.card = 7 →
    10 ≤ edgeCount hepta X ∧ edgeCount hepta X ≤ 10 :=
  window_of_dec hepta hepta_seven'

/-- A graph with `14` edges on `Fin 8`: every `4`-set has `2` to `4` edges. -/
@[reducible] def eightFourteen : SimpleGraph (Fin 8) :=
  graphOfEdges {s(0, 3), s(0, 5), s(0, 7), s(1, 2), s(1, 4), s(1, 5), s(1, 7), s(2, 3), s(2, 6),
    s(2, 7), s(3, 5), s(3, 6), s(4, 5), s(4, 6)}

set_option maxRecDepth 5000 in
theorem eightFourteen_four' : ∀ X ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4,
    2 ≤ (eightFourteen.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ∧
      (eightFourteen.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ≤ 4 := by
  decide

theorem eightFourteen_four : ∀ X : Finset (Fin 8), X.card = 4 →
    2 ≤ edgeCount eightFourteen X ∧ edgeCount eightFourteen X ≤ 4 :=
  window_of_dec eightFourteen eightFourteen_four'

/-- The complete bipartite graph `K_{4,4}` with parts `{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
@[reducible] def bipartite44 : SimpleGraph (Fin 8) :=
  graphOfEdges {s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(1, 4), s(1, 5), s(1, 6), s(1, 7), s(2, 4),
    s(2, 5), s(2, 6), s(2, 7), s(3, 4), s(3, 5), s(3, 6), s(3, 7)}

set_option maxRecDepth 5000 in
theorem bipartite44_five' : ∀ X ∈ (Finset.univ : Finset (Fin 8)).powersetCard 5,
    4 ≤ (bipartite44.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ∧
      (bipartite44.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ≤ 6 := by
  decide

theorem bipartite44_five : ∀ X : Finset (Fin 8), X.card = 5 →
    4 ≤ edgeCount bipartite44 X ∧ edgeCount bipartite44 X ≤ 6 :=
  window_of_dec bipartite44 bipartite44_five'

/-- A graph with `14` edges on `Fin 8`: every `7`-set has `10` or `11` edges. -/
@[reducible] def eightTen : SimpleGraph (Fin 8) :=
  graphOfEdges {s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(1, 4), s(1, 5), s(1, 6), s(1, 7), s(2, 3),
    s(2, 4), s(2, 6), s(2, 7), s(3, 4), s(3, 5)}

set_option maxRecDepth 5000 in
theorem eightTen_seven' : ∀ X ∈ (Finset.univ : Finset (Fin 8)).powersetCard 7,
    10 ≤ (eightTen.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ∧
      (eightTen.edgeFinset.filter fun e : Sym2 (Fin 8) => e.toFinset ⊆ X).card ≤ 11 := by
  decide

theorem eightTen_seven : ∀ X : Finset (Fin 8), X.card = 7 →
    10 ≤ edgeCount eightTen X ∧ edgeCount eightTen X ≤ 11 :=
  window_of_dec eightTen eightTen_seven'

/-! ### `n = 3`, `4`, `5` -/

theorem F_three (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 3 α = 3 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) edge3 edge3_window (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact three_le_F_thm (n := 3) (by norm_num) hα0

theorem F_three_top (hα : 1 / 3 ≤ α) (_hα' : α < 1 / 2) : F 3 α = 4 :=
  le_antisymm (F_le_succ_thm (n := 3) (α := α)) (four_le_F_thm hα (by norm_num))

theorem F_four (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 4 α = 3 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) path4 path4_window (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact three_le_F_thm (n := 4) (by norm_num) hα0

theorem F_four_top (hα : 1 / 3 ≤ α) (hα' : α < 1 / 2) : F 4 α = 4 :=
  le_antisymm (F_le_of_witness (c := 1 / 2) (by norm_num) star4 star4_four
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) hα') (four_le_F_thm hα (by norm_num))

theorem F_five (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 5 α = 3 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) pentagon pentagon_three (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact three_le_F_thm (n := 5) (by norm_num) hα0

theorem F_five_top (hα : 1 / 3 ≤ α) (hα' : α < 1 / 2) : F 5 α = 4 :=
  le_antisymm (F_le_of_witness (c := 1 / 2) (by norm_num) pentagon pentagon_four (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (four_le_F_thm hα (by norm_num))

/-! ### `n = 6` -/

theorem F_six (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 6 α = 4 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) twoTriangles twoTriangles_four (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact four_le_F_ramsey_thm (by norm_num) hα0

theorem F_six_five (hα : 1 / 3 ≤ α) (hα' : α < 2 / 5) : F 6 α = 5 :=
  le_antisymm (F_le_of_witness (c := 2 / 5) (by norm_num) twoTriangles twoTriangles_five (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (five_le_F_thm hα (by norm_num))

theorem F_six_six (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : F 6 α = 6 :=
  le_antisymm (F_le_of_witness (c := 7 / 15) (by norm_num) sevenEdges sevenEdges_six (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (six_le_F_thm hα (by norm_num))

theorem F_six_seven (hα : 7 / 15 ≤ α) (_hα' : α < 1 / 2) : F 6 α = 7 :=
  le_antisymm (F_le_succ_thm (n := 6) (α := α)) (seven_le_F_thm hα (by norm_num))

/-! ### `n = 7` -/

theorem F_seven (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 7 α = 4 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) sevenEleven sevenEleven_four (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact four_le_F_ramsey_thm (by norm_num) hα0

theorem F_seven_five (hα : 1 / 3 ≤ α) (hα' : α < 2 / 5) : F 7 α = 5 :=
  le_antisymm (F_le_of_witness (c := 2 / 5) (by norm_num) bipartite34 bipartite34_five (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (five_le_F_thm hα (by norm_num))

theorem F_seven_six (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : F 7 α = 6 :=
  le_antisymm (F_le_of_witness (c := 7 / 15) (by norm_num) hepta hepta_six (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (six_le_F_thm hα (by norm_num))

theorem F_seven_seven (hα : 7 / 15 ≤ α) (hα' : α < 10 / 21) : F 7 α = 7 :=
  le_antisymm (F_le_of_witness (c := 10 / 21) (by norm_num) hepta hepta_seven (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (seven_le_F_thm hα (by norm_num))

theorem F_seven_eight (hα : 10 / 21 ≤ α) (_hα' : α < 1 / 2) : F 7 α = 8 := by
  refine le_antisymm (F_le_succ_thm (n := 7) (α := α)) ?_
  have hC : (((7 : ℕ).choose 2 : ℕ) : ℝ) = 21 := by rfl
  have hjump : (1 / 2 - 1 / (2 * (((7 : ℕ).choose 2 : ℕ) : ℝ)) : ℝ) = 10 / 21 := by
    rw [hC]
    ring
  have := (F_eq_succ_iff_odd_thm (n := 7) (α := α) (by norm_num) (by decide)).mpr
    (le_trans (le_of_eq hjump) hα)
  omega

/-! ### `n = 8` -/

theorem F_eight (hα0 : 0 ≤ α) (hα : α < 1 / 3) : F 8 α = 4 := by
  refine le_antisymm (F_le_of_witness (c := 1 / 3) (by norm_num) eightFourteen eightFourteen_four (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα) ?_
  exact four_le_F_ramsey_thm (by norm_num) hα0

theorem F_eight_five (hα : 1 / 3 ≤ α) (hα' : α < 2 / 5) : F 8 α = 5 :=
  le_antisymm (F_le_of_witness (c := 2 / 5) (by norm_num) bipartite44 bipartite44_five (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα') (five_le_F_thm hα (by norm_num))

/-- On `[2/5, 7/15)` the search gives `F(8, α) = 7`; here `6 ≤ F 8 α ≤ 7`. -/
theorem F_eight_bounds_thm (hα : 2 / 5 ≤ α) (hα' : α < 7 / 15) : 6 ≤ F 8 α ∧ F 8 α ≤ 7 :=
  ⟨six_le_F_thm hα (by norm_num), F_le_of_witness (c := 7 / 15) (by norm_num) eightTen eightTen_seven (by rw [Nat.choose_two_right]; norm_num)
    (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα'⟩

/-- `F(8, α) ≤ 7` on `[2/5, 10/21)`. -/
theorem F_eight_le_seven (_hα : 2 / 5 ≤ α) (hα' : α < 10 / 21) : F 8 α ≤ 7 :=
  F_le_of_witness (c := 10 / 21) (by norm_num) eightTen eightTen_seven (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) (by rw [Nat.choose_two_right]; norm_num) hα'

theorem F_eight_seven (hα : 7 / 15 ≤ α) (hα' : α < 10 / 21) : F 8 α = 7 :=
  le_antisymm (F_eight_le_seven (by linarith) hα') (seven_le_F_thm hα (by norm_num))

theorem F_eight_eight (hα : 10 / 21 ≤ α) (hα' : α < 1 / 2) : F 8 α = 8 :=
  le_antisymm (F_le_of_even (n := 8) (by norm_num) (by decide) hα') (eight_le_F_thm hα (by norm_num))

/-- The table of this file in one statement: all `30` cells, `n = 3, …, 8` on each of the five
intervals of `[0, 1/2)`.  Twenty-nine cells are exact values.  The cell `n = 8` on `[2/5, 7/15)`
is the bracket `6 ≤ F 8 α ≤ 7` of `F_eight_bounds` (the search gives `F(8, α) = 7` there; that
lower bound is not proved here). -/
theorem erdos_563_exact_small_values_thm :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 3 → F 3 α = 3 ∧ F 4 α = 3 ∧ F 5 α = 3 ∧ F 6 α = 4 ∧
      F 7 α = 4 ∧ F 8 α = 4) ∧
    (∀ α : ℝ, 1 / 3 ≤ α → α < 2 / 5 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 5 ∧
      F 7 α = 5 ∧ F 8 α = 5) ∧
    (∀ α : ℝ, 2 / 5 ≤ α → α < 7 / 15 → F 3 α = 4 ∧ F 4 α = 4 ∧ F 5 α = 4 ∧ F 6 α = 6 ∧
      F 7 α = 6 ∧ 6 ≤ F 8 α ∧ F 8 α ≤ 7) ∧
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
      F_eight_bounds_thm h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top (by linarith) (by linarith), F_four_top (by linarith) (by linarith),
      F_five_top (by linarith) (by linarith), F_six_seven (by linarith) (by linarith),
      F_seven_seven h0 h1, F_eight_seven h0 h1⟩,
    fun α h0 h1 => ⟨F_three_top (by linarith) (by linarith), F_four_top (by linarith) (by linarith),
      F_five_top (by linarith) (by linarith), F_six_seven (by linarith) (by linarith),
      F_seven_eight h0 h1, F_eight_eight h0 h1⟩⟩

end Erdos563Struct

end
