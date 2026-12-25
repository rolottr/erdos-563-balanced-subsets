#!/usr/bin/env bash
# One command that a reader runs to check this repository. Exit 0 only if every step passes.
# Requires elan (the toolchain is pinned in lean-toolchain), Python 3.8+ and a C compiler (gcc or cc).
#
# What it checks, in order:
#   1. the text identity of the thirteen definitions and of the 71 compared statements between Challenge.lean,
#      Solution.lean and the backing theorems, and the word-for-word copy of the two upstream definitions
#      in Erdos563/Upstream.lean and Erdos563/Definitions.lean (seventeen negative controls must be rejected);
#   2. that Challenge.lean elaborates with exactly 71 `sorry` warnings and nothing else;
#   3. that the proof modules, the bridge and Solution.lean build with zero warnings;
#   4. the Lean 4 gate: source scan, build, pinned packages, kernel replay of every module with the
#      out-of-band axiom audit of the 269 theorems of the proof files, the
#      2 bridge theorems and the 71 public theorems (scripts/lean_gate.py with scripts/lean/GateAudit.lean,
#      which loads the built modules as data);
#   5. the check programs: their self-tests (every planted violation must be caught), the exact small
#      values of F(n, alpha) for 3 <= n <= 8 recomputed exhaustively and compared with the stored output,
#      the independence of the output of the number of chunks, the finite check of the propagation
#      recursion, the v0.2.0 checks (closed forms, death size, the n = 8 cell), the v0.3.0 checks (the
#      three window regimes, the second-moment identities, the final inequality of the subcritical range)
#      and the v0.4.0 checks (the neighbourhood shift, the leaf bound, the admissibility grid, the closed
#      form, the sum bound against the power bound);
#   6. that SHA256SUMS lists every file of the repository with its digest.
# What it does not check: whether the upstream statement says what the problem says, and anything about
# the ideas of the proofs. The registry's comparison of Challenge.lean against Solution.lean is
# `lake comparator --config comparator.json` (Linux; it prints `Your solution is okay!`), which this script
# does not run. This script and scripts/lean_gate.py live in the repository they check, so their author
# could change them: a reader who does not want to trust the author runs the checks with their own copy of
# the gate (tools/lean_gate.py of mining-science-erdos-swarm).
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
# a Lean diagnostic in either format: `F:L:C: warning: m` (lean) or `warning: F:L:C: m` (lake)
diag() { grep -E "warning:|error:" "$1" || true; }
nodiag() { grep -vE "declaration uses .sorry." || true; }

echo "== 1. definitions and statements: Challenge.lean against Solution.lean, the project files and the pinned upstream file"
python3 -I -B scripts/check_statements.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching the Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== 2. elaborating Challenge.lean (exactly 71 deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
[ "$rc" -eq 0 ] || { cat "$tmp/challenge.log"; fail "Challenge.lean did not elaborate (exit $rc)"; }
n_sorry="$(grep -cE 'declaration uses .sorry.' "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 71 ] || { cat "$tmp/challenge.log"; fail "expected 71 sorry warnings in Challenge.lean, found $n_sorry"; }
if diag "$tmp/challenge.log" | nodiag | grep -q .; then
  diag "$tmp/challenge.log" | nodiag; fail "unexpected diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborates with exactly the 71 statement holes ($(head -1 "$tmp/challenge.log"))"

echo "== 3. building the proof modules, the bridge and Solution.lean (single-threaded); zero warnings allowed"
for mod in Erdos563.Definitions Erdos563.DoubleCount Erdos563.Structural Erdos563.Propagation Erdos563.Ramsey Erdos563.Table Erdos563.Symmetric Erdos563.Eight Erdos563.Regimes Erdos563.Variance Erdos563.Subcritical Erdos563.Shift Erdos563.Witnesses Erdos563.Upstream Erdos563 Solution; do
  rc=0
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build "$mod" > "$tmp/build_$mod.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { cat "$tmp/build_$mod.log"; fail "lake build $mod (exit $rc)"; }
  if diag "$tmp/build_$mod.log" | grep -q .; then cat "$tmp/build_$mod.log"; fail "diagnostics in lake build $mod"; fi
done
echo "PASS: 16 modules build with zero warnings"

echo "== 4. Lean 4 gate (source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit of 342 declarations)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module "Erdos563" \
  --module "Solution" \
  --theorem "Erdos563Struct.edgeCount_eq_card" \
  --theorem "Erdos563Struct.edgeCount_eq" \
  --theorem "Erdos563Struct.hasBalancedSubsets_iff" \
  --theorem "Erdos563Struct.edgeCount_eq_sum" \
  --theorem "Erdos563Struct.edgeCount_eq_zero" \
  --theorem "Erdos563Struct.sum_erase_edgeCount" \
  --theorem "Erdos563Struct.two_mul_choose_two" \
  --theorem "Erdos563Struct.cast_choose_two'" \
  --theorem "Erdos563Struct.sum_powersetCard_edgeCount" \
  --theorem "Erdos563Struct.balancedCard_succ" \
  --theorem "Erdos563Struct.balancedCard_of_card_eq" \
  --theorem "Erdos563Struct.hasBalancedSubsets_iff_card_eq_thm" \
  --theorem "Erdos563Struct.edgeCount_eq_of_constant" \
  --theorem "Erdos563Struct.hasBalancedSubsets_succ" \
  --theorem "Erdos563Struct.hasBalancedSubsets_mono" \
  --theorem "Erdos563Struct.F_spec" \
  --theorem "Erdos563Struct.F_le_succ_thm" \
  --theorem "Erdos563Struct.F_le_iff" \
  --theorem "Erdos563Struct.F_lt_iff" \
  --theorem "Erdos563Struct.not_hasBalancedSubsets_zero" \
  --theorem "Erdos563Struct.not_hasBalancedSubsets_one" \
  --theorem "Erdos563Struct.edgeCount_le_choose_two" \
  --theorem "Erdos563Struct.not_hasBalancedSubsets_two" \
  --theorem "Erdos563Struct.F_zero" \
  --theorem "Erdos563Struct.F_one" \
  --theorem "Erdos563Struct.F_two" \
  --theorem "Erdos563Struct.two_le_F_thm" \
  --theorem "Erdos563Struct.three_le_F_thm" \
  --theorem "Erdos563Struct.F_gt_of_no_integer_thm" \
  --theorem "Erdos563Struct.edgeCount_in_window_of_balanced" \
  --theorem "Erdos563Struct.hasBalancedSubsets_of_window" \
  --theorem "Erdos563Struct.window_subset_of_le" \
  --theorem "Erdos563Struct.no_integer_of_le" \
  --theorem "Erdos563Struct.cast_choose_six" \
  --theorem "Erdos563Struct.cast_choose_seven" \
  --theorem "Erdos563Struct.F_gt_of_constant_of_not_dvd_thm" \
  --theorem "Erdos563Struct.F_gt_of_singleton_window" \
  --theorem "Erdos563Struct.five_le_F_thm" \
  --theorem "Erdos563Struct.six_le_F_thm" \
  --theorem "Erdos563Struct.seven_le_F_thm" \
  --theorem "Erdos563Struct.eight_le_F_thm" \
  --theorem "Erdos563Struct.card_univ_fin" \
  --theorem "Erdos563Struct.edgeCount_univ_eq_card" \
  --theorem "Erdos563Struct.exists_edgeCount_univ" \
  --theorem "Erdos563Struct.hasBalancedSubsets_top_iff" \
  --theorem "Erdos563Struct.F_le_top_iff" \
  --theorem "Erdos563Struct.choose_two_pos" \
  --theorem "Erdos563Struct.cast_choose_two_pos" \
  --theorem "Erdos563Struct.log_four_gt_one" \
  --theorem "Erdos563Struct.F_eq_succ_iff_thm" \
  --theorem "Erdos563Struct.F_half_thm" \
  --theorem "Erdos563Struct.cast_div_two_of_even" \
  --theorem "Erdos563Struct.cast_div_two_of_odd" \
  --theorem "Erdos563Struct.F_le_of_even" \
  --theorem "Erdos563Struct.F_le_of_lt" \
  --theorem "Erdos563Struct.F_eq_succ_of_odd_ge" \
  --theorem "Erdos563Struct.F_eq_succ_iff_odd_thm" \
  --theorem "Erdos563Struct.F_eq_succ_iff_even_thm" \
  --theorem "Erdos563Struct.balancedCard_iff_zero_of_lt" \
  --theorem "Erdos563Struct.F_eq_zero_of_lt_thm" \
  --theorem "Erdos563Struct.F_mono_alpha_thm" \
  --theorem "Erdos563Struct.edgeCount_eq_choose_two_of_clique" \
  --theorem "Erdos563Struct.edgeCount_eq_zero_of_anti" \
  --theorem "Erdos563Struct.not_balancedCard_of_mono_clique" \
  --theorem "Erdos563Struct.edgeCount_in_propagated_window_thm" \
  --theorem "Erdos563Struct.F_gt_of_window_dead_thm" \
  --theorem "Erdos563Struct.seven_le_F_of_two_fifths_thm" \
  --theorem "Erdos563Struct.eleven_le_F_thm" \
  --theorem "Erdos563Struct.thirteen_le_F_thm" \
  --theorem "Erdos563Struct.seventeen_le_F_thm" \
  --theorem "Erdos563Struct.twentythree_le_F_thm" \
  --theorem "Erdos563Struct.erdos_563_propagation_bounds_thm" \
  --theorem "Erdos563Struct.es_aux_thm" \
  --theorem "Erdos563Struct.exists_mono_clique" \
  --theorem "Erdos563Struct.not_hasBalancedSubsets_of_mono_clique" \
  --theorem "Erdos563Struct.four_le_F_ramsey_thm" \
  --theorem "Erdos563Struct.card_lt_choose_of_hasBalancedSubsets" \
  --theorem "Erdos563Struct.card_lt_pow_of_hasBalancedSubsets_thm" \
  --theorem "Erdos563Struct.F_gt_log_thm" \
  --theorem "Erdos563Struct.edgeCount_pos_of_adj" \
  --theorem "Erdos563Struct.edgeCount_top" \
  --theorem "Erdos563Struct.edgeCount_lt_choose_two_of_not_clique" \
  --theorem "Erdos563Struct.balancedCard_zero_iff" \
  --theorem "Erdos563Struct.hasBalancedSubsets_zero_iff_thm" \
  --theorem "Erdos563Struct.window_lo_of_lt" \
  --theorem "Erdos563Struct.window_hi_of_lt" \
  --theorem "Erdos563Struct.F_le_of_witness" \
  --theorem "Erdos563Struct.four_le_F_thm" \
  --theorem "Erdos563Struct.cast_choose_three" \
  --theorem "Erdos563Struct.window_of_dec" \
  --theorem "Erdos563Struct.edge3_window'" \
  --theorem "Erdos563Struct.edge3_window" \
  --theorem "Erdos563Struct.path4_window'" \
  --theorem "Erdos563Struct.path4_window" \
  --theorem "Erdos563Struct.star4_four'" \
  --theorem "Erdos563Struct.star4_four" \
  --theorem "Erdos563Struct.pentagon_three'" \
  --theorem "Erdos563Struct.pentagon_three" \
  --theorem "Erdos563Struct.pentagon_four'" \
  --theorem "Erdos563Struct.pentagon_four" \
  --theorem "Erdos563Struct.twoTriangles_four'" \
  --theorem "Erdos563Struct.twoTriangles_four" \
  --theorem "Erdos563Struct.twoTriangles_five'" \
  --theorem "Erdos563Struct.twoTriangles_five" \
  --theorem "Erdos563Struct.sevenEdges_six'" \
  --theorem "Erdos563Struct.sevenEdges_six" \
  --theorem "Erdos563Struct.sevenEleven_four'" \
  --theorem "Erdos563Struct.sevenEleven_four" \
  --theorem "Erdos563Struct.bipartite34_five'" \
  --theorem "Erdos563Struct.bipartite34_five" \
  --theorem "Erdos563Struct.hepta_six'" \
  --theorem "Erdos563Struct.hepta_six" \
  --theorem "Erdos563Struct.hepta_seven'" \
  --theorem "Erdos563Struct.hepta_seven" \
  --theorem "Erdos563Struct.eightFourteen_four'" \
  --theorem "Erdos563Struct.eightFourteen_four" \
  --theorem "Erdos563Struct.bipartite44_five'" \
  --theorem "Erdos563Struct.bipartite44_five" \
  --theorem "Erdos563Struct.eightTen_seven'" \
  --theorem "Erdos563Struct.eightTen_seven" \
  --theorem "Erdos563Struct.F_three" \
  --theorem "Erdos563Struct.F_three_top" \
  --theorem "Erdos563Struct.F_four" \
  --theorem "Erdos563Struct.F_four_top" \
  --theorem "Erdos563Struct.F_five" \
  --theorem "Erdos563Struct.F_five_top" \
  --theorem "Erdos563Struct.F_six" \
  --theorem "Erdos563Struct.F_six_five" \
  --theorem "Erdos563Struct.F_six_six" \
  --theorem "Erdos563Struct.F_six_seven" \
  --theorem "Erdos563Struct.F_seven" \
  --theorem "Erdos563Struct.F_seven_five" \
  --theorem "Erdos563Struct.F_seven_six" \
  --theorem "Erdos563Struct.F_seven_seven" \
  --theorem "Erdos563Struct.F_seven_eight" \
  --theorem "Erdos563Struct.F_eight" \
  --theorem "Erdos563Struct.F_eight_five" \
  --theorem "Erdos563Struct.F_eight_bounds_thm" \
  --theorem "Erdos563Struct.F_eight_le_seven" \
  --theorem "Erdos563Struct.F_eight_seven" \
  --theorem "Erdos563Struct.F_eight_eight" \
  --theorem "Erdos563Struct.erdos_563_exact_small_values_thm" \
  --theorem "Erdos563Struct.winLo_step_of_eq" \
  --theorem "Erdos563Struct.winHi_step_of_eq" \
  --theorem "Erdos563Struct.winLo_even_step" \
  --theorem "Erdos563Struct.winHi_even_step" \
  --theorem "Erdos563Struct.winLo_odd_step" \
  --theorem "Erdos563Struct.winHi_odd_step" \
  --theorem "Erdos563Struct.symWindow_ind" \
  --theorem "Erdos563Struct.winLo_hi_at_two_mul" \
  --theorem "Erdos563Struct.winLo_even_closed" \
  --theorem "Erdos563Struct.winHi_even_closed" \
  --theorem "Erdos563Struct.winLo_symmetric_thm" \
  --theorem "Erdos563Struct.winHi_symmetric_thm" \
  --theorem "Erdos563Struct.symmetric_window_alive_thm" \
  --theorem "Erdos563Struct.symmetric_window_death_thm" \
  --theorem "Erdos563Struct.window_subset_of_odd_thm" \
  --theorem "Erdos563Struct.F_ge_of_symmetric_window_thm" \
  --theorem "Erdos563Struct.F_ge_of_floor_thm" \
  --theorem "Erdos563Struct.F_ge_of_floor_exact_thm" \
  --theorem "Erdos563Struct.symmetric_window_beats_ramsey_thm" \
  --theorem "Erdos563Struct.erdos_563_uniform_window_bound_thm" \
  --theorem "Erdos563Struct.toFinset_pair_subset" \
  --theorem "Erdos563Struct.mem_toFinset_pair_left" \
  --theorem "Erdos563Struct.mem_toFinset_pair_right" \
  --theorem "Erdos563Struct.edgeCount_eq_erase_add_nbrCount" \
  --theorem "Erdos563Struct.sum_nbrCount_eq_two_mul" \
  --theorem "Erdos563Struct.edgeCount_erase_pair" \
  --theorem "Erdos563Struct.edgeCount_union_ge" \
  --theorem "Erdos563Struct.no_six_set_window_eight_thm" \
  --theorem "Erdos563Struct.seven_le_F_eight_thm" \
  --theorem "Erdos563Struct.F_eight_seven_of_two_fifths_thm" \
  --theorem "Erdos563Struct.erdos_563_exact_small_values_complete_thm" \
  --theorem "Erdos563Struct.choose_two_even" \
  --theorem "Erdos563Struct.choose_two_even'" \
  --theorem "Erdos563Struct.choose_two_odd" \
  --theorem "Erdos563Struct.choose_two_succ" \
  --theorem "Erdos563Struct.div_add_mul_cancel" \
  --theorem "Erdos563Struct.step_divisions" \
  --theorem "Erdos563Struct.winLo_add_winHi" \
  --theorem "Erdos563Struct.winHi_sub_winLo" \
  --theorem "Erdos563Struct.winHi_le_winLo_iff" \
  --theorem "Erdos563Struct.winHi_add_one_eq_winLo_of" \
  --theorem "Erdos563Struct.width_even_step" \
  --theorem "Erdos563Struct.odd_width_lt" \
  --theorem "Erdos563Struct.width_odd_step_down" \
  --theorem "Erdos563Struct.width_odd_step_up" \
  --theorem "Erdos563Struct.width_step_supercritical" \
  --theorem "Erdos563Struct.width_two_step_down" \
  --theorem "Erdos563Struct.width_two_step_up" \
  --theorem "Erdos563Struct.dying_from_odd" \
  --theorem "Erdos563Struct.dying_window_odd_thm" \
  --theorem "Erdos563Struct.dying_window_even_thm" \
  --theorem "Erdos563Struct.subcritical_from_odd" \
  --theorem "Erdos563Struct.subcritical_window_odd_thm" \
  --theorem "Erdos563Struct.subcritical_window_even_thm" \
  --theorem "Erdos563Struct.supercritical_window_thm" \
  --theorem "Erdos563Struct.F_gt_of_dead_window" \
  --theorem "Erdos563Struct.window_of_alpha" \
  --theorem "Erdos563Struct.F_gt_of_dichotomy_thm" \
  --theorem "Erdos563Struct.F_ge_of_dichotomy_thm" \
  --theorem "Erdos563Struct.mem_subsets" \
  --theorem "Erdos563Struct.card_subsets" \
  --theorem "Erdos563Struct.sum_boole_nat" \
  --theorem "Erdos563Struct.sum_comm_het" \
  --theorem "Erdos563Struct.sum_comm13_het" \
  --theorem "Erdos563Struct.card_subsets_superset" \
  --theorem "Erdos563Struct.sum_edgeCount_subsets" \
  --theorem "Erdos563Struct.card_toFinset_of_mem_edgeFinset" \
  --theorem "Erdos563Struct.choose_two_mul" \
  --theorem "Erdos563Struct.adjacentPairs_card" \
  --theorem "Erdos563Struct.count_subsets_two_edges" \
  --theorem "Erdos563Struct.inter_card_of_adjacent" \
  --theorem "Erdos563Struct.sum_edgeCount_sq_subsets_thm" \
  --theorem "Erdos563Struct.sum_edgeCount_cast" \
  --theorem "Erdos563Struct.sum_edgeCount_sq_cast" \
  --theorem "Erdos563Struct.descFactorial_two'" \
  --theorem "Erdos563Struct.descFactorial_three'" \
  --theorem "Erdos563Struct.descFactorial_four'" \
  --theorem "Erdos563Struct.choose_three_mul" \
  --theorem "Erdos563Struct.choose_four_mul" \
  --theorem "Erdos563Struct.cauchy_degrees_thm" \
  --theorem "Erdos563Struct.Q_eq" \
  --theorem "Erdos563Struct.Q_upper_thm" \
  --theorem "Erdos563Struct.Q_nonneg" \
  --theorem "Erdos563Struct.Q_identity_core" \
  --theorem "Erdos563Struct.Q_identity_thm" \
  --theorem "Erdos563Struct.Q_lower_thm" \
  --theorem "Erdos563Struct.width_eq_of_nonempty" \
  --theorem "Erdos563Struct.width_bound_subcritical_odd" \
  --theorem "Erdos563Struct.width_bound_subcritical_even" \
  --theorem "Erdos563Struct.width_bound_subcritical" \
  --theorem "Erdos563Struct.subcritical_nonempty" \
  --theorem "Erdos563Struct.C6_core" \
  --theorem "Erdos563Struct.C6_main" \
  --theorem "Erdos563Struct.C6_inequality_thm" \
  --theorem "Erdos563Struct.E_bound_of_window" \
  --theorem "Erdos563Struct.false_of_bounds_of_variance" \
  --theorem "Erdos563Struct.false_of_subcritical_windows" \
  --theorem "Erdos563Struct.F_gt_of_subcritical_window" \
  --theorem "Erdos563Struct.F_gt_of_subcritical_thm" \
  --theorem "Erdos563Struct.subcritical_of_delta" \
  --theorem "Erdos563Struct.F_gt_of_delta_thm" \
  --theorem "Erdos563Struct.delta_window_of_floor" \
  --theorem "Erdos563Struct.F_gt_of_floor_two_delta_thm" \
  --theorem "Erdos563Struct.window_shift_thm" \
  --theorem "Erdos563Struct.edgeCount_le_of_subset" \
  --theorem "Erdos563Struct.card_lt_choose_of_window_thm" \
  --theorem "Erdos563Struct.two_le_leafSize" \
  --theorem "Erdos563Struct.leafSize_choose_two_gt_thm" \
  --theorem "Erdos563Struct.leafSize_pred_choose_two_le_thm" \
  --theorem "Erdos563Struct.leafSize_mono" \
  --theorem "Erdos563Struct.leafSize_le_of_window" \
  --theorem "Erdos563Struct.leafBound_pos" \
  --theorem "Erdos563Struct.leafBound_mono" \
  --theorem "Erdos563Struct.minShift_succ" \
  --theorem "Erdos563Struct.sumBound_zero" \
  --theorem "Erdos563Struct.sumBound_pos" \
  --theorem "Erdos563Struct.sumBound_step" \
  --theorem "Erdos563Struct.card_lt_sum_of_window_thm" \
  --theorem "Erdos563Struct.card_lt_two_pow_of_window_thm" \
  --theorem "Erdos563Struct.lt_two_pow_self" \
  --theorem "Erdos563Struct.F_gt_of_shift_thm" \
  --theorem "Erdos563Struct.sub_sub_one_eq" \
  --theorem "Erdos563Struct.sub_sub_cancel" \
  --theorem "Erdos563Struct.F_gt_of_sqrt_thm" \
  --theorem "Erdos563Struct.F_ge_log_sqrt_thm" \
  --theorem "Erdos563Struct.F_gt_log_of_alpha_thm" \
  --theorem "Erdos563Struct.erdos_563_shift_bound_thm" \
  --theorem "Erdos563Struct.upstream_hasBalancedSubsets" \
  --theorem "Erdos563Struct.upstream_F" \
  --theorem "Erdos563Struct.hasBalancedSubsets_iff_card_eq" \
  --theorem "Erdos563Struct.F_le_succ" \
  --theorem "Erdos563Struct.two_le_F" \
  --theorem "Erdos563Struct.three_le_F" \
  --theorem "Erdos563Struct.F_eq_succ_iff" \
  --theorem "Erdos563Struct.F_eq_succ_iff_odd" \
  --theorem "Erdos563Struct.F_eq_succ_iff_even" \
  --theorem "Erdos563Struct.F_half" \
  --theorem "Erdos563Struct.F_eq_zero_of_lt" \
  --theorem "Erdos563Struct.F_mono_alpha" \
  --theorem "Erdos563Struct.F_gt_of_no_integer" \
  --theorem "Erdos563Struct.F_gt_of_constant_of_not_dvd" \
  --theorem "Erdos563Struct.five_le_F" \
  --theorem "Erdos563Struct.six_le_F" \
  --theorem "Erdos563Struct.seven_le_F" \
  --theorem "Erdos563Struct.eight_le_F" \
  --theorem "Erdos563Struct.edgeCount_in_propagated_window" \
  --theorem "Erdos563Struct.F_gt_of_window_dead" \
  --theorem "Erdos563Struct.seven_le_F_of_two_fifths" \
  --theorem "Erdos563Struct.eleven_le_F" \
  --theorem "Erdos563Struct.thirteen_le_F" \
  --theorem "Erdos563Struct.seventeen_le_F" \
  --theorem "Erdos563Struct.twentythree_le_F" \
  --theorem "Erdos563Struct.erdos_563_propagation_bounds" \
  --theorem "Erdos563Struct.es_aux" \
  --theorem "Erdos563Struct.four_le_F_ramsey" \
  --theorem "Erdos563Struct.card_lt_pow_of_hasBalancedSubsets" \
  --theorem "Erdos563Struct.F_gt_log" \
  --theorem "Erdos563Struct.hasBalancedSubsets_zero_iff" \
  --theorem "Erdos563Struct.four_le_F" \
  --theorem "Erdos563Struct.F_eight_bounds" \
  --theorem "Erdos563Struct.erdos_563_exact_small_values" \
  --theorem "Erdos563Struct.winLo_symmetric" \
  --theorem "Erdos563Struct.winHi_symmetric" \
  --theorem "Erdos563Struct.symmetric_window_alive" \
  --theorem "Erdos563Struct.symmetric_window_death" \
  --theorem "Erdos563Struct.F_ge_of_symmetric_window" \
  --theorem "Erdos563Struct.F_ge_of_floor" \
  --theorem "Erdos563Struct.F_ge_of_floor_exact" \
  --theorem "Erdos563Struct.symmetric_window_beats_ramsey" \
  --theorem "Erdos563Struct.erdos_563_uniform_window_bound" \
  --theorem "Erdos563Struct.seven_le_F_eight" \
  --theorem "Erdos563Struct.F_eight_seven_of_two_fifths" \
  --theorem "Erdos563Struct.erdos_563_exact_small_values_complete" \
  --theorem "Erdos563Struct.dying_window_odd" \
  --theorem "Erdos563Struct.dying_window_even" \
  --theorem "Erdos563Struct.subcritical_window_odd" \
  --theorem "Erdos563Struct.subcritical_window_even" \
  --theorem "Erdos563Struct.supercritical_window" \
  --theorem "Erdos563Struct.F_gt_of_dichotomy" \
  --theorem "Erdos563Struct.F_ge_of_dichotomy" \
  --theorem "Erdos563Struct.sum_edgeCount_sq_subsets" \
  --theorem "Erdos563Struct.cauchy_degrees" \
  --theorem "Erdos563Struct.Q_identity" \
  --theorem "Erdos563Struct.Q_upper" \
  --theorem "Erdos563Struct.Q_lower" \
  --theorem "Erdos563Struct.C6_inequality" \
  --theorem "Erdos563Struct.F_gt_of_subcritical" \
  --theorem "Erdos563Struct.F_gt_of_delta" \
  --theorem "Erdos563Struct.F_gt_of_floor_two_delta" \
  --theorem "Erdos563Struct.window_shift" \
  --theorem "Erdos563Struct.card_lt_choose_of_window" \
  --theorem "Erdos563Struct.leafSize_choose_two_gt" \
  --theorem "Erdos563Struct.leafSize_pred_choose_two_le" \
  --theorem "Erdos563Struct.card_lt_sum_of_window" \
  --theorem "Erdos563Struct.card_lt_two_pow_of_window" \
  --theorem "Erdos563Struct.F_gt_of_shift" \
  --theorem "Erdos563Struct.F_gt_of_sqrt" \
  --theorem "Erdos563Struct.F_ge_log_sqrt" \
  --theorem "Erdos563Struct.F_gt_log_of_alpha" \
  --theorem "Erdos563Struct.erdos_563_shift_bound"
echo "PASS: the gate accepted the 342 declarations (269 theorems of the proof files, 2 bridge theorems, 71 public theorems)"

echo "== 5. the check programs: self-tests, the exact small values for 3 <= n <= 8, chunk independence, the propagation recursion, the v0.2.0, v0.3.0 and v0.4.0 checks"
rc=0
python3 -B tools/erdos563_finite_values.py --self-test > "$tmp/selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] && grep -q "planted violations caught: 8 of 8; controls passed: 8 of 8" "$tmp/selftest.txt" \
  || { cat "$tmp/selftest.txt"; fail "the self-test of erdos563_finite_values.py (exit $rc)"; }
[ "$(grep -c '^VIOLATION' "$tmp/selftest.txt")" -eq 8 ] || fail "the self-test did not report 8 planted violations"
echo "PASS: the self-test of erdos563_finite_values.py rejects its 8 planted violations, 8 controls pass"
python3 -B tools/erdos563_finite_values.py --range --max-n 8 --full-python 7 --procs 4 > "$tmp/range8.txt" 2>/dev/null
cmp "$tmp/range8.txt" data/e563_range_n8.txt
echo "PASS: the exact small values of F(n, alpha) for 3 <= n <= 8 (every colouring of K_n enumerated; the C enumerator cross-checked by pure Python up to n = 7) reproduce data/e563_range_n8.txt byte for byte"
python3 -B tools/erdos563_finite_values.py --range --max-n 7 --full-python 6 --procs 1 > "$tmp/range7_p1.txt" 2>/dev/null
python3 -B tools/erdos563_finite_values.py --range --max-n 7 --full-python 6 --procs 3 > "$tmp/range7_p3.txt" 2>/dev/null
cmp "$tmp/range7_p1.txt" "$tmp/range7_p3.txt"
cmp "$tmp/range7_p1.txt" data/e563_range_n7.txt
echo "PASS: the output does not depend on the number of chunks (--procs 1 and 3 byte-identical; data/e563_range_n7.txt reproduced)"
rc=0
python3 -B tools/e563_scaling_observation.py --self-test > "$tmp/scaling_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] && grep -q "planted violations caught: 1 of 1; controls passed: 1 of 1" "$tmp/scaling_selftest.txt" \
  || { cat "$tmp/scaling_selftest.txt"; fail "the self-test of e563_scaling_observation.py (exit $rc)"; }
echo "PASS: the self-test of e563_scaling_observation.py rejects its planted violation"
python3 -B tools/e563_scaling_observation.py --range > "$tmp/scaling.txt" 2>/dev/null
cmp "$tmp/scaling.txt" data/e563_scaling_observation.txt
echo "PASS: the finite check of the propagation recursion (every odd D with 3 <= D <= 399) reproduces data/e563_scaling_observation.txt; the all-odd-D statement is the Lean theorem erdos_563_uniform_window_bound"
rc=0
python3 -B tools/erdos563_window_death.py --self-test > "$tmp/wd_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] && grep -q "planted violations caught: 13 of 13; controls passed: 13 of 13" "$tmp/wd_selftest.txt" \
  || { cat "$tmp/wd_selftest.txt"; fail "the self-test of erdos563_window_death.py (exit $rc)"; }
[ "$(grep -c '^VIOLATION' "$tmp/wd_selftest.txt")" -eq 13 ] || fail "the self-test did not report 13 planted violations"
echo "PASS: the self-test of erdos563_window_death.py rejects its 13 planted violations, 13 controls pass"
python3 -B tools/erdos563_window_death.py --constants - > "$tmp/wd.txt" 2>/dev/null
cmp "$tmp/wd.txt" data/e563_window_death.txt
echo "PASS: the closed forms of the symmetric window, its exact death size and the exhaustive search for the n = 8 cell reproduce data/e563_window_death.txt"
rc=0
python3 -B tools/erdos563_regimes_variance.py --self-test > "$tmp/variance_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] && grep -q "planted violations caught: 8 of 8; controls passed: 8 of 8" "$tmp/variance_selftest.txt" \
  || { cat "$tmp/variance_selftest.txt"; fail "the self-test of erdos563_regimes_variance.py (exit $rc)"; }
[ "$(grep -c '^VIOLATION' "$tmp/variance_selftest.txt")" -eq 8 ] || fail "the self-test did not report 8 planted violations"
echo "PASS: the self-test of erdos563_regimes_variance.py rejects its 8 planted violations, 8 controls pass"
python3 -B tools/erdos563_regimes_variance.py --constants - > "$tmp/variance.txt" 2>/dev/null
cmp "$tmp/variance.txt" data/e563_regimes_variance.txt
echo "PASS: the symmetry of the propagated symmetric window (3 <= m <= 12, 40 sizes ahead, 3157 steps); the three window regimes with their closed forms and exact death sizes (every symmetric window of size 3 <= m <= 40: 2679 windows, 190 dying, 200 subcritical, 2289 supercritical, no exception); the first and second moments and Cauchy-Schwarz on the degrees (1158 graphs: every graph on n <= 5 vertices and ten seeded random graphs on each size 6 <= n <= 11); the exact two-term identity and its lower bound in their Lean form (the same graphs, every 4 <= j <= n + 2); the two bounds on the variance on real graphs in their true windows (5764 cases, both attained); the final inequality with the true widths of the propagated subcritical windows (m = 10..60, n from 100j to 500j: 2200 cases, right side over left at least 1.608) and under its crude hypotheses (n from 100j to 1000*100j on a sample of widths, with the monotonicity in the widths: 52146 cases, at least 1.603) reproduce data/e563_regimes_variance.txt; the proofs are the Lean theorems of Erdos563/Regimes.lean, Erdos563/Variance.lean and Erdos563/Subcritical.lean"
rc=0
python3 -B tools/erdos563_shift_recursion.py --self-test > "$tmp/shift_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] && grep -q "planted violations caught: 7 of 7; controls passed: 7 of 7" "$tmp/shift_selftest.txt" \
  || { cat "$tmp/shift_selftest.txt"; fail "the self-test of erdos563_shift_recursion.py (exit $rc)"; }
[ "$(grep -c '^VIOLATION' "$tmp/shift_selftest.txt")" -eq 7 ] || fail "the self-test did not report 7 planted violations"
echo "PASS: the self-test of erdos563_shift_recursion.py rejects its 7 planted violations, 7 controls pass"
python3 -B tools/erdos563_shift_recursion.py > "$tmp/shift.txt" 2>/dev/null
cmp "$tmp/shift.txt" data/e563_shift_recursion.txt
echo "PASS: the neighbourhood shift (every graph on n <= 5 vertices and seeded samples at n = 5, 6: 98408 identity cases, 16488 window cases); Erdős–Szekeres on every order up to 6; the closed form of the leaf clique size for x <= 10^4; the leaf bound against the brute-force maxima for every window of size k <= 6 (19 decided, closest f = 5 against 6); the recursion inequality on its exact instance f(5,5,5) = 5 <= 4 + 4 + 1; the admissibility grid (551 reduced fractions with q <= 60, m <= 120: 64047 pairs, 65018 ceilings, the extreme leaf unbounded at 63923 of them); the closed form (65450 cases; strictly below Ramsey in 49740); the sum bound at most the power bound in 6787 cases and strictly smaller in all; reproduce data/e563_shift_recursion.txt; the proofs are the Lean theorems of Erdos563/Shift.lean"

echo "== 6. SHA256SUMS lists every file of the repository with its digest"
python3 -I -B - <<'PY'
import hashlib, os, sys
listed = {}
for line in open("SHA256SUMS", encoding="utf-8"):
    h, rel = line.split(None, 1)
    listed[rel.strip()] = h
on_disk = []
for dp, dns, fns in os.walk("."):
    dns[:] = [d for d in dns if d not in (".git", ".lake", "__pycache__")]
    for fn in fns:
        rel = os.path.relpath(os.path.join(dp, fn), ".")
        if rel != "SHA256SUMS" and fn != ".DS_Store":
            on_disk.append(rel)
missing = sorted(set(on_disk) - set(listed))
extra = sorted(set(listed) - set(on_disk))
bad = [rel for rel, h in listed.items() if os.path.isfile(rel) and hashlib.sha256(open(rel, "rb").read()).hexdigest() != h]
if missing or extra or bad:
    sys.exit("FAIL: SHA256SUMS: missing %s, extra %s, wrong digest %s" % (missing, extra, bad))
print("PASS: every digest in SHA256SUMS matches and it lists all %d files of the repository" % len(on_disk))
PY

echo "RESULT: PASS"
