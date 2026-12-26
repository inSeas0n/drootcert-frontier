/-
  VerifyAxioms — Exhaustive Pure-Init Axiom Audit for DroOtCert
  (`arXiv:2608.03075` + `arXiv:1505.05116`).
  Pins 100% of project-owned public theorems strictly to `<= {propext}`
  (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler).
-/
import DroOtCert

/-- info: 'DroOtCert.drootcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.drootcert_frontier_complete_pack
/-- info: 'DroOtCert.BestResponseGap.thm4_distributional_best_response_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.thm4_distributional_best_response_gap
/-- info: 'DroOtCert.BestResponseGap.thm4_divided_gap_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.thm4_divided_gap_bound
/-- info: 'DroOtCert.BestResponseGap.remark3_all_Qp_best_response_at_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.remark3_all_Qp_best_response_at_zero
/-- info: 'DroOtCert.BestResponseGap.remark3_exploitable_br_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.remark3_exploitable_br_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot6_pure_br_plus1_explodes_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot6_pure_br_plus1_explodes_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot6_pure_br_minus1_explodes_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot6_pure_br_minus1_explodes_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot5_omitted_oracle_delta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot5_omitted_oracle_delta
/-- info: 'DroOtCert.BestResponseGap.bugcert_ot5_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bugcert_ot5_disproof
/-- info: 'DroOtCert.BestResponseGap.bugcert_ot6_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bugcert_ot6_disproof
/-- info: 'DroOtCert.Compositional.bugcert_all_ten_ot_slots_pass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.bugcert_all_ten_ot_slots_pass
/-- info: 'DroOtCert.Compositional.droOtBugSlots_every_slot_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.droOtBugSlots_every_slot_ok
/-- info: 'DroOtCert.Compositional.drootcert_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.drootcert_five_pillar_crown
/-- info: 'DroOtCert.DualSupportTightness.fenchel_conjugate_weak_duality_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.fenchel_conjugate_weak_duality_general
/-- info: 'DroOtCert.DualSupportTightness.remark2_two_step_recovery_trap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.remark2_two_step_recovery_trap
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_geometry_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_geometry_verified
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal
/-- info: 'DroOtCert.DualSupportTightness.bug_ot7_two_step_recovery_inflates_risk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bug_ot7_two_step_recovery_inflates_risk
/-- info: 'DroOtCert.DualSupportTightness.bug_ot8_four_atom_strictly_suboptimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bug_ot8_four_atom_strictly_suboptimal
/-- info: 'DroOtCert.DualSupportTightness.bugcert_ot7_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bugcert_ot7_disproof
/-- info: 'DroOtCert.DualSupportTightness.bugcert_ot8_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bugcert_ot8_disproof
/-- info: 'DroOtCert.KnapsackCompression.knapsack_elimination_obj_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.knapsack_elimination_obj_eqv
/-- info: 'DroOtCert.KnapsackCompression.knapsack_elimination_feasible_and_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.knapsack_elimination_feasible_and_box
/-- info: 'DroOtCert.KnapsackCompression.activeAtomCount_eq_len_add_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.activeAtomCount_eq_len_add_frac
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_length
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_fracCount_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_fracCount_le_one
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_active_atoms_le_n_plus_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_active_atoms_le_n_plus_1
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_boxFeasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_boxFeasible
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_cost_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_cost_le
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible
/-- info: 'DroOtCert.KnapsackCompression.bug_ot3_unnormalized_split_breaks_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot3_unnormalized_split_breaks_eqv
/-- info: 'DroOtCert.KnapsackCompression.bug_ot4_raw_gain_sort_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot4_raw_gain_sort_suboptimal
/-- info: 'DroOtCert.KnapsackCompression.bug_ot4_two_fractional_exceeds_n_plus_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot4_two_fractional_exceeds_n_plus_1
/-- info: 'DroOtCert.KnapsackCompression.bugcert_ot3_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bugcert_ot3_disproof
/-- info: 'DroOtCert.KnapsackCompression.bugcert_ot4_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bugcert_ot4_disproof
/-- info: 'DroOtCert.OTDualityAndCVaR.kantorovich_weak_duality_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.kantorovich_weak_duality_general
/-- info: 'DroOtCert.OTDualityAndCVaR.everett_eps_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.everett_eps_optimality
/-- info: 'DroOtCert.OTDualityAndCVaR.mean_cvar_eq50_reformulation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.mean_cvar_eq50_reformulation
/-- info: 'DroOtCert.OTDualityAndCVaR.holder_and_simplex_floor_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.holder_and_simplex_floor_general
/-- info: 'DroOtCert.OTDualityAndCVaR.equal_weight_unique_attainment' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.equal_weight_unique_attainment
/-- info: 'DroOtCert.OTDualityAndCVaR.bug_ot1_neg_lambda_breaks_duality' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bug_ot1_neg_lambda_breaks_duality
/-- info: 'DroOtCert.OTDualityAndCVaR.bug_ot2_wrong_b2_breaks_eq50' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bug_ot2_wrong_b2_breaks_eq50
/-- info: 'DroOtCert.OTDualityAndCVaR.bugcert_ot1_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bugcert_ot1_disproof
/-- info: 'DroOtCert.OTDualityAndCVaR.bugcert_ot2_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bugcert_ot2_disproof
/-- info: 'DroOtCert.RatQBridge.int_le_or_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_le_or_lt
/-- info: 'DroOtCert.RatQBridge.int_lt_or_eq_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_lt_or_eq_of_le
/-- info: 'DroOtCert.RatQBridge.int_not_le_imp_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_not_le_imp_lt
/-- info: 'DroOtCert.RatQBridge.int_sub_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_sub_le_sub
/-- info: 'DroOtCert.RatQBridge.int_neg_lt_zero_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_neg_lt_zero_of_pos
/-- info: 'DroOtCert.RatQBridge.int_pos_of_neg_lt_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_pos_of_neg_lt_zero
/-- info: 'DroOtCert.RatQBridge.int_sq_pos_of_ne_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.int_sq_pos_of_ne_zero
/-- info: 'DroOtCert.RatQBridge.ratq_le_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_of_eqv_left
/-- info: 'DroOtCert.RatQBridge.ratq_le_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_of_eqv_right
/-- info: 'DroOtCert.RatQBridge.ratq_lt_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_lt_of_eqv_left
/-- info: 'DroOtCert.RatQBridge.ratq_lt_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_lt_of_eqv_right
/-- info: 'DroOtCert.RatQBridge.ratq_le_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_total
/-- info: 'DroOtCert.RatQBridge.ratq_lt_or_eqv_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_lt_or_eqv_of_le
/-- info: 'DroOtCert.RatQBridge.ratq_neg_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_eqv_congr
/-- info: 'DroOtCert.RatQBridge.ratq_sub_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_eqv_congr
/-- info: 'DroOtCert.RatQBridge.ratq_mul_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_zero_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_zero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_zero_mul_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_neg_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_neg_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_zero_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_sub_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_self_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_add_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_add_neg_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_add_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_add_self_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_add_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_sub_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_sub_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_zero_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_zero_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_zero_sub_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_sub_add_cancel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_add_cancel_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_add_sub_cancel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_add_sub_cancel_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_mul_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_neg_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_neg_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_mul_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_mul_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_sub_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_sub_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_mul_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_sub_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_le_sub
/-- info: 'DroOtCert.RatQBridge.ratq_sub_nonneg_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_nonneg_of_le
/-- info: 'DroOtCert.RatQBridge.ratq_le_of_sub_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_of_sub_nonneg
/-- info: 'DroOtCert.RatQBridge.ratq_sub_pos_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_pos_of_lt
/-- info: 'DroOtCert.RatQBridge.ratq_lt_of_sub_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_lt_of_sub_pos
/-- info: 'DroOtCert.RatQBridge.ratq_le_sub_of_add_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_sub_of_add_le
/-- info: 'DroOtCert.RatQBridge.ratq_add_le_of_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_add_le_of_le_sub
/-- info: 'DroOtCert.RatQBridge.ratq_sub_le_of_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sub_le_of_le_add
/-- info: 'DroOtCert.RatQBridge.ratq_le_add_of_sub_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_add_of_sub_le
/-- info: 'DroOtCert.RatQBridge.ratq_le_of_mul_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_of_mul_pos_right
/-- info: 'DroOtCert.RatQBridge.ratq_le_of_mul_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_of_mul_pos_left
/-- info: 'DroOtCert.RatQBridge.ratq_eqv_of_mul_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_eqv_of_mul_pos_right
/-- info: 'DroOtCert.RatQBridge.ratq_mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_pos
/-- info: 'DroOtCert.RatQBridge.ratq_divPos_mul_cancel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_divPos_mul_cancel_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_mul_divPos_cancel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_divPos_cancel_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_divPos_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_divPos_pos
/-- info: 'DroOtCert.RatQBridge.ratq_ofNat_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_ofNat_pos
/-- info: 'DroOtCert.RatQBridge.ratq_ofNat_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_ofNat_add_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_ofNat_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_ofNat_mul_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_two_mul_half_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_two_mul_half_eqv
/-- info: 'DroOtCert.RatQBridge.ratq_le_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_le_abs
/-- info: 'DroOtCert.RatQBridge.ratq_neg_le_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_neg_le_abs
/-- info: 'DroOtCert.RatQBridge.ratq_sq_pos_of_not_eqv_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_sq_pos_of_not_eqv_zero
/-- info: 'DroOtCert.RatQBridge.ratq_add_lt_add_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_add_lt_add_of_le_of_lt
/-- info: 'DroOtCert.RatQBridge.ratq_maxQ_le_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_maxQ_le_of_le
/-- info: 'DroOtCert.RatQBridge.ratq_maxQ_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_maxQ_eqv_left
/-- info: 'DroOtCert.RatQBridge.ratq_maxQ_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_maxQ_eqv_right
/-- info: 'DroOtCert.RatQBridge.ratq_mul_maxQ_nonneg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.ratq_mul_maxQ_nonneg_left
/-- info: 'DroOtCert.RatQBridge.sumFinQ_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_zero
/-- info: 'DroOtCert.RatQBridge.sumFinQ_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_succ
/-- info: 'DroOtCert.RatQBridge.sumFinQ_congr_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_congr_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_le_of_pointwise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_le_of_pointwise
/-- info: 'DroOtCert.RatQBridge.sumFinQ_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_add_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_neg_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_sub_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_scale_left_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_scale_left_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_scale_right_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_scale_right_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_const_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_const_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_le_mul_card' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_le_mul_card
/-- info: 'DroOtCert.RatQBridge.sumFinQ_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_nonneg
/-- info: 'DroOtCert.RatQBridge.sumFinQ_swap_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_swap_eqv
/-- info: 'DroOtCert.RatQBridge.sumFinQ_ofInt_eqv_finSum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_ofInt_eqv_finSum
/-- info: 'DroOtCert.RatQBridge.sumFinQ_ofInt_eqv_linAlg_sumFin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.RatQBridge.sumFinQ_ofInt_eqv_linAlg_sumFin
/-- info: 'DroOtCert.Spec.mkDroGoldenRow_expected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Spec.mkDroGoldenRow_expected
/-- info: 'DroOtCert.Spec.mkDroGoldenRow_cat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Spec.mkDroGoldenRow_cat
/-- info: 'DroOtCert.TangentCompressionAndGate.thm5_restricted_dual_gap_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm5_restricted_dual_gap_mono
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse
/-- info: 'DroOtCert.TangentCompressionAndGate.checkDroGate_iff_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.checkDroGate_iff_spec
/-- info: 'DroOtCert.TangentCompressionAndGate.bug_ot10_excess_atoms_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.bug_ot10_excess_atoms_rejected
/-- info: 'DroOtCert.TangentCompressionAndGate.bug_ot10_transport_breach_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.bug_ot10_transport_breach_rejected
/-- info: 'DroOtCert.TangentCompressionAndGate.bugcert_ot9_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.bugcert_ot9_disproof
/-- info: 'DroOtCert.TangentCompressionAndGate.bugcert_ot10_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.bugcert_ot10_disproof
