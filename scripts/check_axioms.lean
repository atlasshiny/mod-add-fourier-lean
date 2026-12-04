import ModAddFourierLean

-- Core definitions (check that definitions themselves elaborate cleanly and have no stray axioms)
#print axioms ModAddFourierLean.freqAngle
#print axioms ModAddFourierLean.fourierLogit
#print axioms ModAddFourierLean.HasStrictMargin
#print axioms ModAddFourierLean.HasMarginAtLeast

-- Tier 1 theorems
#print axioms ModAddFourierLean.fourierLogit_eq_sum_cos_sub
#print axioms ModAddFourierLean.fourierLogit_at_sum
#print axioms ModAddFourierLean.fourierLogit_hasStrictMargin
#print axioms ModAddFourierLean.fourierLogit_hasMarginAtLeast

-- Tier 2a weighted-frequency results
#print axioms ModAddFourierLean.Tier2.weightedLogit_at_sum
#print axioms ModAddFourierLean.Tier2.weightedLogit_hasStrictMargin
#print axioms ModAddFourierLean.Tier2.weightedLogit_hasMarginAtLeast
#print axioms ModAddFourierLean.Tier2.weightedLogit_exists_positiveMargin
#print axioms ModAddFourierLean.Tier2.weightedLogit_negative_weight_wrong_wins

-- Tier 2b ablation results
#print axioms ModAddFourierLean.Tier2.ablatedLogit_gap_change_abs_le
#print axioms ModAddFourierLean.Tier2.ablatedLogit_hasMarginAtLeast
#print axioms ModAddFourierLean.Tier2.ablatedLogit_hasStrictMargin_of_budget
#print axioms ModAddFourierLean.Tier2.ablatedLogit_empty
#print axioms ModAddFourierLean.Tier2.ablatedLogit_empty_not_hasStrictMargin

-- Tier 3 asymptotic, exact margin, and leakage results
#print axioms ModAddFourierLean.Tier3.one_sub_cos_two_pi_div_p_asymptotic_bound
#print axioms ModAddFourierLean.Tier3.fourierLogit_gap_eq_marginLoss
#print axioms ModAddFourierLean.Tier3.fourierLogit_hasMarginAtLeast_exactMargin
#print axioms ModAddFourierLean.Tier3.not_hasMarginAtLeast_of_lt_exactMargin
#print axioms ModAddFourierLean.Tier3.abs_leakageLogit_gap_le
#print axioms ModAddFourierLean.Tier3.hasStrictMargin_of_exactLeakageBound
#print axioms ModAddFourierLean.Tier3.exactLeakageBound_le_worstCase
#print axioms ModAddFourierLean.Tier3.strictMargin_of_lt_criticalLeakageAmplitude
#print axioms ModAddFourierLean.Tier3.criticalLeakageAmplitude_tight

-- Tier 4 signed-weight characterization
#print axioms ModAddFourierLean.Tier4.unequal_positive_weights_hasStrictMargin
#print axioms ModAddFourierLean.Tier4.signedWeightedLogit_gap_eq_sum
#print axioms ModAddFourierLean.Tier4.signedWeightedLogit_hasStrictMargin_iff
#print axioms ModAddFourierLean.Tier4.exists_mixed_sign_counterexample
#print axioms ModAddFourierLean.Tier4.signedWeightedLogit_hasStrictMargin_of_admissible
