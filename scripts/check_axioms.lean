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
