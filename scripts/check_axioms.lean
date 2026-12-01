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
