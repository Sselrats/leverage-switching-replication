import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapPilot
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (1 / 50)
  costHi := (2001 / 100000)
  pair12 := {
    gainLo := (137662269 / 100000000)
    gainHi := (537747 / 390625)
    shiftedGain := (1376632319 / 1000000000)
    lowerLo := (1875902523 / 2500000000)
    lowerHi := (7503994409 / 10000000000)
    upperLo := (2599248513 / 2000000000)
    upperHi := (12996797059 / 10000000000)
    trialLo := (3751997203 / 5000000000)
    trialHi := (1624530321 / 1250000000)
  }
  pair23 := {
    gainLo := (3661933 / 3125000)
    gainHi := (117182931 / 100000000)
    shiftedGain := (1171829309 / 1000000000)
    lowerLo := (1025365501 / 2500000000)
    lowerHi := (512721947 / 1250000000)
    upperLo := (797417953 / 1000000000)
    upperHi := (996814499 / 1250000000)
    trialLo := (4101775573 / 10000000000)
    trialHi := (7974179533 / 10000000000)
  }
  aBox := ((6516393587 / 10000000000), (1303425091 / 2000000000))
  bBox := ((8527610379 / 10000000000), (1705682033 / 2000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (1 / 25)
  costHi := (4001 / 100000)
  pair12 := {
    gainLo := (27197581 / 20000000)
    gainHi := (135988653 / 100000000)
    shiftedGain := (1359886529 / 1000000000)
    lowerLo := (3458535459 / 5000000000)
    lowerHi := (3458652051 / 5000000000)
    upperLo := (6942739767 / 5000000000)
    upperHi := (433932841 / 312500000)
    trialLo := (6917304099 / 10000000000)
    trialHi := (13885479537 / 10000000000)
  }
  pair23 := {
    gainLo := (115319663 / 100000000)
    gainHi := (28830123 / 25000000)
    shiftedGain := (1153204919 / 1000000000)
    lowerLo := (3613520091 / 10000000000)
    lowerHi := (3613718131 / 10000000000)
    upperLo := (1699921817 / 2000000000)
    upperHi := (132809729 / 156250000)
    trialLo := (225857383 / 625000000)
    trialHi := (16600799 / 19531250)
  }
  aBox := ((1130194461 / 2000000000), (5651264399 / 10000000000))
  bBox := ((9511912991 / 10000000000), (9512258137 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (6069 / 100000)
  costHi := (606901 / 10000000)
  pair12 := {
    gainLo := (6728469 / 5000000)
    gainHi := (13456939 / 10000000)
    shiftedGain := (1345693899 / 1000000000)
    lowerLo := (3253495293 / 5000000000)
    lowerHi := (6506993283 / 10000000000)
    upperLo := (3640797119 / 2500000000)
    upperHi := (2912638619 / 2000000000)
    trialLo := (10167177 / 15625000)
    trialHi := (14563188479 / 10000000000)
  }
  pair23 := {
    gainLo := (28438669 / 25000000)
    gainHi := (56877343 / 50000000)
    shiftedGain := (1137546859 / 1000000000)
    lowerLo := (3259996183 / 10000000000)
    lowerHi := (651999667 / 2000000000)
    upperLo := (355224791 / 400000000)
    upperHi := (8880622087 / 10000000000)
    trialLo := (814999583 / 2500000000)
    trialHi := (4440309889 / 5000000000)
  }
  aBox := ((1032957647 / 2000000000), (103295823 / 200000000))
  bBox := ((10099164971 / 10000000000), (10099168563 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

end ItoPort.ShapeTwoNNOverlapPilot
