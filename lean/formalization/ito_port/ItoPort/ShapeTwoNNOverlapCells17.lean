import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells17
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (4971846023 / 81920000000)
  costHi := (1988784941 / 32768000000)
  pair12 := {
    gainLo := (67284601 / 50000000)
    gainHi := (8410581 / 6250000)
    shiftedGain := (1345692959 / 1000000000)
    lowerLo := (3253471313 / 5000000000)
    lowerHi := (1626741989 / 2500000000)
    upperLo := (14563231867 / 10000000000)
    upperHi := (728163763 / 500000000)
    trialLo := (6506967953 / 10000000000)
    trialHi := (1456323187 / 1000000000)
  }
  pair23 := {
    gainLo := (1421931 / 1250000)
    gainHi := (56877291 / 50000000)
    shiftedGain := (1137545819 / 1000000000)
    lowerLo := (3259954067 / 10000000000)
    lowerHi := (3259975987 / 10000000000)
    upperLo := (8880643789 / 10000000000)
    upperHi := (555041709 / 625000000)
    trialLo := (203748499 / 625000000)
    trialHi := (555040237 / 625000000)
  }
  aBox := ((1291183447 / 2500000000), (1291190581 / 2500000000))
  bBox := ((10099200503 / 10000000000), (10099235679 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (1988784941 / 32768000000)
  costHi := (2486039341 / 40960000000)
  pair12 := {
    gainLo := (16821139 / 12500000)
    gainHi := (26913841 / 20000000)
    shiftedGain := (1345692049 / 1000000000)
    lowerLo := (6506918377 / 10000000000)
    lowerHi := (3253471719 / 5000000000)
    upperLo := (910204617 / 625000000)
    upperHi := (14563316803 / 10000000000)
    trialLo := (1301388687 / 2000000000)
    trialHi := (116506191 / 80000000)
  }
  pair23 := {
    gainLo := (113754381 / 100000000)
    gainHi := (113754483 / 100000000)
    shiftedGain := (1137544829 / 1000000000)
    lowerLo := (1629966397 / 5000000000)
    lowerHi := (651990943 / 2000000000)
    upperLo := (1110083331 / 1250000000)
    upperHi := (8880690203 / 10000000000)
    trialLo := (407494339 / 1250000000)
    trialHi := (8880666651 / 10000000000)
  }
  aBox := ((5164706273 / 10000000000), (645591833 / 1250000000))
  bBox := ((50496173 / 50000000), (2524817399 / 2500000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (2486039341 / 40960000000)
  costHi := (9944390023 / 163840000000)
  pair12 := {
    gainLo := (67284511 / 50000000)
    gainHi := (26913823 / 20000000)
    shiftedGain := (1345691149 / 1000000000)
    lowerLo := (6506894129 / 10000000000)
    lowerHi := (6506919189 / 10000000000)
    upperLo := (1820414427 / 1250000000)
    upperHi := (14563358347 / 10000000000)
    trialLo := (3253459593 / 5000000000)
    trialHi := (14563315419 / 10000000000)
  }
  pair23 := {
    gainLo := (56877141 / 50000000)
    gainHi := (7109649 / 6250000)
    shiftedGain := (1137543839 / 1000000000)
    lowerLo := (1629955761 / 5000000000)
    lowerHi := (1629966721 / 5000000000)
    upperLo := (2220172377 / 2500000000)
    upperHi := (4440356531 / 5000000000)
    trialLo := (3259933439 / 10000000000)
    trialHi := (8880689511 / 10000000000)
  }
  aBox := ((5164678759 / 10000000000), (103294143 / 200000000))
  bBox := ((2524817129 / 2500000000), (10099303513 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (9944390023 / 163840000000)
  costHi := (4972311341 / 81920000000)
  pair12 := {
    gainLo := (134568931 / 100000000)
    gainHi := (5382761 / 4000000)
    shiftedGain := (1345690249 / 1000000000)
    lowerLo := (6506869611 / 10000000000)
    lowerHi := (325344747 / 500000000)
    upperLo := (14563356959 / 10000000000)
    upperHi := (455106261 / 312500000)
    trialLo := (6506894937 / 10000000000)
    trialHi := (7281678481 / 5000000000)
  }
  pair23 := {
    gainLo := (113754183 / 100000000)
    gainHi := (22750857 / 20000000)
    shiftedGain := (1137542849 / 1000000000)
    lowerLo := (3259890249 / 10000000000)
    lowerHi := (3259912169 / 10000000000)
    upperLo := (8880712367 / 10000000000)
    upperHi := (8880735921 / 10000000000)
    trialLo := (1629956083 / 5000000000)
    trialHi := (888071237 / 1000000000)
  }
  aBox := ((51646511 / 100000000), (1291169909 / 2500000000))
  bBox := ((10099302433 / 10000000000), (1262417201 / 1250000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (4972311341 / 81920000000)
  costHi := (9944855341 / 163840000000)
  pair12 := {
    gainLo := (134568841 / 100000000)
    gainHi := (67284467 / 50000000)
    shiftedGain := (1345689339 / 1000000000)
    lowerLo := (3253422681 / 5000000000)
    lowerHi := (3253435211 / 5000000000)
    upperLo := (3640849741 / 2500000000)
    upperHi := (2912688379 / 2000000000)
    trialLo := (6506870419 / 10000000000)
    trialHi := (14563398967 / 10000000000)
  }
  pair23 := {
    gainLo := (113754083 / 100000000)
    gainHi := (56877093 / 50000000)
    shiftedGain := (1137541859 / 1000000000)
    lowerLo := (1629934381 / 5000000000)
    lowerHi := (3259890897 / 10000000000)
    upperLo := (4440367613 / 5000000000)
    upperHi := (8880759011 / 10000000000)
    trialLo := (1629945447 / 5000000000)
    trialHi := (8880735229 / 10000000000)
  }
  aBox := ((5164623441 / 10000000000), (5164651977 / 10000000000))
  bBox := ((631208533 / 625000000), (10099371703 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (9944855341 / 163840000000)
  costHi := (607 / 10000)
  pair12 := {
    gainLo := (134568751 / 100000000)
    gainHi := (33642211 / 25000000)
    shiftedGain := (1345688439 / 1000000000)
    lowerLo := (3253410557 / 5000000000)
    lowerHi := (3253423087 / 5000000000)
    upperLo := (14563440507 / 10000000000)
    upperHi := (7281741719 / 5000000000)
    trialLo := (6506846171 / 10000000000)
    trialHi := (1456344051 / 1000000000)
  }
  pair23 := {
    gainLo := (888703 / 781250)
    gainHi := (56877043 / 50000000)
    shiftedGain := (1137540859 / 1000000000)
    lowerLo := (325984749 / 1000000000)
    lowerHi := (325986941 / 1000000000)
    upperLo := (1776151663 / 2000000000)
    upperHi := (8880781869 / 10000000000)
    trialLo := (3259869407 / 10000000000)
    trialHi := (4440379159 / 5000000000)
  }
  aBox := ((5164595929 / 10000000000), (2582312159 / 5000000000))
  bBox := ((78901333 / 78125000), (10099405619 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (4971846023 / 81920000000) (607 / 10000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered)))))

end ItoPort.ShapeTwoNNOverlapCells17
