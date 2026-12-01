import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells13
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (1234062299 / 20480000000)
  costHi := (617147479 / 10240000000)
  pair12 := {
    gainLo := (33649061 / 25000000)
    gainHi := (134596971 / 100000000)
    shiftedGain := (1345969709 / 1000000000)
    lowerLo := (3257118751 / 5000000000)
    lowerHi := (3257216933 / 5000000000)
    upperLo := (1455044993 / 1000000000)
    upperHi := (14550785889 / 10000000000)
    trialLo := (6514433863 / 10000000000)
    trialHi := (14550449933 / 10000000000)
  }
  pair23 := {
    gainLo := (22756837 / 20000000)
    gainHi := (14223123 / 12500000)
    shiftedGain := (1137849839 / 1000000000)
    lowerLo := (408292777 / 1250000000)
    lowerHi := (204157137 / 625000000)
    upperLo := (8873617471 / 10000000000)
    upperHi := (8873802299 / 10000000000)
    trialLo := (3266514189 / 10000000000)
    trialHi := (4436808737 / 5000000000)
  }
  aBox := ((2586504923 / 5000000000), (323327051 / 625000000))
  bBox := ((40355051 / 40000000), (10089037407 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (617147479 / 10240000000)
  costHi := (1234527617 / 20480000000)
  pair12 := {
    gainLo := (134595519 / 100000000)
    gainHi := (134596247 / 100000000)
    shiftedGain := (1345962469 / 1000000000)
    lowerLo := (3257020847 / 5000000000)
    lowerHi := (1302847663 / 2000000000)
    upperLo := (29101569 / 20000000)
    upperHi := (14551120911 / 10000000000)
    trialLo := (814279789 / 1250000000)
    trialHi := (14550784503 / 10000000000)
  }
  pair23 := {
    gainLo := (113783389 / 100000000)
    gainHi := (28446047 / 25000000)
    shiftedGain := (1137841879 / 1000000000)
    lowerLo := (204135681 / 625000000)
    lowerHi := (653268573 / 2000000000)
    upperLo := (4436900801 / 5000000000)
    upperHi := (443699321 / 500000000)
    trialLo := (1633171431 / 5000000000)
    trialHi := (1774760321 / 2000000000)
  }
  aBox := ((323299227 / 625000000), (2586505363 / 5000000000))
  bBox := ((2522259081 / 2500000000), (504465557 / 500000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (1234527617 / 20480000000)
  costHi := (308690069 / 5120000000)
  pair12 := {
    gainLo := (26918959 / 20000000)
    gainHi := (67297761 / 50000000)
    shiftedGain := (1345955219 / 1000000000)
    lowerLo := (814230771 / 1250000000)
    lowerHi := (6514042507 / 10000000000)
    upperLo := (14551119521 / 10000000000)
    upperHi := (727572773 / 500000000)
    trialLo := (814255313 / 1250000000)
    trialHi := (3637779881 / 2500000000)
  }
  pair23 := {
    gainLo := (113782593 / 100000000)
    gainHi := (3555731 / 3125000)
    shiftedGain := (1137833919 / 1000000000)
    lowerLo := (3265999583 / 10000000000)
    lowerHi := (408271443 / 1250000000)
    upperLo := (8873985723 / 10000000000)
    upperHi := (8874170533 / 10000000000)
    trialLo := (3266171541 / 10000000000)
    trialHi := (4436992863 / 5000000000)
  }
  aBox := ((1034513117 / 2000000000), (5172788511 / 10000000000))
  bBox := ((10089310057 / 10000000000), (10089584671 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (308690069 / 5120000000)
  costHi := (246998587 / 4096000000)
  pair12 := {
    gainLo := (13459407 / 10000000)
    gainHi := (67297399 / 50000000)
    shiftedGain := (1345947979 / 1000000000)
    lowerLo := (3256825193 / 5000000000)
    lowerHi := (3256923491 / 5000000000)
    upperLo := (14551454071 / 10000000000)
    upperHi := (7275895231 / 5000000000)
    trialLo := (6513846979 / 10000000000)
    trialHi := (7275727037 / 5000000000)
  }
  pair23 := {
    gainLo := (113781797 / 100000000)
    gainHi := (28445649 / 25000000)
    shiftedGain := (1137825959 / 1000000000)
    lowerLo := (1632914139 / 5000000000)
    lowerHi := (408250029 / 1250000000)
    upperLo := (2218542459 / 2500000000)
    upperHi := (8874354637 / 10000000000)
    trialLo := (3266000229 / 10000000000)
    trialHi := (8874169839 / 10000000000)
  }
  aBox := ((2586171707 / 5000000000), (80821351 / 156250000))
  bBox := ((2522395897 / 2500000000), (10089858361 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (246998587 / 4096000000)
  costHi := (617612797 / 10240000000)
  pair12 := {
    gainLo := (67296673 / 50000000)
    gainHi := (134594073 / 100000000)
    shiftedGain := (1345940729 / 1000000000)
    lowerLo := (3256727443 / 5000000000)
    lowerHi := (6513651199 / 10000000000)
    upperLo := (909486817 / 625000000)
    upperHi := (14552124991 / 10000000000)
    trialLo := (1628412799 / 2500000000)
    trialHi := (582071563 / 400000000)
  }
  pair23 := {
    gainLo := (56890501 / 50000000)
    gainHi := (568909 / 500000)
    shiftedGain := (1137817999 / 1000000000)
    lowerLo := (816414299 / 2500000000)
    lowerHi := (3265828927 / 10000000000)
    upperLo := (443717697 / 500000000)
    upperHi := (8874538501 / 10000000000)
    trialLo := (816457231 / 2500000000)
    trialHi := (8874353943 / 10000000000)
  }
  aBox := ((1293030389 / 2500000000), (5172344293 / 10000000000))
  bBox := ((5044928639 / 5000000000), (1009013167 / 1000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (617612797 / 10240000000)
  costHi := (1235458253 / 20480000000)
  pair12 := {
    gainLo := (67296311 / 50000000)
    gainHi := (134593349 / 100000000)
    shiftedGain := (1345933489 / 1000000000)
    lowerLo := (6513259399 / 10000000000)
    lowerHi := (6513455699 / 10000000000)
    upperLo := (7276061801 / 5000000000)
    upperHi := (14552459511 / 10000000000)
    trialLo := (407090981 / 625000000)
    trialHi := (2910424721 / 2000000000)
  }
  pair23 := {
    gainLo := (56890103 / 50000000)
    gainHi := (22756201 / 20000000)
    shiftedGain := (1137810049 / 1000000000)
    lowerLo := (3265485907 / 10000000000)
    lowerHi := (653131569 / 2000000000)
    upperLo := (2218634451 / 2500000000)
    upperHi := (8874722587 / 10000000000)
    trialLo := (1632828921 / 5000000000)
    trialHi := (8874537807 / 10000000000)
  }
  aBox := ((2585949787 / 5000000000), (1034424487 / 2000000000))
  bBox := ((10090130587 / 10000000000), (10090405137 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (1235458253 / 20480000000)
  costHi := (38615341 / 640000000)
  pair12 := {
    gainLo := (67295949 / 50000000)
    gainHi := (1076741 / 800000)
    shiftedGain := (1345926249 / 1000000000)
    lowerLo := (260522557 / 400000000)
    lowerHi := (1628315053 / 2500000000)
    upperLo := (7276229061 / 5000000000)
    upperHi := (14552794021 / 10000000000)
    trialLo := (6513260209 / 10000000000)
    trialHi := (23283933 / 16000000)
  }
  pair23 := {
    gainLo := (11377941 / 10000000)
    gainHi := (113780209 / 100000000)
    shiftedGain := (1137802089 / 1000000000)
    lowerLo := (51020541 / 156250000)
    lowerHi := (653097311 / 2000000000)
    upperLo := (887472189 / 1000000000)
    upperHi := (1109363333 / 1250000000)
    trialLo := (408185819 / 1250000000)
    trialHi := (8874721893 / 10000000000)
  }
  aBox := ((5171677613 / 10000000000), (5171900453 / 10000000000))
  bBox := ((2018080811 / 2000000000), (1261334823 / 1250000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (38615341 / 640000000)
  costHi := (1235923571 / 20480000000)
  pair12 := {
    gainLo := (67295587 / 50000000)
    gainHi := (134591901 / 100000000)
    shiftedGain := (1345919009 / 1000000000)
    lowerLo := (6512868463 / 10000000000)
    lowerHi := (3256532369 / 5000000000)
    upperLo := (1819099079 / 1250000000)
    upperHi := (14553128521 / 10000000000)
    trialLo := (1302612947 / 2000000000)
    trialHi := (2910558527 / 2000000000)
  }
  pair23 := {
    gainLo := (22755723 / 20000000)
    gainHi := (113779413 / 100000000)
    shiftedGain := (1137794129 / 1000000000)
    lowerLo := (653028713 / 2000000000)
    lowerHi := (3265315273 / 10000000000)
    upperLo := (554681623 / 625000000)
    upperHi := (4437545251 / 5000000000)
    trialLo := (326531527 / 1000000000)
    trialHi := (8874905971 / 10000000000)
  }
  aBox := ((5171455819 / 10000000000), (1292919623 / 2500000000))
  bBox := ((10090677501 / 10000000000), (10090951829 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (1235923571 / 20480000000)
  costHi := (123615623 / 2048000000)
  pair12 := {
    gainLo := (134590449 / 100000000)
    gainHi := (134591177 / 100000000)
    shiftedGain := (1345911769 / 1000000000)
    lowerLo := (814084093 / 1250000000)
    lowerHi := (1628217319 / 2500000000)
    upperLo := (3638281783 / 2500000000)
    upperHi := (14553463473 / 10000000000)
    trialLo := (6512869273 / 10000000000)
    trialHi := (2910625427 / 2000000000)
  }
  pair23 := {
    gainLo := (113777819 / 100000000)
    gainHi := (56889309 / 50000000)
    shiftedGain := (1137786179 / 1000000000)
    lowerLo := (1632486149 / 5000000000)
    lowerHi := (1632572107 / 5000000000)
    upperLo := (1775017961 / 2000000000)
    upperHi := (4437637281 / 5000000000)
    trialLo := (3265144211 / 10000000000)
    trialHi := (554693113 / 625000000)
  }
  aBox := ((1292808439 / 2500000000), (2585728349 / 5000000000))
  bBox := ((5045475373 / 5000000000), (2522806353 / 2500000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (123615623 / 2048000000)
  costHi := (1236388889 / 20480000000)
  pair12 := {
    gainLo := (5383589 / 4000000)
    gainHi := (33647613 / 25000000)
    shiftedGain := (1345904519 / 1000000000)
    lowerLo := (1628119327 / 2500000000)
    lowerHi := (6512673557 / 10000000000)
    upperLo := (3638365521 / 2500000000)
    upperHi := (14553797953 / 10000000000)
    trialLo := (3256336777 / 5000000000)
    trialHi := (14553462087 / 10000000000)
  }
  pair23 := {
    gainLo := (888883 / 781250)
    gainHi := (56888911 / 50000000)
    shiftedGain := (1137778219 / 1000000000)
    lowerLo := (1632400627 / 5000000000)
    lowerHi := (3264972947 / 10000000000)
    upperLo := (1775054773 / 2000000000)
    upperHi := (8875458381 / 10000000000)
    trialLo := (204060809 / 625000000)
    trialHi := (2218818467 / 2500000000)
  }
  aBox := ((1034202401 / 2000000000), (1034246927 / 2000000000))
  bBox := ((1009122433 / 1000000000), (5045749307 / 5000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (1236388889 / 20480000000)
  costHi := (2473010437 / 40960000000)
  pair12 := {
    gainLo := (134589363 / 100000000)
    gainHi := (4205929 / 3125000)
    shiftedGain := (1345897279 / 1000000000)
    lowerLo := (1302475919 / 2000000000)
    lowerHi := (6512478121 / 10000000000)
    upperLo := (3638449141 / 2500000000)
    upperHi := (1455396519 / 1000000000)
    trialLo := (3256239059 / 5000000000)
    trialHi := (14553796567 / 10000000000)
  }
  pair23 := {
    gainLo := (56888313 / 50000000)
    gainHi := (113777027 / 100000000)
    shiftedGain := (1137770269 / 1000000000)
    lowerLo := (3264715627 / 10000000000)
    lowerHi := (3264801903 / 10000000000)
    upperLo := (1775091537 / 2000000000)
    upperHi := (2218887601 / 2500000000)
    trialLo := (32648019 / 100000000)
    trialHi := (1109432211 / 1250000000)
  }
  aBox := ((1034180213 / 2000000000), (1292753221 / 2500000000))
  bBox := ((2522874383 / 2500000000), (5045817649 / 5000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (2473010437 / 40960000000)
  costHi := (309155387 / 5120000000)
  pair12 := {
    gainLo := (134589001 / 100000000)
    gainHi := (67294683 / 50000000)
    shiftedGain := (1345893659 / 1000000000)
    lowerLo := (1302456377 / 2000000000)
    lowerHi := (814047551 / 1250000000)
    upperLo := (14553963801 / 10000000000)
    upperHi := (1819266553 / 1250000000)
    trialLo := (1302476081 / 2000000000)
    trialHi := (3638490951 / 2500000000)
  }
  pair23 := {
    gainLo := (113776229 / 100000000)
    gainHi := (113776629 / 100000000)
    shiftedGain := (1137766289 / 1000000000)
    lowerLo := (1632315109 / 5000000000)
    lowerHi := (816179069 / 2500000000)
    upperLo := (8875549707 / 10000000000)
    upperHi := (554727637 / 625000000)
    trialLo := (3264716273 / 10000000000)
    trialHi := (887554971 / 1000000000)
  }
  aBox := ((1292697569 / 2500000000), (646362743 / 1250000000))
  bBox := ((2018326843 / 2000000000), (2522942949 / 2500000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (309155387 / 5120000000)
  costHi := (494695151 / 8192000000)
  pair12 := {
    gainLo := (134588639 / 100000000)
    gainHi := (33647251 / 25000000)
    shiftedGain := (1345890039 / 1000000000)
    lowerLo := (3256092089 / 5000000000)
    lowerHi := (3256141349 / 5000000000)
    upperLo := (2910826207 / 2000000000)
    upperHi := (2910859931 / 2000000000)
    trialLo := (1302456539 / 2000000000)
    trialHi := (7277065519 / 5000000000)
  }
  pair23 := {
    gainLo := (113775831 / 100000000)
    gainHi := (14222029 / 12500000)
    shiftedGain := (1137762319 / 1000000000)
    lowerLo := (652908919 / 2000000000)
    lowerHi := (1632315433 / 5000000000)
    upperLo := (1109455187 / 1250000000)
    upperHi := (887573421 / 1000000000)
    trialLo := (3264630863 / 10000000000)
    trialHi := (8875641499 / 10000000000)
  }
  aBox := ((5170679347 / 10000000000), (1034158231 / 2000000000))
  bBox := ((10091770713 / 10000000000), (2522977117 / 2500000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (494695151 / 8192000000)
  costHi := (1236854207 / 20480000000)
  pair12 := {
    gainLo := (134588277 / 100000000)
    gainHi := (67294321 / 50000000)
    shiftedGain := (1345886419 / 1000000000)
    lowerLo := (3256043237 / 5000000000)
    lowerHi := (6512184991 / 10000000000)
    upperLo := (7277149133 / 5000000000)
    upperHi := (3638616721 / 2500000000)
    trialLo := (1628046247 / 2500000000)
    trialHi := (14554298269 / 10000000000)
  }
  pair23 := {
    gainLo := (113775433 / 100000000)
    gainHi := (56887917 / 50000000)
    shiftedGain := (1137758339 / 1000000000)
    lowerLo := (1632229487 / 5000000000)
    lowerHi := (3264545243 / 10000000000)
    upperLo := (8875733513 / 10000000000)
    upperHi := (4437913113 / 5000000000)
    trialLo := (81613631 / 250000000)
    trialHi := (2218933379 / 2500000000)
  }
  aBox := ((5170568423 / 10000000000), (2585340113 / 5000000000))
  bBox := ((5045953693 / 5000000000), (2018409027 / 2000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (1236854207 / 20480000000)
  costHi := (2473941073 / 40960000000)
  pair12 := {
    gainLo := (26917583 / 20000000)
    gainHi := (3364707 / 2500000)
    shiftedGain := (1345882799 / 1000000000)
    lowerLo := (3255994387 / 5000000000)
    lowerHi := (6512087287 / 10000000000)
    upperLo := (2910893099 / 2000000000)
    upperHi := (14554634111 / 10000000000)
    trialLo := (1628021821 / 2500000000)
    trialHi := (7277232749 / 5000000000)
  }
  pair23 := {
    gainLo := (28443759 / 25000000)
    gainHi := (28443859 / 25000000)
    shiftedGain := (1137754359 / 1000000000)
    lowerLo := (3264373569 / 10000000000)
    lowerHi := (1632229811 / 5000000000)
    upperLo := (8875825529 / 10000000000)
    upperHi := (1109489751 / 1250000000)
    trialLo := (3264459619 / 10000000000)
    trialHi := (2218956383 / 2500000000)
  }
  aBox := ((103409153 / 200000000), (5170569301 / 10000000000))
  bBox := ((10092044053 / 10000000000), (10092181617 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (2473941073 / 40960000000)
  costHi := (618543433 / 10240000000)
  pair12 := {
    gainLo := (67293777 / 50000000)
    gainHi := (67293959 / 50000000)
    shiftedGain := (1345879179 / 1000000000)
    lowerLo := (3255945673 / 5000000000)
    lowerHi := (3255994793 / 5000000000)
    upperLo := (7277316361 / 5000000000)
    upperHi := (14554800873 / 10000000000)
    trialLo := (6511989583 / 10000000000)
    trialHi := (582185309 / 400000000)
  }
  pair23 := {
    gainLo := (56887319 / 50000000)
    gainHi := (113775039 / 100000000)
    shiftedGain := (1137750389 / 1000000000)
    lowerLo := (204017997 / 625000000)
    lowerHi := (1632187109 / 5000000000)
    upperLo := (8875917311 / 10000000000)
    upperHi := (8876010019 / 10000000000)
    trialLo := (652874843 / 2000000000)
    trialHi := (4437958657 / 5000000000)
  }
  aBox := ((5170346883 / 10000000000), (5170458529 / 10000000000))
  bBox := ((2018436107 / 2000000000), (5046159047 / 5000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (618543433 / 10240000000)
  costHi := (2474406391 / 40960000000)
  pair12 := {
    gainLo := (16823399 / 12500000)
    gainHi := (134587557 / 100000000)
    shiftedGain := (1345875569 / 1000000000)
    lowerLo := (1627948413 / 2500000000)
    lowerHi := (6511892159 / 10000000000)
    upperLo := (3638699871 / 2500000000)
    upperHi := (2910993619 / 2000000000)
    trialLo := (1627973039 / 2500000000)
    trialHi := (14554799487 / 10000000000)
  }
  pair23 := {
    gainLo := (113774241 / 100000000)
    gainHi := (113774641 / 100000000)
    shiftedGain := (1137746409 / 1000000000)
    lowerLo := (408025319 / 1250000000)
    lowerHi := (3264288601 / 10000000000)
    upperLo := (4438004661 / 5000000000)
    upperHi := (8876101797 / 10000000000)
    trialLo := (1632144299 / 5000000000)
    trialHi := (355040373 / 400000000)
  }
  aBox := ((5170236121 / 10000000000), (5170347761 / 10000000000))
  bBox := ((2523079253 / 2500000000), (2018490913 / 2000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (2474406391 / 40960000000)
  costHi := (49492781 / 819200000)
  pair12 := {
    gainLo := (13458683 / 10000000)
    gainHi := (26917439 / 20000000)
    shiftedGain := (1345871949 / 1000000000)
    lowerLo := (6511695961 / 10000000000)
    lowerHi := (1302358893 / 2000000000)
    upperLo := (7277483353 / 5000000000)
    upperHi := (7277567657 / 5000000000)
    trialLo := (3255897231 / 5000000000)
    trialHi := (14554966709 / 10000000000)
  }
  pair23 := {
    gainLo := (113773843 / 100000000)
    gainHi := (28443561 / 25000000)
    shiftedGain := (1137742439 / 1000000000)
    lowerLo := (1632058469 / 5000000000)
    lowerHi := (2040127 / 6250000)
    upperLo := (88761011 / 100000000)
    upperHi := (2219048451 / 2500000000)
    trialLo := (3264203197 / 10000000000)
    trialHi := (8876101103 / 10000000000)
  }
  aBox := ((2585062609 / 5000000000), (5170236999 / 10000000000))
  bBox := ((2523113371 / 2500000000), (10092591211 / 10000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (49492781 / 819200000)
  costHi := (2474871709 / 40960000000)
  pair12 := {
    gainLo := (33646617 / 25000000)
    gainHi := (134586833 / 100000000)
    shiftedGain := (1345868329 / 1000000000)
    lowerLo := (6511598273 / 10000000000)
    lowerHi := (6511696773 / 10000000000)
    upperLo := (582205357 / 400000000)
    upperHi := (1455530253 / 1000000000)
    trialLo := (651169677 / 1000000000)
    trialHi := (1819391741 / 1250000000)
  }
  pair23 := {
    gainLo := (22754689 / 20000000)
    gainHi := (56886923 / 50000000)
    shiftedGain := (1137738459 / 1000000000)
    lowerLo := (3264031327 / 10000000000)
    lowerHi := (3264117587 / 10000000000)
    upperLo := (8876193107 / 10000000000)
    upperHi := (554767863 / 625000000)
    trialLo := (204007349 / 625000000)
    trialHi := (887619311 / 1000000000)
  }
  aBox := ((5170014321 / 10000000000), (323132881 / 625000000))
  bBox := ((1009259013 / 1000000000), (2523181963 / 2500000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (2474871709 / 40960000000)
  costHi := (154694023 / 2560000000)
  pair12 := {
    gainLo := (67293053 / 50000000)
    gainHi := (134586471 / 100000000)
    shiftedGain := (1345864709 / 1000000000)
    lowerLo := (1627875147 / 2500000000)
    lowerHi := (3255799543 / 5000000000)
    upperLo := (7277650571 / 5000000000)
    upperHi := (2911093949 / 2000000000)
    trialLo := (6511599083 / 10000000000)
    trialHi := (2911060229 / 2000000000)
  }
  pair23 := {
    gainLo := (14221631 / 12500000)
    gainHi := (14221681 / 12500000)
    shiftedGain := (1137734479 / 1000000000)
    lowerLo := (815986483 / 2500000000)
    lowerHi := (130561279 / 400000000)
    upperLo := (1109535639 / 1250000000)
    upperHi := (8876377579 / 10000000000)
    trialLo := (816007993 / 2500000000)
    trialHi := (1775257023 / 2000000000)
  }
  aBox := ((206796143 / 400000000), (5170015199 / 10000000000))
  bBox := ((1009272677 / 1000000000), (10092864307 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (154694023 / 2560000000)
  costHi := (2475337027 / 40960000000)
  pair12 := {
    gainLo := (8411609 / 6250000)
    gainHi := (134586109 / 100000000)
    shiftedGain := (1345861089 / 1000000000)
    lowerLo := (6511402907 / 10000000000)
    lowerHi := (6511501401 / 10000000000)
    upperLo := (3638867089 / 2500000000)
    upperHi := (3638909239 / 2500000000)
    trialLo := (3255750699 / 5000000000)
    trialHi := (14555468359 / 10000000000)
  }
  pair23 := {
    gainLo := (2275453 / 2000000)
    gainHi := (113773051 / 100000000)
    shiftedGain := (1137730509 / 1000000000)
    lowerLo := (815965081 / 2500000000)
    lowerHi := (3263946581 / 10000000000)
    upperLo := (8876376883 / 10000000000)
    upperHi := (8876469579 / 10000000000)
    trialLo := (1631973289 / 5000000000)
    trialHi := (4438188443 / 5000000000)
  }
  aBox := ((323112043 / 625000000), (5169904453 / 10000000000))
  bBox := ((5046431613 / 5000000000), (10093000937 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (2475337027 / 40960000000)
  costHi := (1237784843 / 20480000000)
  pair12 := {
    gainLo := (67292691 / 50000000)
    gainHi := (134585747 / 100000000)
    shiftedGain := (1345857469 / 1000000000)
    lowerLo := (6511305229 / 10000000000)
    lowerHi := (6511403719 / 10000000000)
    upperLo := (909727223 / 625000000)
    upperHi := (7277902083 / 5000000000)
    trialLo := (1627850929 / 2500000000)
    trialHi := (14555635571 / 10000000000)
  }
  pair23 := {
    gainLo := (113772253 / 100000000)
    gainHi := (113772653 / 100000000)
    shiftedGain := (1137726529 / 1000000000)
    lowerLo := (1631887467 / 5000000000)
    lowerHi := (3263860973 / 10000000000)
    upperLo := (8876468883 / 10000000000)
    upperHi := (4438280673 / 5000000000)
    trialLo := (326386097 / 1000000000)
    trialHi := (4438234443 / 5000000000)
  }
  aBox := ((5169681953 / 10000000000), (5169793567 / 10000000000))
  bBox := ((630812491 / 625000000), (5046568691 / 5000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (1237784843 / 20480000000)
  costHi := (495160469 / 8192000000)
  pair12 := {
    gainLo := (6729251 / 5000000)
    gainHi := (26917077 / 20000000)
    shiftedGain := (1345853849 / 1000000000)
    lowerLo := (6511207553 / 10000000000)
    lowerHi := (6511306041 / 10000000000)
    upperLo := (14555802777 / 10000000000)
    upperHi := (3638992843 / 2500000000)
    trialLo := (3255653019 / 5000000000)
    trialHi := (727790139 / 500000000)
  }
  pair23 := {
    gainLo := (22754371 / 20000000)
    gainHi := (3555383 / 3125000)
    shiftedGain := (1137722559 / 1000000000)
    lowerLo := (326368933 / 1000000000)
    lowerHi := (1631887791 / 5000000000)
    upperLo := (177531213 / 200000000)
    upperHi := (4438326671 / 5000000000)
    trialLo := (3263775579 / 10000000000)
    trialHi := (8876560653 / 10000000000)
  }
  aBox := ((5169571077 / 10000000000), (5169682831 / 10000000000))
  bBox := ((10093136301 / 10000000000), (5046637001 / 5000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (495160469 / 8192000000)
  costHi := (619008751 / 10240000000)
  pair12 := {
    gainLo := (67292329 / 50000000)
    gainHi := (134585023 / 100000000)
    shiftedGain := (1345850229 / 1000000000)
    lowerLo := (6511109881 / 10000000000)
    lowerHi := (3255604183 / 5000000000)
    upperLo := (227437031 / 156250000)
    upperHi := (14556138577 / 10000000000)
    trialLo := (6511208363 / 10000000000)
    trialHi := (14555969987 / 10000000000)
  }
  pair23 := {
    gainLo := (56885729 / 50000000)
    gainHi := (56885929 / 50000000)
    shiftedGain := (1137718579 / 1000000000)
    lowerLo := (3263603943 / 10000000000)
    lowerHi := (1631844989 / 5000000000)
    upperLo := (4438326323 / 5000000000)
    upperHi := (554796569 / 625000000)
    trialLo := (130547599 / 400000000)
    trialHi := (8876652649 / 10000000000)
  }
  aBox := ((40386409 / 78125000), (1033914391 / 2000000000))
  bBox := ((252331823 / 250000000), (2523352609 / 2500000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (1234062299 / 20480000000) (619008751 / 10240000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells13
