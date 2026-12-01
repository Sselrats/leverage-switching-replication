import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells08
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (71414207 / 1280000000)
  costHi := (143061073 / 2560000000)
  pair12 := {
    gainLo := (13487999 / 10000000)
    gainHi := (134885963 / 100000000)
    shiftedGain := (1348859629 / 1000000000)
    lowerLo := (1318375703 / 2000000000)
    lowerHi := (6593535063 / 10000000000)
    upperLo := (14416084033 / 10000000000)
    upperHi := (576755131 / 400000000)
    trialLo := (329676753 / 500000000)
    trialHi := (3604021009 / 2500000000)
  }
  pair23 := {
    gainLo := (57048099 / 50000000)
    gainHi := (28525693 / 25000000)
    shiftedGain := (1141027719 / 1000000000)
    lowerLo := (3334101403 / 10000000000)
    lowerHi := (833885623 / 2500000000)
    upperLo := (4399691151 / 5000000000)
    upperHi := (550058313 / 625000000)
    trialLo := (3335542489 / 10000000000)
    trialHi := (1759876461 / 2000000000)
  }
  aBox := ((2630887969 / 5000000000), (5263684059 / 10000000000))
  bBox := ((9977772719 / 10000000000), (9980105263 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (143061073 / 2560000000)
  costHi := (35823433 / 640000000)
  pair12 := {
    gainLo := (134874023 / 100000000)
    gainHi := (134879993 / 100000000)
    shiftedGain := (1348799929 / 1000000000)
    lowerLo := (6590224569 / 10000000000)
    lowerHi := (6591879349 / 10000000000)
    upperLo := (14418876869 / 10000000000)
    upperHi := (14421668963 / 10000000000)
    trialLo := (3295939673 / 5000000000)
    trialHi := (1802359609 / 1250000000)
  }
  pair23 := {
    gainLo := (114089631 / 100000000)
    gainHi := (114096201 / 100000000)
    shiftedGain := (1140962009 / 1000000000)
    lowerLo := (1666331211 / 5000000000)
    lowerHi := (3334102063 / 10000000000)
    upperLo := (4400466149 / 5000000000)
    upperHi := (8802481411 / 10000000000)
    trialLo := (166705103 / 500000000)
    trialHi := (8800932301 / 10000000000)
  }
  aBox := ((1051974291 / 2000000000), (5261776853 / 10000000000))
  bBox := ((1996020829 / 2000000000), (499121687 / 500000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (35823433 / 640000000)
  costHi := (143526391 / 2560000000)
  pair12 := {
    gainLo := (134868061 / 100000000)
    gainHi := (67437013 / 50000000)
    shiftedGain := (1348740259 / 1000000000)
    lowerLo := (6588572943 / 10000000000)
    lowerHi := (1647556351 / 2500000000)
    upperLo := (14421667557 / 10000000000)
    upperHi := (14424456569 / 10000000000)
    trialLo := (6590225401 / 10000000000)
    trialHi := (360541689 / 250000000)
  }
  pair23 := {
    gainLo := (114083069 / 100000000)
    gainHi := (57044817 / 50000000)
    shiftedGain := (1140896339 / 1000000000)
    lowerLo := (666245021 / 2000000000)
    lowerHi := (1666331541 / 5000000000)
    upperLo := (8802480701 / 10000000000)
    upperHi := (8804027987 / 10000000000)
    trialLo := (3332663079 / 10000000000)
    trialHi := (137538761 / 156250000)
  }
  aBox := ((5257970143 / 10000000000), (5259872369 / 10000000000))
  bBox := ((9982432623 / 10000000000), (9984758721 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (143526391 / 2560000000)
  costHi := (2875181 / 51200000)
  pair12 := {
    gainLo := (67431051 / 50000000)
    gainHi := (4214627 / 3125000)
    shiftedGain := (1348680639 / 1000000000)
    lowerLo := (6586923077 / 10000000000)
    lowerHi := (6588573777 / 10000000000)
    upperLo := (3606113791 / 2500000000)
    upperHi := (14427242033 / 10000000000)
    trialLo := (3294286887 / 5000000000)
    trialHi := (14424455167 / 10000000000)
  }
  pair23 := {
    gainLo := (114076511 / 100000000)
    gainHi := (445637 / 390625)
    shiftedGain := (1140830719 / 1000000000)
    lowerLo := (3329789231 / 10000000000)
    lowerHi := (666245153 / 2000000000)
    upperLo := (8804027277 / 10000000000)
    upperHi := (352222919 / 400000000)
    trialLo := (1665612881 / 5000000000)
    trialHi := (110050341 / 125000000)
  }
  aBox := ((262803577 / 500000000), (5257971057 / 10000000000))
  bBox := ((2496189401 / 2500000000), (156048137 / 156250000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (2875181 / 51200000)
  costHi := (143991709 / 2560000000)
  pair12 := {
    gainLo := (134856147 / 100000000)
    gainHi := (26972421 / 20000000)
    shiftedGain := (1348621049 / 1000000000)
    lowerLo := (3292637623 / 5000000000)
    lowerHi := (658692391 / 1000000000)
    upperLo := (3606810157 / 2500000000)
    upperHi := (14430024889 / 10000000000)
    trialLo := (6586923907 / 10000000000)
    trialHi := (14427240631 / 10000000000)
  }
  pair23 := {
    gainLo := (114069957 / 100000000)
    gainHi := (57038257 / 50000000)
    shiftedGain := (1140765139 / 1000000000)
    lowerLo := (3328354797 / 10000000000)
    lowerHi := (332978989 / 1000000000)
    upperLo := (4402786133 / 5000000000)
    upperHi := (4403558189 / 5000000000)
    trialLo := (3329789887 / 10000000000)
    trialHi := (8805572269 / 10000000000)
  }
  aBox := ((1313543947 / 2500000000), (1314018113 / 2500000000))
  bBox := ((2496769913 / 2500000000), (1248674963 / 1250000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (143991709 / 2560000000)
  costHi := (9014023 / 160000000)
  pair12 := {
    gainLo := (26970039 / 20000000)
    gainHi := (2697123 / 2000000)
    shiftedGain := (1348561499 / 1000000000)
    lowerLo := (658362917 / 1000000000)
    lowerHi := (6585276079 / 10000000000)
    upperLo := (3607505871 / 2500000000)
    upperHi := (1804100701 / 1250000000)
    trialLo := (1646319019 / 2500000000)
    trialHi := (14430023487 / 10000000000)
  }
  pair23 := {
    gainLo := (7128963 / 6250000)
    gainHi := (2851749 / 2500000)
    shiftedGain := (1140699599 / 1000000000)
    lowerLo := (3326922019 / 10000000000)
    lowerHi := (26002777 / 78125000)
    upperLo := (2201778917 / 2500000000)
    upperHi := (8808657961 / 10000000000)
    trialLo := (3328355453 / 10000000000)
    trialHi := (8807115671 / 10000000000)
  }
  aBox := ((2051673 / 3906250), (52541767 / 100000000))
  bBox := ((9989398589 / 10000000000), (4995857769 / 5000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (9014023 / 160000000)
  costHi := (144457027 / 2560000000)
  pair12 := {
    gainLo := (134844247 / 100000000)
    gainHi := (67425099 / 50000000)
    shiftedGain := (1348501979 / 1000000000)
    lowerLo := (3290992561 / 5000000000)
    lowerHi := (6583630003 / 10000000000)
    upperLo := (14432804203 / 10000000000)
    upperHi := (577423349 / 400000000)
    trialLo := (658363 / 1000000)
    trialHi := (7216402103 / 5000000000)
  }
  pair23 := {
    gainLo := (114056863 / 100000000)
    gainHi := (114063411 / 100000000)
    shiftedGain := (1140634109 / 1000000000)
    lowerLo := (1662745339 / 5000000000)
    lowerHi := (3326922679 / 10000000000)
    upperLo := (2202164313 / 2500000000)
    upperHi := (8810197963 / 10000000000)
    trialLo := (831730669 / 2500000000)
    trialHi := (1761731451 / 2000000000)
  }
  aBox := ((525039281 / 1000000000), (5252283791 / 10000000000))
  bBox := ((9991714423 / 10000000000), (399761131 / 400000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (144457027 / 2560000000)
  costHi := (72344843 / 1280000000)
  pair12 := {
    gainLo := (134838303 / 100000000)
    gainHi := (539377 / 400000)
    shiftedGain := (1348442499 / 1000000000)
    lowerLo := (6580343099 / 10000000000)
    lowerHi := (3290992977 / 5000000000)
    upperLo := (14435582321 / 10000000000)
    upperHi := (2887671849 / 2000000000)
    trialLo := (6581985951 / 10000000000)
    trialHi := (3608895581 / 2500000000)
  }
  pair23 := {
    gainLo := (57025161 / 50000000)
    gainHi := (57028433 / 50000000)
    shiftedGain := (1140568659 / 1000000000)
    lowerLo := (3324060771 / 10000000000)
    lowerHi := (3325491337 / 10000000000)
    upperLo := (4405098627 / 5000000000)
    upperHi := (1762347277 / 2000000000)
    trialLo := (1662745667 / 5000000000)
    trialHi := (8810197257 / 10000000000)
  }
  aBox := ((5248505569 / 10000000000), (131259843 / 250000000))
  bBox := ((4997013581 / 5000000000), (2499084481 / 2500000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (72344843 / 1280000000)
  costHi := (28984469 / 512000000)
  pair12 := {
    gainLo := (134832363 / 100000000)
    gainHi := (67419153 / 50000000)
    shiftedGain := (1348383059 / 1000000000)
    lowerLo := (3289351549 / 5000000000)
    lowerHi := (6580343931 / 10000000000)
    upperLo := (14438357841 / 10000000000)
    upperHi := (1805141521 / 1250000000)
    trialLo := (822542991 / 1250000000)
    trialHi := (3609589461 / 2500000000)
  }
  pair23 := {
    gainLo := (57021893 / 50000000)
    gainHi := (4562013 / 4000000)
    shiftedGain := (1140503249 / 1000000000)
    lowerLo := (3322632513 / 10000000000)
    lowerHi := (3324061429 / 10000000000)
    upperLo := (8811735677 / 10000000000)
    upperHi := (2203318249 / 2500000000)
    trialLo := (1662030713 / 5000000000)
    trialHi := (13768337 / 15625000)
  }
  aBox := ((5246621301 / 10000000000), (2624253239 / 5000000000))
  bBox := ((9996336811 / 10000000000), (9998644307 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (28984469 / 512000000)
  costHi := (36288751 / 640000000)
  pair12 := {
    gainLo := (67413213 / 50000000)
    gainHi := (67416183 / 50000000)
    shiftedGain := (1348323659 / 1000000000)
    lowerLo := (6577064839 / 10000000000)
    lowerHi := (6578703929 / 10000000000)
    upperLo := (2888226153 / 2000000000)
    upperHi := (14443902967 / 10000000000)
    trialLo := (3289351963 / 5000000000)
    trialHi := (902570673 / 625000000)
  }
  pair23 := {
    gainLo := (57018627 / 50000000)
    gainHi := (114043789 / 100000000)
    shiftedGain := (1140437889 / 1000000000)
    lowerLo := (664241137 / 2000000000)
    lowerHi := (830658293 / 2500000000)
    upperLo := (275414759 / 312500000)
    upperHi := (275462751 / 312500000)
    trialLo := (3322633169 / 10000000000)
    trialHi := (8813272291 / 10000000000)
  }
  aBox := ((327796231 / 625000000), (524662221 / 1000000000))
  bBox := ((1999728639 / 2000000000), (10000947801 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (36288751 / 640000000)
  costHi := (145387663 / 2560000000)
  pair12 := {
    gainLo := (134820493 / 100000000)
    gainHi := (134826429 / 100000000)
    shiftedGain := (1348264289 / 1000000000)
    lowerLo := (1315085719 / 2000000000)
    lowerHi := (6577065669 / 10000000000)
    upperLo := (3610975391 / 2500000000)
    upperHi := (577866847 / 400000000)
    trialLo := (3288532833 / 5000000000)
    trialHi := (14443901567 / 10000000000)
  }
  pair23 := {
    gainLo := (57015363 / 50000000)
    gainHi := (114037257 / 100000000)
    shiftedGain := (1140372569 / 1000000000)
    lowerLo := (829945071 / 2500000000)
    lowerHi := (3321206343 / 10000000000)
    upperLo := (2203701831 / 2500000000)
    upperHi := (1102042687 / 1250000000)
    trialLo := (166060317 / 500000000)
    trialHi := (8814807327 / 10000000000)
  }
  aBox := ((5242860899 / 10000000000), (1311185151 / 2500000000))
  bBox := ((1000094669 / 1000000000), (1000324823 / 1000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (145387663 / 2560000000)
  costHi := (72810161 / 1280000000)
  pair12 := {
    gainLo := (33703641 / 25000000)
    gainHi := (8426281 / 6250000)
    shiftedGain := (1348204959 / 1000000000)
    lowerLo := (3286897181 / 5000000000)
    lowerHi := (263017177 / 400000000)
    upperLo := (14446669773 / 10000000000)
    upperHi := (14449436797 / 10000000000)
    trialLo := (3287714711 / 5000000000)
    trialHi := (902916861 / 625000000)
  }
  pair23 := {
    gainLo := (114024203 / 100000000)
    gainHi := (114030729 / 100000000)
    shiftedGain := (1140307289 / 1000000000)
    lowerLo := (3318356527 / 10000000000)
    lowerHi := (1659890471 / 5000000000)
    upperLo := (8816340789 / 10000000000)
    upperHi := (1763574631 / 2000000000)
    trialLo := (3319780939 / 10000000000)
    trialHi := (1102042599 / 1250000000)
  }
  aBox := ((1310246263 / 2500000000), (2621430903 / 5000000000))
  bBox := ((10003247119 / 10000000000), (2001109083 / 2000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (72810161 / 1280000000)
  costHi := (145852981 / 2560000000)
  pair12 := {
    gainLo := (67404319 / 50000000)
    gainHi := (134814567 / 100000000)
    shiftedGain := (1348145669 / 1000000000)
    lowerLo := (6572161863 / 10000000000)
    lowerHi := (821724399 / 1250000000)
    upperLo := (2889887079 / 2000000000)
    upperHi := (7226100151 / 5000000000)
    trialLo := (6573795189 / 10000000000)
    trialHi := (7224717699 / 5000000000)
  }
  pair23 := {
    gainLo := (28504421 / 25000000)
    gainHi := (57012103 / 50000000)
    shiftedGain := (1140242059 / 1000000000)
    lowerLo := (207308387 / 625000000)
    lowerHi := (51849331 / 156250000)
    upperLo := (137779257 / 156250000)
    upperHi := (4409701623 / 5000000000)
    trialLo := (3318357181 / 10000000000)
    trialHi := (8817872451 / 10000000000)
  }
  aBox := ((5239111847 / 10000000000), (2620492979 / 5000000000))
  bBox := ((2001108861 / 2000000000), (2501959933 / 2500000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (145852981 / 2560000000)
  costHi := (3652141 / 64000000)
  pair12 := {
    gainLo := (33700679 / 25000000)
    gainHi := (134808641 / 100000000)
    shiftedGain := (1348086409 / 1000000000)
    lowerLo := (657053137 / 1000000000)
    lowerHi := (6572162693 / 10000000000)
    upperLo := (144521989 / 100000000)
    upperHi := (7227480613 / 5000000000)
    trialLo := (657216269 / 1000000000)
    trialHi := (14452198903 / 10000000000)
  }
  pair23 := {
    gainLo := (114011169 / 100000000)
    gainHi := (114017687 / 100000000)
    shiftedGain := (1140176869 / 1000000000)
    lowerLo := (1657756639 / 5000000000)
    lowerHi := (3316934849 / 10000000000)
    upperLo := (8819402539 / 10000000000)
    upperHi := (2205232943 / 2500000000)
    trialLo := (1658467423 / 5000000000)
    trialHi := (4409701271 / 5000000000)
  }
  aBox := ((5237241427 / 10000000000), (5239112753 / 10000000000))
  bBox := ((312744957 / 312500000), (5005065503 / 5000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (3652141 / 64000000)
  costHi := (146318299 / 2560000000)
  pair12 := {
    gainLo := (67398399 / 50000000)
    gainHi := (134802719 / 100000000)
    shiftedGain := (1348027189 / 1000000000)
    lowerLo := (3284451439 / 5000000000)
    lowerHi := (3285266099 / 5000000000)
    upperLo := (903434989 / 625000000)
    upperHi := (3614429893 / 2500000000)
    trialLo := (1314106439 / 2000000000)
    trialHi := (14454959827 / 10000000000)
  }
  pair23 := {
    gainLo := (57002329 / 50000000)
    gainHi := (28502793 / 25000000)
    shiftedGain := (1140111719 / 1000000000)
    lowerLo := (1657046891 / 5000000000)
    lowerHi := (663102787 / 2000000000)
    upperLo := (1764186213 / 2000000000)
    upperHi := (4411229367 / 5000000000)
    trialLo := (828878483 / 2500000000)
    trialHi := (2205232767 / 2500000000)
  }
  aBox := ((2617686893 / 5000000000), (1309310583 / 2500000000))
  bBox := ((5005064949 / 5000000000), (5006209621 / 5000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (146318299 / 2560000000)
  costHi := (73275479 / 1280000000)
  pair12 := {
    gainLo := (134790883 / 100000000)
    gainHi := (134796801 / 100000000)
    shiftedGain := (1347968009 / 1000000000)
    lowerLo := (6567276111 / 10000000000)
    lowerHi := (6568903707 / 10000000000)
    upperLo := (14457718171 / 10000000000)
    upperHi := (14460475809 / 10000000000)
    trialLo := (821112963 / 1250000000)
    trialHi := (7228859087 / 5000000000)
  }
  pair23 := {
    gainLo := (14249769 / 12500000)
    gainHi := (114004661 / 100000000)
    shiftedGain := (1140046609 / 1000000000)
    lowerLo := (3312675921 / 10000000000)
    lowerHi := (3314094439 / 10000000000)
    upperLo := (2205614507 / 2500000000)
    upperHi := (88239839 / 100000000)
    trialLo := (828523609 / 2500000000)
    trialHi := (8822458031 / 10000000000)
  }
  aBox := ((1046701783 / 2000000000), (523537469 / 1000000000))
  bBox := ((5006209067 / 5000000000), (156479757 / 156250000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (73275479 / 1280000000)
  costHi := (146783617 / 2560000000)
  pair12 := {
    gainLo := (33696243 / 25000000)
    gainHi := (67395443 / 50000000)
    shiftedGain := (1347908859 / 1000000000)
    lowerLo := (6565651339 / 10000000000)
    lowerHi := (6567276939 / 10000000000)
    upperLo := (1807559301 / 1250000000)
    upperHi := (7231614737 / 5000000000)
    trialLo := (820909617 / 1250000000)
    trialHi := (14460474411 / 10000000000)
  }
  pair23 := {
    gainLo := (2279833 / 2000000)
    gainHi := (22799631 / 20000000)
    shiftedGain := (1139981549 / 1000000000)
    lowerLo := (1655629737 / 5000000000)
    lowerHi := (1656338289 / 5000000000)
    upperLo := (4411991597 / 5000000000)
    upperHi := (2206376877 / 2500000000)
    trialLo := (132507063 / 400000000)
    trialHi := (8823983197 / 10000000000)
  }
  aBox := ((653955851 / 1250000000), (2616754909 / 5000000000))
  bBox := ((10014703341 / 10000000000), (10016986631 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (146783617 / 2560000000)
  costHi := (293799893 / 5120000000)
  pair12 := {
    gainLo := (67391009 / 50000000)
    gainHi := (5391399 / 4000000)
    shiftedGain := (1347849749 / 1000000000)
    lowerLo := (6564839701 / 10000000000)
    lowerHi := (6565652167 / 10000000000)
    upperLo := (7231614037 / 5000000000)
    upperHi := (14464605343 / 10000000000)
    trialLo := (1641413041 / 2500000000)
    trialHi := (14463228077 / 10000000000)
  }
  pair23 := {
    gainLo := (113988401 / 100000000)
    gainHi := (113991653 / 100000000)
    shiftedGain := (1139916529 / 1000000000)
    lowerLo := (3310551889 / 10000000000)
    lowerHi := (3311260131 / 10000000000)
    upperLo := (4412753401 / 5000000000)
    upperHi := (882626861 / 1000000000)
    trialLo := (103476879 / 312500000)
    trialHi := (1765101361 / 2000000000)
  }
  aBox := ((5230716863 / 10000000000), (5231647711 / 10000000000))
  bBox := ((400679421 / 400000000), (10018126499 / 10000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (293799893 / 5120000000)
  costHi := (36754069 / 640000000)
  pair12 := {
    gainLo := (26955813 / 20000000)
    gainHi := (134782021 / 100000000)
    shiftedGain := (1347820209 / 1000000000)
    lowerLo := (82050357 / 125000000)
    lowerHi := (410302533 / 625000000)
    upperLo := (14464603943 / 10000000000)
    upperHi := (1446598057 / 1000000000)
    trialLo := (262593621 / 400000000)
    trialHi := (7232301973 / 5000000000)
  }
  pair23 := {
    gainLo := (890509 / 781250)
    gainHi := (28497101 / 25000000)
    shiftedGain := (1139884039 / 1000000000)
    lowerLo := (82746111 / 250000000)
    lowerHi := (1655276273 / 5000000000)
    upperLo := (1765253581 / 2000000000)
    upperHi := (4413514779 / 5000000000)
    trialLo := (3310552543 / 10000000000)
    trialHi := (2206566977 / 2500000000)
  }
  aBox := ((5229787457 / 10000000000), (2615358883 / 5000000000))
  bBox := ((5009062697 / 5000000000), (5009632899 / 5000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (36754069 / 640000000)
  costHi := (294265211 / 5120000000)
  pair12 := {
    gainLo := (8423507 / 6250000)
    gainHi := (33694767 / 25000000)
    shiftedGain := (1347790679 / 1000000000)
    lowerLo := (3281608821 / 5000000000)
    lowerHi := (6564029387 / 10000000000)
    upperLo := (1446597917 / 1000000000)
    upperHi := (14467355621 / 10000000000)
    trialLo := (820503673 / 1250000000)
    trialHi := (14465979173 / 10000000000)
  }
  pair23 := {
    gainLo := (22796381 / 20000000)
    gainHi := (22797031 / 20000000)
    shiftedGain := (1139851549 / 1000000000)
    lowerLo := (82728439 / 250000000)
    lowerHi := (413730637 / 1250000000)
    upperLo := (8827028853 / 10000000000)
    upperHi := (2206947471 / 2500000000)
    trialLo := (3309845093 / 10000000000)
    trialHi := (1103378607 / 1250000000)
  }
  aBox := ((5228858739 / 10000000000), (5229788359 / 10000000000))
  bBox := ((10019264693 / 10000000000), (2004080869 / 2000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (294265211 / 5120000000)
  costHi := (29449787 / 512000000)
  pair12 := {
    gainLo := (134773161 / 100000000)
    gainHi := (26955223 / 20000000)
    shiftedGain := (1347761149 / 1000000000)
    lowerLo := (820300937 / 1250000000)
    lowerHi := (6563218469 / 10000000000)
    upperLo := (14467354221 / 10000000000)
    upperHi := (2893745913 / 2000000000)
    trialLo := (3281609233 / 5000000000)
    trialHi := (904209639 / 625000000)
  }
  pair23 := {
    gainLo := (113978659 / 100000000)
    gainHi := (28495477 / 25000000)
    shiftedGain := (1139819079 / 1000000000)
    lowerLo := (3308431033 / 10000000000)
    lowerHi := (413642277 / 1250000000)
    upperLo := (4413894589 / 5000000000)
    upperHi := (441427491 / 500000000)
    trialLo := (3309138213 / 10000000000)
    trialHi := (8827789181 / 10000000000)
  }
  aBox := ((5227930857 / 10000000000), (130721491 / 250000000))
  bBox := ((250510081 / 250000000), (2505385489 / 2500000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (29449787 / 512000000)
  costHi := (294730529 / 5120000000)
  pair12 := {
    gainLo := (13477021 / 10000000)
    gainHi := (33693291 / 25000000)
    shiftedGain := (1347731639 / 1000000000)
    lowerLo := (1640399393 / 2500000000)
    lowerHi := (6562408323 / 10000000000)
    upperLo := (7234364083 / 5000000000)
    upperHi := (7235051667 / 5000000000)
    trialLo := (10253763 / 15625000)
    trialHi := (14468728169 / 10000000000)
  }
  pair23 := {
    gainLo := (113975413 / 100000000)
    gainHi := (56989331 / 50000000)
    shiftedGain := (1139786619 / 1000000000)
    lowerLo := (20673279 / 62500000)
    lowerHi := (3308431689 / 10000000000)
    upperLo := (1765709823 / 2000000000)
    upperHi := (8829309603 / 10000000000)
    trialLo := (1654215843 / 5000000000)
    trialHi := (4414274559 / 5000000000)
  }
  aBox := ((5227003361 / 10000000000), (2613965879 / 5000000000))
  bBox := ((2505385213 / 2500000000), (2004535837 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (294730529 / 5120000000)
  costHi := (73740797 / 1280000000)
  pair12 := {
    gainLo := (134767261 / 100000000)
    gainHi := (134770213 / 100000000)
    shiftedGain := (1347702129 / 1000000000)
    lowerLo := (6560788419 / 10000000000)
    lowerHi := (3280799199 / 5000000000)
    upperLo := (2894020387 / 2000000000)
    upperHi := (14471475997 / 10000000000)
    trialLo := (1312319679 / 2000000000)
    trialHi := (7235050969 / 5000000000)
  }
  pair23 := {
    gainLo := (113972169 / 100000000)
    gainHi := (14246927 / 12500000)
    shiftedGain := (1139754159 / 1000000000)
    lowerLo := (3307018817 / 10000000000)
    lowerHi := (206732831 / 625000000)
    upperLo := (4414654449 / 5000000000)
    upperHi := (2207517191 / 2500000000)
    trialLo := (3307725293 / 10000000000)
    trialHi := (8829308901 / 10000000000)
  }
  aBox := ((5226076849 / 10000000000), (5227004261 / 10000000000))
  bBox := ((10022678081 / 10000000000), (78311057 / 78125000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (73740797 / 1280000000)
  costHi := (295195847 / 5120000000)
  pair12 := {
    gainLo := (16845539 / 12500000)
    gainHi := (4211477 / 3125000)
    shiftedGain := (1347672639 / 1000000000)
    lowerLo := (6559979487 / 10000000000)
    lowerHi := (1312157849 / 2000000000)
    upperLo := (7235737299 / 5000000000)
    upperHi := (2894569697 / 2000000000)
    trialLo := (3280394621 / 5000000000)
    trialHi := (14471474601 / 10000000000)
  }
  pair23 := {
    gainLo := (56984463 / 50000000)
    gainHi := (28493043 / 25000000)
    shiftedGain := (1139721719 / 1000000000)
    lowerLo := (661262669 / 2000000000)
    lowerHi := (206688717 / 625000000)
    upperLo := (8830068059 / 10000000000)
    upperHi := (8830827537 / 10000000000)
    trialLo := (3307019469 / 10000000000)
    trialHi := (4415034031 / 5000000000)
  }
  aBox := ((5225150871 / 10000000000), (5226077749 / 10000000000))
  bBox := ((10023814193 / 10000000000), (10024950843 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (71414207 / 1280000000) (295195847 / 5120000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells08
