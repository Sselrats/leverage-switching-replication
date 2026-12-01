import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells11
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (304502207 / 5120000000)
  costHi := (609237073 / 10240000000)
  pair12 := {
    gainLo := (67322817 / 50000000)
    gainHi := (134647093 / 100000000)
    shiftedGain := (1346470929 / 1000000000)
    lowerLo := (1631901747 / 2500000000)
    lowerHi := (6528002841 / 10000000000)
    upperLo := (14527263713 / 10000000000)
    upperHi := (7263969661 / 5000000000)
    trialLo := (3264001419 / 5000000000)
    trialHi := (3631815929 / 2500000000)
  }
  pair23 := {
    gainLo := (113838453 / 100000000)
    gainHi := (113840057 / 100000000)
    shiftedGain := (1138400569 / 1000000000)
    lowerLo := (3278040187 / 10000000000)
    lowerHi := (819596623 / 2500000000)
    upperLo := (177217129 / 200000000)
    upperHi := (8861228721 / 10000000000)
    trialLo := (3278386489 / 10000000000)
    trialHi := (8860856453 / 10000000000)
  }
  aBox := ((5188205167 / 10000000000), (5188655723 / 10000000000))
  bBox := ((10069777163 / 10000000000), (10070331443 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (609237073 / 10240000000)
  costHi := (152367433 / 2560000000)
  pair12 := {
    gainLo := (134644177 / 100000000)
    gainHi := (134645637 / 100000000)
    shiftedGain := (1346456369 / 1000000000)
    lowerLo := (6527211733 / 10000000000)
    lowerHi := (1305521561 / 2000000000)
    upperLo := (1452793793 / 1000000000)
    upperHi := (14528613961 / 10000000000)
    trialLo := (3263803901 / 5000000000)
    trialHi := (14527937933 / 10000000000)
  }
  pair23 := {
    gainLo := (113836853 / 100000000)
    gainHi := (14229807 / 12500000)
    shiftedGain := (1138384559 / 1000000000)
    lowerLo := (163884739 / 500000000)
    lowerHi := (3278040837 / 10000000000)
    upperLo := (8861228021 / 10000000000)
    upperHi := (1107700003 / 1250000000)
    trialLo := (1639020417 / 5000000000)
    trialHi := (1107653503 / 1250000000)
  }
  aBox := ((2593877793 / 5000000000), (5188206053 / 10000000000))
  bBox := ((2014066071 / 2000000000), (5035442273 / 5000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (152367433 / 2560000000)
  costHi := (609702391 / 10240000000)
  pair12 := {
    gainLo := (134642721 / 100000000)
    gainHi := (6732209 / 5000000)
    shiftedGain := (1346441799 / 1000000000)
    lowerLo := (6526816801 / 10000000000)
    lowerHi := (6527212549 / 10000000000)
    upperLo := (14528612569 / 10000000000)
    upperHi := (454040253 / 312500000)
    trialLo := (3263606273 / 5000000000)
    trialHi := (3632153143 / 2500000000)
  }
  pair23 := {
    gainLo := (113835253 / 100000000)
    gainHi := (14229607 / 12500000)
    shiftedGain := (1138368559 / 1000000000)
    lowerLo := (819337351 / 2500000000)
    lowerHi := (327769543 / 1000000000)
    upperLo := (354463973 / 400000000)
    upperHi := (8861971291 / 10000000000)
    trialLo := (3277695427 / 10000000000)
    trialHi := (276924979 / 312500000)
  }
  aBox := ((5187306241 / 10000000000), (648469559 / 1250000000))
  bBox := ((10070883457 / 10000000000), (503571869 / 500000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (609702391 / 10240000000)
  costHi := (12198701 / 204800000)
  pair12 := {
    gainLo := (67320633 / 50000000)
    gainHi := (33660681 / 25000000)
    shiftedGain := (1346427239 / 1000000000)
    lowerLo := (6526422193 / 10000000000)
    lowerHi := (3263408809 / 5000000000)
    upperLo := (908080419 / 625000000)
    upperHi := (14529961727 / 10000000000)
    trialLo := (1305363523 / 2000000000)
    trialHi := (14529286707 / 10000000000)
  }
  pair23 := {
    gainLo := (113833653 / 100000000)
    gainHi := (14229407 / 12500000)
    shiftedGain := (1138352559 / 1000000000)
    lowerLo := (3277004059 / 10000000000)
    lowerHi := (1638675027 / 5000000000)
    upperLo := (276936581 / 312500000)
    upperHi := (4431171261 / 5000000000)
    trialLo := (3277350051 / 10000000000)
    trialHi := (1772394119 / 2000000000)
  }
  aBox := ((1296714283 / 2500000000), (5187307127 / 10000000000))
  bBox := ((10071436291 / 10000000000), (1258998743 / 1250000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (12198701 / 204800000)
  costHi := (610167709 / 10240000000)
  pair12 := {
    gainLo := (13463981 / 10000000)
    gainHi := (134641269 / 100000000)
    shiftedGain := (1346412689 / 1000000000)
    lowerLo := (3263013683 / 5000000000)
    lowerHi := (652642301 / 1000000000)
    upperLo := (2905992067 / 2000000000)
    upperHi := (14530635781 / 10000000000)
    trialLo := (6526423007 / 10000000000)
    trialHi := (7264980169 / 5000000000)
  }
  pair23 := {
    gainLo := (113832053 / 100000000)
    gainHi := (14229207 / 12500000)
    shiftedGain := (1138336559 / 1000000000)
    lowerLo := (1638329373 / 5000000000)
    lowerHi := (327700471 / 1000000000)
    upperLo := (8862341823 / 10000000000)
    upperHi := (8862713717 / 10000000000)
    trialLo := (3277004707 / 10000000000)
    trialHi := (4431170913 / 5000000000)
  }
  aBox := ((1037281593 / 2000000000), (5186858017 / 10000000000))
  bBox := ((1258998607 / 1250000000), (5036271301 / 5000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (610167709 / 10240000000)
  costHi := (38150023 / 640000000)
  pair12 := {
    gainLo := (26927671 / 20000000)
    gainHi := (134639813 / 100000000)
    shiftedGain := (1346398129 / 1000000000)
    lowerLo := (3262816431 / 5000000000)
    lowerHi := (3263014091 / 5000000000)
    upperLo := (14530634389 / 10000000000)
    upperHi := (14531309331 / 10000000000)
    trialLo := (6526028179 / 10000000000)
    trialHi := (1816329299 / 1250000000)
  }
  pair23 := {
    gainLo := (56915227 / 50000000)
    gainHi := (14229007 / 12500000)
    shiftedGain := (1138320559 / 1000000000)
    lowerLo := (40953921 / 125000000)
    lowerHi := (819164849 / 2500000000)
    upperLo := (4431356509 / 5000000000)
    upperHi := (2215771161 / 2500000000)
    trialLo := (3276659393 / 10000000000)
    trialHi := (8862713021 / 10000000000)
  }
  aBox := ((5185959179 / 10000000000), (5186408849 / 10000000000))
  bBox := ((5036270757 / 5000000000), (1007309481 / 1000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (38150023 / 640000000)
  costHi := (610633027 / 10240000000)
  pair12 := {
    gainLo := (1346369 / 1000000)
    gainHi := (67319179 / 50000000)
    shiftedGain := (1346383579 / 1000000000)
    lowerLo := (652523841 / 1000000000)
    lowerHi := (3262816839 / 5000000000)
    upperLo := (14531307939 / 10000000000)
    upperHi := (363299571 / 250000000)
    trialLo := (261025347 / 400000000)
    trialHi := (7265653971 / 5000000000)
  }
  pair23 := {
    gainLo := (22765771 / 20000000)
    gainHi := (113830457 / 100000000)
    shiftedGain := (1138304569 / 1000000000)
    lowerLo := (655193729 / 2000000000)
    lowerHi := (327631433 / 1000000000)
    upperLo := (1772616789 / 2000000000)
    upperHi := (1772691107 / 2000000000)
    trialLo := (3276314327 / 10000000000)
    trialHi := (2215770987 / 2500000000)
  }
  aBox := ((5185510483 / 10000000000), (40515313 / 78125000))
  bBox := ((5036546861 / 5000000000), (1007364693 / 1000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (610633027 / 10240000000)
  costHi := (305432843 / 5120000000)
  pair12 := {
    gainLo := (26927089 / 20000000)
    gainHi := (134636903 / 100000000)
    shiftedGain := (1346369029 / 1000000000)
    lowerLo := (652484401 / 1000000000)
    lowerHi := (3262619613 / 5000000000)
    upperLo := (14531981449 / 10000000000)
    upperHi := (14532656309 / 10000000000)
    trialLo := (6525239223 / 10000000000)
    trialHi := (3632995363 / 2500000000)
  }
  pair23 := {
    gainLo := (14228407 / 12500000)
    gainHi := (56914429 / 50000000)
    shiftedGain := (1138288579 / 1000000000)
    lowerLo := (3275623641 / 10000000000)
    lowerHi := (655193859 / 2000000000)
    upperLo := (2215863709 / 2500000000)
    upperHi := (8863826389 / 10000000000)
    trialLo := (818992323 / 2500000000)
    trialHi := (8863454839 / 10000000000)
  }
  aBox := ((8296099 / 16000000), (5185511367 / 10000000000))
  bBox := ((10073645843 / 10000000000), (10074198963 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (305432843 / 5120000000)
  costHi := (122219669 / 2048000000)
  pair12 := {
    gainLo := (13463399 / 10000000)
    gainHi := (16829431 / 12500000)
    shiftedGain := (1346354479 / 1000000000)
    lowerLo := (3262224831 / 5000000000)
    lowerHi := (3262422413 / 5000000000)
    upperLo := (7266327459 / 5000000000)
    upperHi := (14533329737 / 10000000000)
    trialLo := (6524844823 / 10000000000)
    trialHi := (14532654921 / 10000000000)
  }
  pair23 := {
    gainLo := (56912829 / 50000000)
    gainHi := (113827259 / 100000000)
    shiftedGain := (1138272589 / 1000000000)
    lowerLo := (818819721 / 2500000000)
    lowerHi := (3275624291 / 10000000000)
    upperLo := (8863825691 / 10000000000)
    upperHi := (554012311 / 625000000)
    trialLo := (102363259 / 312500000)
    trialHi := (4431912847 / 5000000000)
  }
  aBox := ((5184613501 / 10000000000), (5185062759 / 10000000000))
  bBox := ((2518549469 / 2500000000), (10074750727 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (122219669 / 2048000000)
  costHi := (152832751 / 2560000000)
  pair12 := {
    gainLo := (16829067 / 12500000)
    gainHi := (134633993 / 100000000)
    shiftedGain := (1346339929 / 1000000000)
    lowerLo := (3262027819 / 5000000000)
    lowerHi := (3262225239 / 5000000000)
    upperLo := (7266664173 / 5000000000)
    upperHi := (7267001331 / 5000000000)
    trialLo := (260978019 / 400000000)
    trialHi := (14533328349 / 10000000000)
  }
  pair23 := {
    gainLo := (5691203 / 5000000)
    gainHi := (113825661 / 100000000)
    shiftedGain := (1138256609 / 1000000000)
    lowerLo := (1637467079 / 5000000000)
    lowerHi := (1637639767 / 5000000000)
    upperLo := (4432098139 / 5000000000)
    upperHi := (8864567527 / 10000000000)
    trialLo := (3275279531 / 10000000000)
    trialHi := (8864196281 / 10000000000)
  }
  aBox := ((5184165363 / 10000000000), (2592307193 / 5000000000))
  bBox := ((251868741 / 250000000), (10075302223 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (152832751 / 2560000000)
  costHi := (611563663 / 10240000000)
  pair12 := {
    gainLo := (134631081 / 100000000)
    gainHi := (134632539 / 100000000)
    shiftedGain := (1346325389 / 1000000000)
    lowerLo := (3261830697 / 5000000000)
    lowerHi := (3262028227 / 5000000000)
    upperLo := (14534001271 / 10000000000)
    upperHi := (1453467601 / 1000000000)
    trialLo := (6524056451 / 10000000000)
    trialHi := (7267000637 / 5000000000)
  }
  pair23 := {
    gainLo := (56911231 / 50000000)
    gainHi := (113824063 / 100000000)
    shiftedGain := (1138240629 / 1000000000)
    lowerLo := (3274589463 / 10000000000)
    lowerHi := (409366851 / 1250000000)
    upperLo := (2216141707 / 2500000000)
    upperHi := (4432469021 / 5000000000)
    trialLo := (654986961 / 2000000000)
    trialHi := (8864566831 / 10000000000)
  }
  aBox := ((5183717167 / 10000000000), (5184166247 / 10000000000))
  bBox := ((629706321 / 625000000), (2518963453 / 2500000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (611563663 / 10240000000)
  costHi := (305898161 / 5120000000)
  pair12 := {
    gainLo := (134629627 / 100000000)
    gainHi := (33657771 / 25000000)
    shiftedGain := (1346310839 / 1000000000)
    lowerLo := (6523267473 / 10000000000)
    lowerHi := (652366221 / 1000000000)
    upperLo := (7267337309 / 5000000000)
    upperHi := (7267674427 / 5000000000)
    trialLo := (6523662207 / 10000000000)
    trialHi := (14534674621 / 10000000000)
  }
  pair23 := {
    gainLo := (1778451 / 1562500)
    gainHi := (22764493 / 20000000)
    shiftedGain := (1138224649 / 1000000000)
    lowerLo := (3274244799 / 10000000000)
    lowerHi := (3274590113 / 10000000000)
    upperLo := (8864937343 / 10000000000)
    upperHi := (8865308521 / 10000000000)
    trialLo := (327459011 / 1000000000)
    trialHi := (4432468673 / 5000000000)
  }
  aBox := ((1036653841 / 2000000000), (5183718051 / 10000000000))
  bBox := ((403034109 / 400000000), (10076405133 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (305898161 / 5120000000)
  costHi := (612028981 / 10240000000)
  pair12 := {
    gainLo := (67314087 / 50000000)
    gainHi := (13462963 / 10000000)
    shiftedGain := (1346296299 / 1000000000)
    lowerLo := (52182991 / 80000000)
    lowerHi := (101926067 / 156250000)
    upperLo := (14535347463 / 10000000000)
    upperHi := (2907204239 / 2000000000)
    trialLo := (1304653657 / 2000000000)
    trialHi := (7267673733 / 5000000000)
  }
  pair23 := {
    gainLo := (56909633 / 50000000)
    gainHi := (113820867 / 100000000)
    shiftedGain := (1138208669 / 1000000000)
    lowerLo := (1636950083 / 5000000000)
    lowerHi := (3274245449 / 10000000000)
    upperLo := (4432653911 / 5000000000)
    upperHi := (2216419741 / 2500000000)
    trialLo := (1637122723 / 5000000000)
    trialHi := (354612313 / 400000000)
  }
  aBox := ((2591410739 / 5000000000), (5183270089 / 10000000000))
  bBox := ((10076404047 / 10000000000), (10076956187 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (612028981 / 10240000000)
  costHi := (15306541 / 256000000)
  pair12 := {
    gainLo := (841417 / 625000)
    gainHi := (134628177 / 100000000)
    shiftedGain := (1346281769 / 1000000000)
    lowerLo := (6522480057 / 10000000000)
    lowerHi := (652287469 / 1000000000)
    upperLo := (3634004951 / 2500000000)
    upperHi := (7268346979 / 5000000000)
    trialLo := (6522874687 / 10000000000)
    trialHi := (14536019807 / 10000000000)
  }
  pair23 := {
    gainLo := (113817669 / 100000000)
    gainHi := (113819269 / 100000000)
    shiftedGain := (1138192689 / 1000000000)
    lowerLo := (163677789 / 500000000)
    lowerHi := (204618801 / 625000000)
    upperLo := (1773135653 / 2000000000)
    upperHi := (8866049139 / 10000000000)
    trialLo := (3273900813 / 10000000000)
    trialHi := (2216419567 / 2500000000)
  }
  aBox := ((5182373839 / 10000000000), (2591411181 / 5000000000))
  bBox := ((100769551 / 100000000), (629844197 / 625000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (15306541 / 256000000)
  costHi := (612494299 / 10240000000)
  pair12 := {
    gainLo := (134625267 / 100000000)
    gainHi := (134626723 / 100000000)
    shiftedGain := (1346267229 / 1000000000)
    lowerLo := (6522086563 / 10000000000)
    lowerHi := (6522480873 / 10000000000)
    upperLo := (14536692567 / 10000000000)
    upperHi := (7268683109 / 5000000000)
    trialLo := (652248087 / 1000000000)
    trialHi := (1453669257 / 1000000000)
  }
  pair23 := {
    gainLo := (14227009 / 12500000)
    gainHi := (14227209 / 12500000)
    shiftedGain := (1138176719 / 1000000000)
    lowerLo := (130928457 / 400000000)
    lowerHi := (327355643 / 1000000000)
    upperLo := (8866048441 / 10000000000)
    upperHi := (8866419279 / 10000000000)
    trialLo := (3273556427 / 10000000000)
    trialHi := (2216512111 / 2500000000)
  }
  aBox := ((2590963217 / 5000000000), (2591187361 / 5000000000))
  bBox := ((5038753033 / 5000000000), (10078057851 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (612494299 / 10240000000)
  costHi := (306363479 / 5120000000)
  pair12 := {
    gainLo := (134623813 / 100000000)
    gainHi := (13462527 / 10000000)
    shiftedGain := (1346252699 / 1000000000)
    lowerLo := (6521692849 / 10000000000)
    lowerHi := (3261043689 / 5000000000)
    upperLo := (14537364827 / 10000000000)
    upperHi := (14538038901 / 10000000000)
    trialLo := (52176699 / 80000000)
    trialHi := (1453736483 / 1000000000)
  }
  pair23 := {
    gainLo := (4552579 / 4000000)
    gainHi := (4552643 / 4000000)
    shiftedGain := (1138160749 / 1000000000)
    lowerLo := (3272867101 / 10000000000)
    lowerHi := (130928483 / 400000000)
    upperLo := (443320929 / 500000000)
    upperHi := (4433394691 / 5000000000)
    trialLo := (409151509 / 1250000000)
    trialHi := (8866418583 / 10000000000)
  }
  aBox := ((5181478971 / 10000000000), (2590963659 / 5000000000))
  bBox := ((2519514191 / 2500000000), (5039304321 / 5000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (306363479 / 5120000000)
  costHi := (612959617 / 10240000000)
  pair12 := {
    gainLo := (3365559 / 2500000)
    gainHi := (16827977 / 12500000)
    shiftedGain := (1346238159 / 1000000000)
    lowerLo := (3260649729 / 5000000000)
    lowerHi := (203802927 / 312500000)
    upperLo := (1453803751 / 1000000000)
    upperHi := (363467777 / 250000000)
    trialLo := (6521693661 / 10000000000)
    trialHi := (14538037513 / 10000000000)
  }
  pair23 := {
    gainLo := (113812879 / 100000000)
    gainHi := (56907239 / 50000000)
    shiftedGain := (1138144779 / 1000000000)
    lowerLo := (204532689 / 625000000)
    lowerHi := (3272867751 / 10000000000)
    upperLo := (2216697171 / 2500000000)
    upperHi := (4433579609 / 5000000000)
    trialLo := (818216937 / 2500000000)
    trialHi := (8866788687 / 10000000000)
  }
  aBox := ((5181031889 / 10000000000), (2590739927 / 5000000000))
  bBox := ((2519651889 / 2500000000), (5039579493 / 5000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (612959617 / 10240000000)
  costHi := (153298069 / 2560000000)
  pair12 := {
    gainLo := (33655227 / 25000000)
    gainHi := (134622363 / 100000000)
    shiftedGain := (1346223629 / 1000000000)
    lowerLo := (6520906389 / 10000000000)
    lowerHi := (6521300273 / 10000000000)
    upperLo := (14538709689 / 10000000000)
    upperHi := (14539382757 / 10000000000)
    trialLo := (652130027 / 1000000000)
    trialHi := (3634677423 / 2500000000)
  }
  pair23 := {
    gainLo := (113811283 / 100000000)
    gainHi := (56906441 / 50000000)
    shiftedGain := (1138128819 / 1000000000)
    lowerLo := (3272178977 / 10000000000)
    lowerHi := (3272523673 / 10000000000)
    upperLo := (221678963 / 250000000)
    upperHi := (4433764509 / 5000000000)
    trialLo := (327252367 / 1000000000)
    trialHi := (8867158523 / 10000000000)
  }
  aBox := ((64757313 / 125000000), (5181032771 / 10000000000))
  bBox := ((100791579 / 100000000), (5039854531 / 5000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (153298069 / 2560000000)
  costHi := (122684987 / 2048000000)
  pair12 := {
    gainLo := (26923891 / 20000000)
    gainHi := (134620911 / 100000000)
    shiftedGain := (1346209109 / 1000000000)
    lowerLo := (6520513101 / 10000000000)
    lowerHi := (1630226801 / 2500000000)
    upperLo := (7269690683 / 5000000000)
    upperHi := (1817506857 / 1250000000)
    trialLo := (6520907201 / 10000000000)
    trialHi := (14539381369 / 10000000000)
  }
  pair23 := {
    gainLo := (113809687 / 100000000)
    gainHi := (56905643 / 50000000)
    shiftedGain := (1138112859 / 1000000000)
    lowerLo := (3271834961 / 10000000000)
    lowerHi := (3272179627 / 10000000000)
    upperLo := (13855513 / 15625000)
    upperHi := (8867898783 / 10000000000)
    trialLo := (409022453 / 1250000000)
    trialHi := (8867528323 / 10000000000)
  }
  aBox := ((5180138133 / 10000000000), (5180585923 / 10000000000))
  bBox := ((10079707977 / 10000000000), (315008101 / 312500000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (122684987 / 2048000000)
  costHi := (306828797 / 5120000000)
  pair12 := {
    gainLo := (134618003 / 100000000)
    gainHi := (67309729 / 50000000)
    shiftedGain := (1346194579 / 1000000000)
    lowerLo := (815015017 / 1250000000)
    lowerHi := (1630128479 / 2500000000)
    upperLo := (7270026733 / 5000000000)
    upperHi := (14540726453 / 10000000000)
    trialLo := (6520513913 / 10000000000)
    trialHi := (14540053469 / 10000000000)
  }
  pair23 := {
    gainLo := (113808091 / 100000000)
    gainHi := (11380969 / 10000000)
    shiftedGain := (1138096899 / 1000000000)
    lowerLo := (102234093 / 312500000)
    lowerHi := (3271835611 / 10000000000)
    upperLo := (1773579617 / 2000000000)
    upperHi := (277133391 / 312500000)
    trialLo := (408979451 / 1250000000)
    trialHi := (1108487261 / 1250000000)
  }
  aBox := ((5179691459 / 10000000000), (1036027803 / 2000000000))
  bBox := ((10080258147 / 10000000000), (2016161827 / 2000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (306828797 / 5120000000)
  costHi := (613890253 / 10240000000)
  pair12 := {
    gainLo := (134616551 / 100000000)
    gainHi := (67309003 / 50000000)
    shiftedGain := (1346180059 / 1000000000)
    lowerLo := (3259863611 / 5000000000)
    lowerHi := (6520120951 / 10000000000)
    upperLo := (7270362531 / 5000000000)
    upperHi := (14541398009 / 10000000000)
    trialLo := (1630030237 / 2500000000)
    trialHi := (2908145013 / 2000000000)
  }
  pair23 := {
    gainLo := (22761299 / 20000000)
    gainHi := (56904047 / 50000000)
    shiftedGain := (1138080939 / 1000000000)
    lowerLo := (1635573511 / 5000000000)
    lowerHi := (1635745813 / 5000000000)
    upperLo := (4434133907 / 5000000000)
    upperHi := (1773727641 / 2000000000)
    trialLo := (3271491623 / 10000000000)
    trialHi := (8868267817 / 10000000000)
  }
  aBox := ((5179244873 / 10000000000), (2589846171 / 5000000000))
  bBox := ((201616161 / 200000000), (10081358951 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (613890253 / 10240000000)
  costHi := (245602633 / 4096000000)
  pair12 := {
    gainLo := (5384633 / 4000000)
    gainHi := (67308277 / 50000000)
    shiftedGain := (1346165539 / 1000000000)
    lowerLo := (203735337 / 312500000)
    lowerHi := (1629932009 / 2500000000)
    upperLo := (7270698309 / 5000000000)
    upperHi := (3635433443 / 2500000000)
    trialLo := (6519728033 / 10000000000)
    trialHi := (14541396621 / 10000000000)
  }
  pair23 := {
    gainLo := (56902849 / 50000000)
    gainHi := (56903249 / 50000000)
    shiftedGain := (1138064979 / 1000000000)
    lowerLo := (408871909 / 1250000000)
    lowerHi := (408893459 / 1250000000)
    upperLo := (8868637507 / 10000000000)
    upperHi := (4434411403 / 5000000000)
    trialLo := (3271147669 / 10000000000)
    trialHi := (886863751 / 1000000000)
  }
  aBox := ((5179021759 / 10000000000), (1035849151 / 2000000000))
  bBox := ((5040678933 / 5000000000), (5040816823 / 5000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (245602633 / 4096000000)
  costHi := (19191341 / 320000000)
  pair12 := {
    gainLo := (134615099 / 100000000)
    gainHi := (33653957 / 25000000)
    shiftedGain := (1346158279 / 1000000000)
    lowerLo := (6519334359 / 10000000000)
    lowerHi := (6519531599 / 10000000000)
    upperLo := (14541732381 / 10000000000)
    upperHi := (581682781 / 400000000)
    trialLo := (1629882899 / 2500000000)
    trialHi := (454429137 / 312500000)
  }
  pair23 := {
    gainLo := (1138049 / 1000000)
    gainHi := (113805701 / 100000000)
    shiftedGain := (1138057009 / 1000000000)
    lowerLo := (654160663 / 2000000000)
    lowerHi := (1635487961 / 5000000000)
    upperLo := (2217205527 / 2500000000)
    upperHi := (8869007631 / 10000000000)
    trialLo := (3270975919 / 10000000000)
    trialHi := (8868822111 / 10000000000)
  }
  aBox := ((5178798521 / 10000000000), (5179022641 / 10000000000))
  bBox := ((10081632561 / 10000000000), (20163817 / 20000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (19191341 / 320000000)
  costHi := (1228478483 / 20480000000)
  pair12 := {
    gainLo := (134614373 / 100000000)
    gainHi := (67307551 / 50000000)
    shiftedGain := (1346151019 / 1000000000)
    lowerLo := (6519137947 / 10000000000)
    lowerHi := (3259667587 / 5000000000)
    upperLo := (2908413627 / 2000000000)
    upperHi := (3635601317 / 2500000000)
    trialLo := (6519335171 / 10000000000)
    trialHi := (7271034069 / 5000000000)
  }
  pair23 := {
    gainLo := (113804103 / 100000000)
    gainHi := (113804903 / 100000000)
    shiftedGain := (1138049029 / 1000000000)
    lowerLo := (163531579 / 500000000)
    lowerHi := (817700991 / 2500000000)
    upperLo := (8869006933 / 10000000000)
    upperHi := (4434596107 / 5000000000)
    trialLo := (3270803961 / 10000000000)
    trialHi := (1108625867 / 1250000000)
  }
  aBox := ((5178575451 / 10000000000), (5178799403 / 10000000000))
  bBox := ((2016381483 / 2000000000), (630136447 / 625000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (304502207 / 5120000000) (1228478483 / 20480000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells11
