import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells09
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (295195847 / 5120000000)
  costHi := (147714253 / 2560000000)
  pair12 := {
    gainLo := (33690341 / 25000000)
    gainHi := (26952863 / 20000000)
    shiftedGain := (1347643149 / 1000000000)
    lowerLo := (131183421 / 200000000)
    lowerHi := (6559980313 / 10000000000)
    upperLo := (7236423543 / 5000000000)
    upperHi := (7237110167 / 5000000000)
    trialLo := (655998031 / 1000000000)
    trialHi := (14472847089 / 10000000000)
  }
  pair23 := {
    gainLo := (28491421 / 25000000)
    gainHi := (113968929 / 100000000)
    shiftedGain := (1139689289 / 1000000000)
    lowerLo := (103300257 / 312500000)
    lowerHi := (1653157 / 5000000)
    upperLo := (551926677 / 625000000)
    upperHi := (8831585923 / 10000000000)
    trialLo := (3306313997 / 10000000000)
    trialHi := (1766165367 / 2000000000)
  }
  aBox := ((653028197 / 1250000000), (5225151771 / 10000000000))
  bBox := ((501247487 / 500000000), (10026085641 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (147714253 / 2560000000)
  costHi := (59132233 / 1024000000)
  pair12 := {
    gainLo := (134758417 / 100000000)
    gainHi := (134761367 / 100000000)
    shiftedGain := (1347613669 / 1000000000)
    lowerLo := (6558363109 / 10000000000)
    lowerHi := (1639792969 / 2500000000)
    upperLo := (2894843787 / 2000000000)
    upperHi := (7237795771 / 5000000000)
    trialLo := (6559171873 / 10000000000)
    trialHi := (7237109469 / 5000000000)
  }
  pair23 := {
    gainLo := (113962443 / 100000000)
    gainHi := (113965687 / 100000000)
    shiftedGain := (1139656869 / 1000000000)
    lowerLo := (1652451727 / 5000000000)
    lowerHi := (3305608879 / 10000000000)
    upperLo := (4415792609 / 5000000000)
    upperHi := (4416171961 / 5000000000)
    trialLo := (826402219 / 2500000000)
    trialHi := (8831585221 / 10000000000)
  }
  aBox := ((1305825241 / 2500000000), (1306056619 / 2500000000))
  bBox := ((10026084539 / 10000000000), (10027219693 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (59132233 / 1024000000)
  costHi := (4623341 / 80000000)
  pair12 := {
    gainLo := (134755471 / 100000000)
    gainHi := (6737921 / 5000000)
    shiftedGain := (1347584199 / 1000000000)
    lowerLo := (3278777831 / 5000000000)
    lowerHi := (3279181967 / 5000000000)
    upperLo := (28272637 / 19531250)
    upperHi := (226202533 / 156250000)
    trialLo := (6558363931 / 10000000000)
    trialHi := (14475590147 / 10000000000)
  }
  pair23 := {
    gainLo := (113959203 / 100000000)
    gainHi := (56981223 / 50000000)
    shiftedGain := (1139624459 / 1000000000)
    lowerLo := (660839807 / 2000000000)
    lowerHi := (3304904109 / 10000000000)
    upperLo := (8832343217 / 10000000000)
    upperHi := (4416550767 / 5000000000)
    trialLo := (1652452053 / 5000000000)
    trialHi := (441617161 / 500000000)
  }
  aBox := ((5222377033 / 10000000000), (5223301863 / 10000000000))
  bBox := ((10027218591 / 10000000000), (5014176499 / 5000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (4623341 / 80000000)
  costHi := (296126483 / 5120000000)
  pair12 := {
    gainLo := (67376263 / 50000000)
    gainHi := (67377737 / 50000000)
    shiftedGain := (1347554739 / 1000000000)
    lowerLo := (655674871 / 1000000000)
    lowerHi := (6557556487 / 10000000000)
    upperLo := (14476960713 / 10000000000)
    upperHi := (14478332043 / 10000000000)
    trialLo := (1639389121 / 2500000000)
    trialHi := (3619240179 / 2500000000)
  }
  pair23 := {
    gainLo := (28488991 / 25000000)
    gainHi := (56979603 / 50000000)
    shiftedGain := (1139592059 / 1000000000)
    lowerLo := (1651747483 / 5000000000)
    lowerHi := (330419969 / 1000000000)
    upperLo := (8833100829 / 10000000000)
    upperHi := (8833858759 / 10000000000)
    trialLo := (3304199687 / 10000000000)
    trialHi := (276034401 / 312500000)
  }
  aBox := ((2610726891 / 5000000000), (1305594483 / 2500000000))
  bBox := ((1253543987 / 1250000000), (10029485559 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (296126483 / 5120000000)
  costHi := (148179571 / 2560000000)
  pair12 := {
    gainLo := (67374791 / 50000000)
    gainHi := (134752529 / 100000000)
    shiftedGain := (1347525289 / 1000000000)
    lowerLo := (6555942251 / 10000000000)
    lowerHi := (3278374767 / 5000000000)
    upperLo := (3619582661 / 2500000000)
    upperHi := (2895940267 / 2000000000)
    trialLo := (6556749531 / 10000000000)
    trialHi := (14478330647 / 10000000000)
  }
  pair23 := {
    gainLo := (56976363 / 50000000)
    gainHi := (113955967 / 100000000)
    shiftedGain := (1139559669 / 1000000000)
    lowerLo := (206424453 / 625000000)
    lowerHi := (1651747811 / 5000000000)
    upperLo := (1766771611 / 2000000000)
    upperHi := (8834615599 / 10000000000)
    trialLo := (3303495619 / 10000000000)
    trialHi := (4416929029 / 5000000000)
  }
  aBox := ((5220531211 / 10000000000), (5221454681 / 10000000000))
  bBox := ((10029484457 / 10000000000), (5015308687 / 5000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (148179571 / 2560000000)
  costHi := (296591801 / 5120000000)
  pair12 := {
    gainLo := (67373319 / 50000000)
    gainHi := (26949917 / 20000000)
    shiftedGain := (1347495849 / 1000000000)
    lowerLo := (1638784003 / 2500000000)
    lowerHi := (1638985769 / 2500000000)
    upperLo := (14479699937 / 10000000000)
    upperHi := (2896214091 / 2000000000)
    trialLo := (6555943073 / 10000000000)
    trialHi := (723984997 / 500000000)
  }
  pair23 := {
    gainLo := (113949489 / 100000000)
    gainHi := (113952729 / 100000000)
    shiftedGain := (1139527289 / 1000000000)
    lowerLo := (82552197 / 250000000)
    lowerHi := (3302791903 / 10000000000)
    upperLo := (4417307447 / 5000000000)
    upperHi := (2208843013 / 2500000000)
    trialLo := (33027919 / 100000000)
    trialHi := (8834614897 / 10000000000)
  }
  aBox := ((521960917 / 1000000000), (5220532109 / 10000000000))
  bBox := ((10030616273 / 10000000000), (10031748629 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (296591801 / 5120000000)
  costHi := (14841223 / 256000000)
  pair12 := {
    gainLo := (8421481 / 6250000)
    gainHi := (134746641 / 100000000)
    shiftedGain := (1347466409 / 1000000000)
    lowerLo := (327716527 / 500000000)
    lowerHi := (1638784209 / 2500000000)
    upperLo := (14481069057 / 10000000000)
    upperHi := (14482438471 / 10000000000)
    trialLo := (6555136833 / 10000000000)
    trialHi := (724053453 / 500000000)
  }
  pair23 := {
    gainLo := (56973127 / 50000000)
    gainHi := (28487373 / 25000000)
    shiftedGain := (1139494919 / 1000000000)
    lowerLo := (1650692539 / 5000000000)
    lowerHi := (1651044267 / 5000000000)
    upperLo := (2208842837 / 2500000000)
    upperHi := (4418063943 / 5000000000)
    trialLo := (3302088531 / 10000000000)
    trialHi := (8835371351 / 10000000000)
  }
  aBox := ((652336013 / 1250000000), (5219610067 / 10000000000))
  bBox := ((1253968441 / 1250000000), (1254109847 / 1250000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (14841223 / 256000000)
  costHi := (297057119 / 5120000000)
  pair12 := {
    gainLo := (67370377 / 50000000)
    gainHi := (134743699 / 100000000)
    shiftedGain := (1347436989 / 1000000000)
    lowerLo := (6553525287 / 10000000000)
    lowerHi := (1638582841 / 2500000000)
    upperLo := (14482437073 / 10000000000)
    upperHi := (3620951579 / 2500000000)
    trialLo := (6554331361 / 10000000000)
    trialHi := (3620609269 / 2500000000)
  }
  pair23 := {
    gainLo := (113943019 / 100000000)
    gainHi := (113946257 / 100000000)
    shiftedGain := (1139462569 / 1000000000)
    lowerLo := (3300682409 / 10000000000)
    lowerHi := (3301385733 / 10000000000)
    upperLo := (4418063591 / 5000000000)
    upperHi := (552305223 / 625000000)
    trialLo := (330138573 / 1000000000)
    trialHi := (1767225437 / 2000000000)
  }
  aBox := ((2608883709 / 5000000000), (2609344501 / 5000000000))
  bBox := ((401315107 / 400000000), (5017004273 / 5000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (297057119 / 5120000000)
  costHi := (148644889 / 2560000000)
  pair12 := {
    gainLo := (134737813 / 100000000)
    gainHi := (134740757 / 100000000)
    shiftedGain := (1347407569 / 1000000000)
    lowerLo := (3276360263 / 5000000000)
    lowerHi := (6553526111 / 10000000000)
    upperLo := (7241902459 / 5000000000)
    upperHi := (14485173523 / 10000000000)
    trialLo := (1638381527 / 2500000000)
    trialHi := (14483804921 / 10000000000)
  }
  pair23 := {
    gainLo := (22787957 / 20000000)
    gainHi := (56971511 / 50000000)
    shiftedGain := (1139430219 / 1000000000)
    lowerLo := (412497511 / 1250000000)
    lowerHi := (3300683063 / 10000000000)
    upperLo := (552305179 / 625000000)
    upperHi := (1767527773 / 2000000000)
    trialLo := (165034153 / 500000000)
    trialHi := (8836882867 / 10000000000)
  }
  aBox := ((5216847407 / 10000000000), (1043553663 / 2000000000))
  bBox := ((5017003723 / 5000000000), (401405503 / 400000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (148644889 / 2560000000)
  costHi := (297522437 / 5120000000)
  pair12 := {
    gainLo := (67367437 / 50000000)
    gainHi := (16842227 / 12500000)
    shiftedGain := (1347378159 / 1000000000)
    lowerLo := (6551916531 / 10000000000)
    lowerHi := (131054427 / 200000000)
    upperLo := (115881377 / 80000000)
    upperHi := (3621634907 / 2500000000)
    trialLo := (6552721347 / 10000000000)
    trialHi := (452661629 / 312500000)
  }
  pair23 := {
    gainLo := (113936553 / 100000000)
    gainHi := (28484947 / 25000000)
    shiftedGain := (1139397879 / 1000000000)
    lowerLo := (1649639167 / 5000000000)
    lowerHi := (3299980743 / 10000000000)
    upperLo := (4418819081 / 5000000000)
    upperHi := (1104799193 / 1250000000)
    trialLo := (164999037 / 500000000)
    trialHi := (1767527633 / 2000000000)
  }
  aBox := ((521592837 / 1000000000), (326053019 / 625000000))
  bBox := ((2508784119 / 2500000000), (10036265499 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (297522437 / 5120000000)
  costHi := (37219387 / 640000000)
  pair12 := {
    gainLo := (26946387 / 20000000)
    gainHi := (134734877 / 100000000)
    shiftedGain := (1347348769 / 1000000000)
    lowerLo := (3275556377 / 5000000000)
    lowerHi := (1310383471 / 2000000000)
    upperLo := (14486538231 / 10000000000)
    upperHi := (14487905563 / 10000000000)
    trialLo := (818989669 / 1250000000)
    trialHi := (7243269117 / 5000000000)
  }
  pair23 := {
    gainLo := (113933321 / 100000000)
    gainHi := (28484139 / 25000000)
    shiftedGain := (1139365559 / 1000000000)
    lowerLo := (412322089 / 1250000000)
    lowerHi := (3299278989 / 10000000000)
    upperLo := (220959821 / 250000000)
    upperHi := (8839148071 / 10000000000)
    trialLo := (1649639493 / 5000000000)
    trialHi := (8838392843 / 10000000000)
  }
  aBox := ((521500971 / 1000000000), (5215929267 / 10000000000))
  bBox := ((10036264399 / 10000000000), (10037393049 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (37219387 / 640000000)
  costHi := (59597551 / 1024000000)
  pair12 := {
    gainLo := (134728997 / 100000000)
    gainHi := (67365969 / 50000000)
    shiftedGain := (1347319379 / 1000000000)
    lowerLo := (6550309469 / 10000000000)
    lowerHi := (3275556789 / 5000000000)
    upperLo := (2897580833 / 2000000000)
    upperHi := (14489270861 / 10000000000)
    trialLo := (262044543 / 400000000)
    trialHi := (1810988021 / 1250000000)
  }
  pair23 := {
    gainLo := (113930091 / 100000000)
    gainHi := (28483331 / 25000000)
    shiftedGain := (1139333239 / 1000000000)
    lowerLo := (659575131 / 2000000000)
    lowerHi := (1649288683 / 5000000000)
    upperLo := (1104893421 / 1250000000)
    upperHi := (8839901981 / 10000000000)
    trialLo := (3298577363 / 10000000000)
    trialHi := (8839147371 / 10000000000)
  }
  aBox := ((162940371 / 312500000), (2607505303 / 5000000000))
  bBox := ((200747839 / 200000000), (10038519677 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (59597551 / 1024000000)
  costHi := (149110207 / 2560000000)
  pair12 := {
    gainLo := (6736303 / 5000000)
    gainHi := (134729 / 100000)
    shiftedGain := (1347289999 / 1000000000)
    lowerLo := (3274753337 / 5000000000)
    lowerHi := (1637577573 / 2500000000)
    upperLo := (1811158683 / 1250000000)
    upperHi := (14490635523 / 10000000000)
    trialLo := (6550310289 / 10000000000)
    trialHi := (14489269467 / 10000000000)
  }
  pair23 := {
    gainLo := (113926861 / 100000000)
    gainHi := (56965047 / 50000000)
    shiftedGain := (1139300939 / 1000000000)
    lowerLo := (3297174729 / 10000000000)
    lowerHi := (3297876309 / 10000000000)
    upperLo := (4419950639 / 5000000000)
    upperHi := (442032787 / 500000000)
    trialLo := (1648938153 / 5000000000)
    trialHi := (8839901281 / 10000000000)
  }
  aBox := ((2606587279 / 5000000000), (5214092767 / 10000000000))
  bBox := ((5019259289 / 5000000000), (10039645751 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (149110207 / 2560000000)
  costHi := (298453073 / 5120000000)
  pair12 := {
    gainLo := (134723123 / 100000000)
    gainHi := (134726063 / 100000000)
    shiftedGain := (1347260629 / 1000000000)
    lowerLo := (204647003 / 312500000)
    lowerHi := (6549507497 / 10000000000)
    upperLo := (7245317063 / 5000000000)
    upperHi := (2898400003 / 2000000000)
    trialLo := (3274753747 / 5000000000)
    trialHi := (14490634129 / 10000000000)
  }
  pair23 := {
    gainLo := (113923633 / 100000000)
    gainHi := (7120429 / 6250000)
    shiftedGain := (1139268639 / 1000000000)
    lowerLo := (12876853 / 39062500)
    lowerHi := (3297175383 / 10000000000)
    upperLo := (8840655037 / 10000000000)
    upperHi := (8841408881 / 10000000000)
    trialLo := (164858769 / 500000000)
    trialHi := (27627047 / 31250000)
  }
  aBox := ((1303064479 / 2500000000), (5213175453 / 10000000000))
  bBox := ((2509911163 / 2500000000), (10040771087 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (298453073 / 5120000000)
  costHi := (74671433 / 1280000000)
  pair12 := {
    gainLo := (33680047 / 25000000)
    gainHi := (67361563 / 50000000)
    shiftedGain := (1347231259 / 1000000000)
    lowerLo := (3273951141 / 5000000000)
    lowerHi := (6548704919 / 10000000000)
    upperLo := (7245999309 / 5000000000)
    upperHi := (14493363407 / 10000000000)
    trialLo := (1637176229 / 2500000000)
    trialHi := (14491998621 / 10000000000)
  }
  pair23 := {
    gainLo := (22784081 / 20000000)
    gainHi := (28480909 / 25000000)
    shiftedGain := (1139236359 / 1000000000)
    lowerLo := (3295774137 / 10000000000)
    lowerHi := (1648237511 / 5000000000)
    upperLo := (4420704089 / 5000000000)
    upperHi := (8842161873 / 10000000000)
    trialLo := (3296475019 / 10000000000)
    trialHi := (8841408181 / 10000000000)
  }
  aBox := ((1042268389 / 2000000000), (5212258811 / 10000000000))
  bBox := ((10040769989 / 10000000000), (1255236961 / 1250000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (74671433 / 1280000000)
  costHi := (298918391 / 5120000000)
  pair12 := {
    gainLo := (67358627 / 50000000)
    gainHi := (134720191 / 100000000)
    shiftedGain := (1347201909 / 1000000000)
    lowerLo := (6547100957 / 10000000000)
    lowerHi := (51155493 / 78125000)
    upperLo := (14493362011 / 10000000000)
    upperHi := (2898945233 / 2000000000)
    trialLo := (6547903101 / 10000000000)
    trialHi := (7246681007 / 5000000000)
  }
  pair23 := {
    gainLo := (113917179 / 100000000)
    gainHi := (14240051 / 12500000)
    shiftedGain := (1139204079 / 1000000000)
    lowerLo := (3295074471 / 10000000000)
    lowerHi := (3295774791 / 10000000000)
    upperLo := (884216117 / 1000000000)
    upperHi := (1105364281 / 1250000000)
    trialLo := (823943697 / 2500000000)
    trialHi := (8842161173 / 10000000000)
  }
  aBox := ((5210426793 / 10000000000), (130283571 / 250000000))
  bBox := ((1004189459 / 1000000000), (10043019371 / 10000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (298918391 / 5120000000)
  costHi := (5983021 / 102400000)
  pair12 := {
    gainLo := (1683929 / 1250000)
    gainHi := (134717257 / 100000000)
    shiftedGain := (1347172569 / 1000000000)
    lowerLo := (6546299849 / 10000000000)
    lowerHi := (6547101779 / 10000000000)
    upperLo := (452960149 / 312500000)
    upperHi := (906005547 / 625000000)
    trialLo := (409193861 / 625000000)
    trialHi := (14494724771 / 10000000000)
  }
  pair23 := {
    gainLo := (113913953 / 100000000)
    gainHi := (56958591 / 50000000)
    shiftedGain := (1139171819 / 1000000000)
    lowerLo := (411796867 / 1250000000)
    lowerHi := (26360601 / 80000000)
    upperLo := (1768582709 / 2000000000)
    upperHi := (1105458309 / 1250000000)
    trialLo := (1647537561 / 5000000000)
    trialHi := (2210728387 / 2500000000)
  }
  aBox := ((5209512013 / 10000000000), (5210427687 / 10000000000))
  bBox := ((10043018273 / 10000000000), (2511035671 / 2500000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (5983021 / 102400000)
  costHi := (299383709 / 5120000000)
  pair12 := {
    gainLo := (134711387 / 100000000)
    gainHi := (134714323 / 100000000)
    shiftedGain := (1347143229 / 1000000000)
    lowerLo := (6545499229 / 10000000000)
    lowerHi := (6546300671 / 10000000000)
    upperLo := (3624021839 / 2500000000)
    upperHi := (7248725353 / 5000000000)
    trialLo := (1636575167 / 2500000000)
    trialHi := (14496087359 / 10000000000)
  }
  pair23 := {
    gainLo := (113910729 / 100000000)
    gainHi := (28478489 / 25000000)
    shiftedGain := (1139139559 / 1000000000)
    lowerLo := (823418991 / 2500000000)
    lowerHi := (3294375589 / 10000000000)
    upperLo := (884366577 / 1000000000)
    upperHi := (8844418081 / 10000000000)
    trialLo := (1647187793 / 5000000000)
    trialHi := (8843665773 / 10000000000)
  }
  aBox := ((5208598051 / 10000000000), (5209512907 / 10000000000))
  bBox := ((10044141587 / 10000000000), (5022632541 / 5000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (299383709 / 5120000000)
  costHi := (18726023 / 320000000)
  pair12 := {
    gainLo := (26941691 / 20000000)
    gainHi := (13471139 / 10000000)
    shiftedGain := (1347113899 / 1000000000)
    lowerLo := (3272349549 / 5000000000)
    lowerHi := (6545500051 / 10000000000)
    upperLo := (1449744931 / 1000000000)
    upperHi := (7249406013 / 5000000000)
    trialLo := (409093753 / 625000000)
    trialHi := (14497449313 / 10000000000)
  }
  pair23 := {
    gainLo := (56953753 / 50000000)
    gainHi := (28477683 / 25000000)
    shiftedGain := (1139107319 / 1000000000)
    lowerLo := (1646488669 / 5000000000)
    lowerHi := (3293676617 / 10000000000)
    upperLo := (8844417379 / 10000000000)
    upperHi := (2211292327 / 2500000000)
    trialLo := (1646838307 / 5000000000)
    trialHi := (4422208691 / 5000000000)
  }
  aBox := ((1301921189 / 2500000000), (162768717 / 312500000))
  bBox := ((2009052797 / 2000000000), (5023193373 / 5000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (18726023 / 320000000)
  costHi := (299849027 / 5120000000)
  pair12 := {
    gainLo := (5388221 / 4000000)
    gainHi := (67354229 / 50000000)
    shiftedGain := (1347084579 / 1000000000)
    lowerLo := (6543899729 / 10000000000)
    lowerHi := (81808749 / 125000000)
    upperLo := (1449881063 / 1000000000)
    upperHi := (14500172249 / 10000000000)
    trialLo := (6544699917 / 10000000000)
    trialHi := (14498810633 / 10000000000)
  }
  pair23 := {
    gainLo := (113904283 / 100000000)
    gainHi := (113907509 / 100000000)
    shiftedGain := (1139075089 / 1000000000)
    lowerLo := (1646139421 / 5000000000)
    lowerHi := (3292977991 / 10000000000)
    upperLo := (4422584303 / 5000000000)
    upperHi := (1769184077 / 2000000000)
    trialLo := (823244497 / 2500000000)
    trialHi := (8845168609 / 10000000000)
  }
  aBox := ((5206772129 / 10000000000), (5207685649 / 10000000000))
  bBox := ((200927713 / 200000000), (10047507679 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (299849027 / 5120000000)
  costHi := (150040843 / 2560000000)
  pair12 := {
    gainLo := (67351297 / 50000000)
    gainHi := (16838191 / 12500000)
    shiftedGain := (1347055279 / 1000000000)
    lowerLo := (6543100301 / 10000000000)
    lowerHi := (130878011 / 200000000)
    upperLo := (14500170853 / 10000000000)
    upperHi := (14501532767 / 10000000000)
    trialLo := (6543900547 / 10000000000)
    trialHi := (1812521357 / 1250000000)
  }
  pair23 := {
    gainLo := (56950531 / 50000000)
    gainHi := (56952143 / 50000000)
    shiftedGain := (1139042859 / 1000000000)
    lowerLo := (329158091 / 1000000000)
    lowerHi := (658455899 / 2000000000)
    upperLo := (8845919683 / 10000000000)
    upperHi := (8846670847 / 10000000000)
    trialLo := (823069873 / 2500000000)
    trialHi := (4422959843 / 5000000000)
  }
  aBox := ((5205860019 / 10000000000), (5206773021 / 10000000000))
  bBox := ((10047506583 / 10000000000), (10048628063 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (150040843 / 2560000000)
  costHi := (60062869 / 1024000000)
  pair12 := {
    gainLo := (26939933 / 20000000)
    gainHi := (134702597 / 100000000)
    shiftedGain := (1347025969 / 1000000000)
    lowerLo := (3271150817 / 5000000000)
    lowerHi := (3271550561 / 5000000000)
    upperLo := (14501531371 / 10000000000)
    upperHi := (3625723047 / 2500000000)
    trialLo := (6543101119 / 10000000000)
    trialHi := (7250765687 / 5000000000)
  }
  pair23 := {
    gainLo := (56948921 / 50000000)
    gainHi := (22780213 / 20000000)
    shiftedGain := (1139010649 / 1000000000)
    lowerLo := (3290883323 / 10000000000)
    lowerHi := (3291581563 / 10000000000)
    upperLo := (1769334029 / 2000000000)
    upperHi := (8847420927 / 10000000000)
    trialLo := (82289539 / 250000000)
    trialHi := (2211667537 / 2500000000)
  }
  aBox := ((5204948723 / 10000000000), (5205860911 / 10000000000))
  bBox := ((1256078371 / 1250000000), (2009949507 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (60062869 / 1024000000)
  costHi := (75136751 / 1280000000)
  pair12 := {
    gainLo := (134696737 / 100000000)
    gainHi := (33674917 / 25000000)
    shiftedGain := (1346996679 / 1000000000)
    lowerLo := (3270751727 / 5000000000)
    lowerHi := (1308460491 / 2000000000)
    upperLo := (14502890793 / 10000000000)
    upperHi := (14504250977 / 10000000000)
    trialLo := (1635575613 / 2500000000)
    trialHi := (3625722699 / 2500000000)
  }
  pair23 := {
    gainLo := (113894623 / 100000000)
    gainHi := (22779569 / 20000000)
    shiftedGain := (1138978449 / 1000000000)
    lowerLo := (3290186081 / 10000000000)
    lowerHi := (131635359 / 400000000)
    upperLo := (4423710113 / 5000000000)
    upperHi := (4424085313 / 5000000000)
    trialLo := (822720993 / 2500000000)
    trialHi := (8847420229 / 10000000000)
  }
  aBox := ((5204038091 / 10000000000), (1040989923 / 2000000000))
  bBox := ((251243661 / 250000000), (10050866277 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (75136751 / 1280000000)
  costHi := (300779663 / 5120000000)
  pair12 := {
    gainLo := (13469381 / 10000000)
    gainHi := (6734837 / 5000000)
    shiftedGain := (1346967399 / 1000000000)
    lowerLo := (40879411 / 62500000)
    lowerHi := (3270752137 / 5000000000)
    upperLo := (7252124791 / 5000000000)
    upperHi := (7252804567 / 5000000000)
    trialLo := (6541504271 / 10000000000)
    trialHi := (2900849917 / 2000000000)
  }
  pair23 := {
    gainLo := (22778281 / 20000000)
    gainHi := (56947313 / 50000000)
    shiftedGain := (1138946259 / 1000000000)
    lowerLo := (657897837 / 2000000000)
    lowerHi := (1645093367 / 5000000000)
    upperLo := (2212042481 / 2500000000)
    upperHi := (1106114993 / 1250000000)
    trialLo := (3290186731 / 10000000000)
    trialHi := (8848169927 / 10000000000)
  }
  aBox := ((5203128123 / 10000000000), (5204038983 / 10000000000))
  bBox := ((5025432591 / 5000000000), (10051984291 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (295195847 / 5120000000) (300779663 / 5120000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells09
