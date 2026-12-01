import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells01
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (273223 / 16000000)
  costHi := (22090499 / 1280000000)
  pair12 := {
    gainLo := (137933613 / 100000000)
    gainHi := (137952063 / 100000000)
    shiftedGain := (1379520629 / 1000000000)
    lowerLo := (7614766043 / 10000000000)
    lowerHi := (3811272243 / 5000000000)
    upperLo := (6413421433 / 5000000000)
    upperHi := (6418929079 / 5000000000)
    trialLo := (7622544483 / 10000000000)
    trialHi := (12826842869 / 10000000000)
  }
  pair23 := {
    gainLo := (58742447 / 50000000)
    gainHi := (11750551 / 10000000)
    shiftedGain := (1175055099 / 1000000000)
    lowerLo := (32748697 / 78125000)
    lowerHi := (4198133569 / 10000000000)
    upperLo := (393544489 / 500000000)
    upperHi := (7877636831 / 10000000000)
    trialLo := (2099066783 / 5000000000)
    trialHi := (7870889783 / 10000000000)
  }
  aBox := ((135037869 / 200000000), (6612104 / 9765625))
  bBox := ((10316979 / 12500000), (8273783969 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (22090499 / 1280000000)
  costHi := (11161579 / 640000000)
  pair12 := {
    gainLo := (27583047 / 20000000)
    gainHi := (8620851 / 6250000)
    shiftedGain := (1379336159 / 1000000000)
    lowerLo := (7607047197 / 10000000000)
    lowerHi := (7614767309 / 10000000000)
    upperLo := (6418928183 / 5000000000)
    upperHi := (12848802753 / 10000000000)
    trialLo := (3807383653 / 5000000000)
    trialHi := (12837856369 / 10000000000)
  }
  pair23 := {
    gainLo := (117464359 / 100000000)
    gainHi := (117484897 / 100000000)
    shiftedGain := (1174848969 / 1000000000)
    lowerLo := (4185577857 / 10000000000)
    lowerHi := (2095917067 / 5000000000)
    upperLo := (7877635847 / 10000000000)
    upperHi := (7884336637 / 10000000000)
    trialLo := (4191834131 / 10000000000)
    trialHi := (157552717 / 200000000)
  }
  aBox := ((6733547179 / 10000000000), (3375948159 / 5000000000))
  bBox := ((4136890451 / 5000000000), (4146712509 / 5000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (11161579 / 640000000)
  costHi := (22555817 / 1280000000)
  pair12 := {
    gainLo := (5515877 / 4000000)
    gainHi := (68957619 / 50000000)
    shiftedGain := (1379152379 / 1000000000)
    lowerLo := (3799692813 / 5000000000)
    lowerHi := (3803524229 / 5000000000)
    upperLo := (2569760193 / 2000000000)
    upperHi := (6429839829 / 5000000000)
    trialLo := (1521409691 / 2000000000)
    trialHi := (1606100121 / 1250000000)
  }
  pair23 := {
    gainLo := (58721951 / 50000000)
    gainHi := (58732181 / 50000000)
    shiftedGain := (1174643619 / 1000000000)
    lowerLo := (1044841531 / 2500000000)
    lowerHi := (1046394693 / 2500000000)
    upperLo := (7884335657 / 10000000000)
    upperHi := (7890990637 / 10000000000)
    trialLo := (4185578769 / 10000000000)
    trialHi := (394216783 / 500000000)
  }
  aBox := ((1343142559 / 2000000000), (269341999 / 400000000))
  bBox := ((4146711011 / 5000000000), (1039068683 / 1250000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (22555817 / 1280000000)
  costHi := (5697119 / 320000000)
  pair12 := {
    gainLo := (68939341 / 50000000)
    gainHi := (4309279 / 3125000)
    shiftedGain := (1378969279 / 1000000000)
    lowerLo := (7591780297 / 10000000000)
    lowerHi := (3799693441 / 5000000000)
    upperLo := (102877423 / 80000000)
    upperHi := (6435245033 / 5000000000)
    trialLo := (7599386879 / 10000000000)
    trialHi := (6429838939 / 5000000000)
  }
  pair23 := {
    gainLo := (58711761 / 50000000)
    gainHi := (23488781 / 20000000)
    shiftedGain := (1174439049 / 1000000000)
    lowerLo := (2086598639 / 5000000000)
    lowerHi := (4179367037 / 10000000000)
    upperLo := (394549483 / 500000000)
    upperHi := (1579519919 / 2000000000)
    trialLo := (2089683517 / 5000000000)
    trialHi := (7890989663 / 10000000000)
  }
  aBox := ((6698354553 / 10000000000), (268628621 / 400000000))
  bBox := ((4156273267 / 5000000000), (8331193119 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (5697119 / 320000000)
  costHi := (4604227 / 256000000)
  pair12 := {
    gainLo := (27572101 / 20000000)
    gainHi := (27575737 / 20000000)
    shiftedGain := (1378786849 / 1000000000)
    lowerLo := (7584230197 / 10000000000)
    lowerHi := (1897945387 / 2500000000)
    upperLo := (402202759 / 312500000)
    upperHi := (12881235151 / 10000000000)
    trialLo := (1518356309 / 2000000000)
    trialHi := (12870488291 / 10000000000)
  }
  pair23 := {
    gainLo := (7337701 / 6250000)
    gainHi := (4696941 / 4000000)
    shiftedGain := (1174235249 / 1000000000)
    lowerLo := (416706999 / 1000000000)
    lowerHi := (1043299547 / 2500000000)
    upperLo := (7897598621 / 10000000000)
    upperHi := (790416491 / 1000000000)
    trialLo := (834639637 / 2000000000)
    trialHi := (246799957 / 312500000)
  }
  aBox := ((6681439791 / 10000000000), (3349178611 / 5000000000))
  bBox := ((33324761 / 40000000), (333975551 / 400000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (4604227 / 256000000)
  costHi := (11626897 / 640000000)
  pair12 := {
    gainLo := (68921197 / 50000000)
    gainHi := (34465127 / 25000000)
    shiftedGain := (1378605079 / 1000000000)
    lowerLo := (947091843 / 1250000000)
    lowerHi := (1896057861 / 2500000000)
    upperLo := (12881233377 / 10000000000)
    upperHi := (12891915481 / 10000000000)
    trialLo := (7584231441 / 10000000000)
    trialHi := (644061669 / 500000000)
  }
  pair23 := {
    gainLo := (58691493 / 50000000)
    gainHi := (117403219 / 100000000)
    shiftedGain := (1174032189 / 1000000000)
    lowerLo := (1040246113 / 2500000000)
    lowerHi := (4167070897 / 10000000000)
    upperLo := (7904163939 / 10000000000)
    upperHi := (158213727 / 200000000)
    trialLo := (2083535447 / 5000000000)
    trialHi := (3952081971 / 5000000000)
  }
  aBox := ((1666235459 / 2500000000), (6681442403 / 10000000000))
  bBox := ((8349385963 / 10000000000), (2091790759 / 2500000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (11626897 / 640000000)
  costHi := (23486453 / 1280000000)
  pair12 := {
    gainLo := (34456087 / 25000000)
    gainHi := (137842397 / 100000000)
    shiftedGain := (1378423969 / 1000000000)
    lowerLo := (7569292957 / 10000000000)
    lowerHi := (7576735987 / 10000000000)
    upperLo := (12891913711 / 10000000000)
    upperHi := (12902532197 / 10000000000)
    trialLo := (473545999 / 625000000)
    trialHi := (6445956857 / 5000000000)
  }
  pair23 := {
    gainLo := (117362829 / 100000000)
    gainHi := (117382989 / 100000000)
    shiftedGain := (1173829889 / 1000000000)
    lowerLo := (2077469681 / 5000000000)
    lowerHi := (1040246339 / 2500000000)
    upperLo := (7910685381 / 10000000000)
    upperHi := (7917165287 / 10000000000)
    trialLo := (4160985353 / 10000000000)
    trialHi := (988835673 / 1250000000)
  }
  aBox := ((26595337 / 40000000), (3332472197 / 5000000000))
  bBox := ((4183580139 / 5000000000), (4192271237 / 5000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (23486453 / 1280000000)
  costHi := (2964889 / 160000000)
  pair12 := {
    gainLo := (27561273 / 20000000)
    gainHi := (137824351 / 100000000)
    shiftedGain := (1378243509 / 1000000000)
    lowerLo := (7561903461 / 10000000000)
    lowerHi := (1513858839 / 2000000000)
    upperLo := (12902530431 / 10000000000)
    upperHi := (12913087011 / 10000000000)
    trialLo := (473080887 / 625000000)
    trialHi := (6451265217 / 5000000000)
  }
  pair23 := {
    gainLo := (14667843 / 12500000)
    gainHi := (7335177 / 6250000)
    shiftedGain := (1173628319 / 1000000000)
    lowerLo := (414893403 / 1000000000)
    lowerHi := (4154940263 / 10000000000)
    upperLo := (7917164321 / 10000000000)
    upperHi := (3961801217 / 5000000000)
    trialLo := (207747013 / 500000000)
    trialHi := (1979291081 / 2500000000)
  }
  aBox := ((3316546777 / 5000000000), (6648836757 / 10000000000))
  bBox := ((8384539767 / 10000000000), (1050193833 / 1250000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (2964889 / 160000000)
  costHi := (23951771 / 1280000000)
  pair12 := {
    gainLo := (27557689 / 20000000)
    gainHi := (4306449 / 3125000)
    shiftedGain := (1378063679 / 1000000000)
    lowerLo := (7554565721 / 10000000000)
    lowerHi := (1512380939 / 2000000000)
    upperLo := (51652341 / 40000000)
    upperHi := (6461790223 / 5000000000)
    trialLo := (1890476173 / 2500000000)
    trialHi := (12913085253 / 10000000000)
  }
  pair23 := {
    gainLo := (117322731 / 100000000)
    gainHi := (117342747 / 100000000)
    shiftedGain := (1173427469 / 1000000000)
    lowerLo := (51787101 / 125000000)
    lowerHi := (4148934929 / 10000000000)
    upperLo := (7923601471 / 10000000000)
    upperHi := (7929998173 / 10000000000)
    trialLo := (2074467463 / 5000000000)
    trialHi := (3961800737 / 5000000000)
  }
  aBox := ((6617699663 / 10000000000), (1326619203 / 2000000000))
  bBox := ((2100387001 / 2500000000), (8418207691 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (23951771 / 1280000000)
  costHi := (2418443 / 128000000)
  pair12 := {
    gainLo := (137770587 / 100000000)
    gainHi := (4305889 / 3125000)
    shiftedGain := (1377884479 / 1000000000)
    lowerLo := (3773639403 / 5000000000)
    lowerHi := (151091339 / 200000000)
    upperLo := (201930917 / 156250000)
    upperHi := (6467006797 / 5000000000)
    trialLo := (7554566947 / 10000000000)
    trialHi := (12923578691 / 10000000000)
  }
  pair23 := {
    gainLo := (117302789 / 100000000)
    gainHi := (58661367 / 50000000)
    shiftedGain := (1173227339 / 1000000000)
    lowerLo := (4137040843 / 10000000000)
    lowerHi := (258935561 / 625000000)
    upperLo := (7929997213 / 10000000000)
    upperHi := (3968176599 / 5000000000)
    trialLo := (4142968973 / 10000000000)
    trialHi := (247812413 / 312500000)
  }
  aBox := ((6602633519 / 10000000000), (6617702079 / 10000000000))
  bBox := ((336728203 / 400000000), (2108633169 / 2500000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (2418443 / 128000000)
  costHi := (24417089 / 1280000000)
  pair12 := {
    gainLo := (137752791 / 100000000)
    gainHi := (13777059 / 10000000)
    shiftedGain := (1377705899 / 1000000000)
    lowerLo := (1508008441 / 2000000000)
    lowerHi := (7547280031 / 10000000000)
    upperLo := (40418787 / 31250000)
    upperHi := (12944386951 / 10000000000)
    trialLo := (1886820007 / 2500000000)
    trialHi := (12934011843 / 10000000000)
  }
  pair23 := {
    gainLo := (29320729 / 25000000)
    gainHi := (14662849 / 12500000)
    shiftedGain := (1173027919 / 1000000000)
    lowerLo := (4131151367 / 10000000000)
    lowerHi := (517130217 / 1250000000)
    upperLo := (99204403 / 125000000)
    upperHi := (1985667127 / 2500000000)
    trialLo := (4137041733 / 10000000000)
    trialHi := (7936352243 / 10000000000)
  }
  aBox := ((1317575543 / 2000000000), (1650658973 / 2500000000))
  bBox := ((8434530103 / 10000000000), (8450543093 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (24417089 / 1280000000)
  costHi := (6162437 / 320000000)
  pair12 := {
    gainLo := (27547011 / 20000000)
    gainHi := (68876397 / 50000000)
    shiftedGain := (1377527939 / 1000000000)
    lowerLo := (753285461 / 1000000000)
    lowerHi := (3770021713 / 5000000000)
    upperLo := (6472192601 / 5000000000)
    upperHi := (6477351083 / 5000000000)
    trialLo := (7540043423 / 10000000000)
    trialHi := (2588877041 / 2000000000)
  }
  pair23 := {
    gainLo := (117263113 / 100000000)
    gainHi := (117282919 / 100000000)
    shiftedGain := (1172829189 / 1000000000)
    lowerLo := (4125299597 / 10000000000)
    lowerHi := (4131152257 / 10000000000)
    upperLo := (7942667553 / 10000000000)
    upperHi := (397447207 / 500000000)
    trialLo := (2065576127 / 5000000000)
    trialHi := (1985666889 / 2500000000)
  }
  aBox := ((6573416681 / 10000000000), (6587880049 / 10000000000))
  bBox := ((105631757 / 125000000), (8466254543 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (6162437 / 320000000)
  costHi := (24882407 / 1280000000)
  pair12 := {
    gainLo := (137717379 / 100000000)
    gainHi := (68867529 / 50000000)
    shiftedGain := (1377350579 / 1000000000)
    lowerLo := (7525715539 / 10000000000)
    lowerHi := (7532855827 / 10000000000)
    upperLo := (647735021 / 500000000)
    upperHi := (12964959707 / 10000000000)
    trialLo := (470803489 / 625000000)
    trialHi := (12954700423 / 10000000000)
  }
  pair23 := {
    gainLo := (58621689 / 50000000)
    gainHi := (29315779 / 25000000)
    shiftedGain := (1172631159 / 1000000000)
    lowerLo := (4119484601 / 10000000000)
    lowerHi := (825060097 / 2000000000)
    upperLo := (7948943187 / 10000000000)
    upperHi := (497198817 / 625000000)
    trialLo := (2062650241 / 5000000000)
    trialHi := (794894319 / 1000000000)
  }
  aBox := ((6559235733 / 10000000000), (6573418977 / 10000000000))
  bBox := ((529140753 / 625000000), (530105111 / 625000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (24882407 / 1280000000)
  costHi := (12557533 / 640000000)
  pair12 := {
    gainLo := (68849881 / 50000000)
    gainHi := (68858691 / 50000000)
    shiftedGain := (1377173819 / 1000000000)
    lowerLo := (1879656029 / 2500000000)
    lowerHi := (470357297 / 625000000)
    upperLo := (2592991593 / 2000000000)
    upperHi := (3243790153 / 2500000000)
    trialLo := (7525716749 / 10000000000)
    trialHi := (810309873 / 625000000)
  }
  pair23 := {
    gainLo := (11722371 / 10000000)
    gainHi := (117243381 / 100000000)
    shiftedGain := (1172433809 / 1000000000)
    lowerLo := (514213219 / 1250000000)
    lowerHi := (4119485487 / 10000000000)
    upperLo := (3977590061 / 5000000000)
    upperHi := (7961379957 / 10000000000)
    trialLo := (1029871371 / 2500000000)
    trialHi := (63641441 / 80000000)
  }
  aBox := ((6545321333 / 10000000000), (6559237993 / 10000000000))
  bBox := ((2120419829 / 2500000000), (4248419197 / 5000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (12557533 / 640000000)
  costHi := (1013909 / 51200000)
  pair12 := {
    gainLo := (137682203 / 100000000)
    gainHi := (27539953 / 20000000)
    shiftedGain := (1376997649 / 1000000000)
    lowerLo := (3755789741 / 5000000000)
    lowerHi := (300745013 / 400000000)
    upperLo := (6487579437 / 5000000000)
    upperHi := (6492652953 / 5000000000)
    trialLo := (3759312661 / 5000000000)
    trialHi := (12975158877 / 10000000000)
  }
  pair23 := {
    gainLo := (29301027 / 25000000)
    gainHi := (117223713 / 100000000)
    shiftedGain := (1172237129 / 1000000000)
    lowerLo := (2053981217 / 5000000000)
    lowerHi := (822741327 / 2000000000)
    upperLo := (796137901 / 1000000000)
    upperHi := (1991885359 / 2500000000)
    trialLo := (514213329 / 1250000000)
    trialHi := (7961379013 / 10000000000)
  }
  aBox := ((6531660963 / 10000000000), (3272661779 / 5000000000))
  bBox := ((8496835969 / 10000000000), (8511736981 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (1013909 / 51200000)
  costHi := (799387 / 40000000)
  pair12 := {
    gainLo := (68832351 / 50000000)
    gainHi := (68841103 / 50000000)
    shiftedGain := (1376822059 / 1000000000)
    lowerLo := (7504581187 / 10000000000)
    lowerHi := (3755790343 / 5000000000)
    upperLo := (3246326043 / 2500000000)
    upperHi := (1624424503 / 1250000000)
    trialLo := (7511580683 / 10000000000)
    trialHi := (519412167 / 400000000)
  }
  pair23 := {
    gainLo := (117184573 / 100000000)
    gainHi := (117204111 / 100000000)
    shiftedGain := (1172041109 / 1000000000)
    lowerLo := (4102254621 / 10000000000)
    lowerHi := (2053981657 / 5000000000)
    upperLo := (1991885123 / 2500000000)
    upperHi := (1993416379 / 2500000000)
    trialLo := (4107963311 / 10000000000)
    trialHi := (1593508099 / 2000000000)
  }
  aBox := ((6518244103 / 10000000000), (1632915789 / 2500000000))
  bBox := ((2127933647 / 2500000000), (4263194011 / 5000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (799387 / 40000000)
  costHi := (25813043 / 1280000000)
  pair12 := {
    gainLo := (68823629 / 50000000)
    gainHi := (27532941 / 20000000)
    shiftedGain := (1376647049 / 1000000000)
    lowerLo := (1874407099 / 2500000000)
    lowerHi := (1876145597 / 2500000000)
    upperLo := (6497697147 / 5000000000)
    upperHi := (406419749 / 312500000)
    trialLo := (1500916477 / 2000000000)
    trialHi := (12995394297 / 10000000000)
  }
  pair23 := {
    gainLo := (58582551 / 50000000)
    gainHi := (1831009 / 1562500)
    shiftedGain := (1171845759 / 1000000000)
    lowerLo := (409658113 / 1000000000)
    lowerHi := (8204511 / 20000000)
    upperLo := (3986832287 / 5000000000)
    upperHi := (159595069 / 200000000)
    trialLo := (4102255497 / 10000000000)
    trialHi := (7973664577 / 10000000000)
  }
  aBox := ((3252529609 / 5000000000), (814780783 / 1250000000))
  bBox := ((8526385661 / 10000000000), (8540803183 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (25813043 / 1280000000)
  costHi := (13022851 / 640000000)
  pair12 := {
    gainLo := (137629871 / 100000000)
    gainHi := (137647261 / 100000000)
    shiftedGain := (1376472609 / 1000000000)
    lowerLo := (187268017 / 250000000)
    lowerHi := (7497629593 / 10000000000)
    upperLo := (13005430241 / 10000000000)
    upperHi := (1626926769 / 1250000000)
    trialLo := (749762959 / 1000000000)
    trialHi := (3251357561 / 2500000000)
  }
  pair23 := {
    gainLo := (23429139 / 20000000)
    gainHi := (23433021 / 20000000)
    shiftedGain := (1171651049 / 1000000000)
    lowerLo := (204547083 / 500000000)
    lowerHi := (2048291003 / 5000000000)
    upperLo := (797975251 / 1000000000)
    upperHi := (7985805539 / 10000000000)
    trialLo := (4096582003 / 10000000000)
    trialHi := (7979752513 / 10000000000)
  }
  aBox := ((6492096959 / 10000000000), (6505061349 / 10000000000))
  bBox := ((2135200213 / 2500000000), (8554991813 / 10000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (13022851 / 640000000)
  costHi := (26278361 / 1280000000)
  pair12 := {
    gainLo := (137612539 / 100000000)
    gainHi := (68814937 / 50000000)
    shiftedGain := (1376298739 / 1000000000)
    lowerLo := (7483856829 / 10000000000)
    lowerHi := (7490721873 / 10000000000)
    upperLo := (3253853107 / 2500000000)
    upperHi := (13025344129 / 10000000000)
    trialLo := (749072187 / 1000000000)
    trialHi := (13015412431 / 10000000000)
  }
  pair23 := {
    gainLo := (7320397 / 6250000)
    gainHi := (58572849 / 50000000)
    shiftedGain := (1171456979 / 1000000000)
    lowerLo := (2042667959 / 5000000000)
    lowerHi := (2045471267 / 5000000000)
    upperLo := (7985804601 / 10000000000)
    upperHi := (3995911041 / 5000000000)
    trialLo := (4090942531 / 10000000000)
    trialHi := (1996451151 / 2500000000)
  }
  aBox := ((6479347919 / 10000000000), (6492099061 / 10000000000))
  bBox := ((855498951 / 1000000000), (8568963383 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (26278361 / 1280000000)
  costHi := (1325551 / 64000000)
  pair12 := {
    gainLo := (68797631 / 50000000)
    gainHi := (68806271 / 50000000)
    shiftedGain := (1376125419 / 1000000000)
    lowerLo := (7477036437 / 10000000000)
    lowerHi := (3741929009 / 5000000000)
    upperLo := (13025342409 / 10000000000)
    upperHi := (13035222291 / 10000000000)
    trialLo := (1496771603 / 2000000000)
    trialHi := (3256335603 / 2500000000)
  }
  pair23 := {
    gainLo := (914899 / 781250)
    gainHi := (23425271 / 20000000)
    shiftedGain := (1171263549 / 1000000000)
    lowerLo := (2039881663 / 5000000000)
    lowerHi := (4085336789 / 10000000000)
    upperLo := (7991821147 / 10000000000)
    upperHi := (49986273 / 62500000)
    trialLo := (2042668393 / 5000000000)
    trialHi := (159836423 / 200000000)
  }
  aBox := ((3233401823 / 5000000000), (1295869999 / 2000000000))
  bBox := ((8568961107 / 10000000000), (4291363189 / 5000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (1325551 / 64000000)
  costHi := (26743679 / 1280000000)
  pair12 := {
    gainLo := (137578039 / 100000000)
    gainHi := (27519053 / 20000000)
    shiftedGain := (1375952649 / 1000000000)
    lowerLo := (1494051743 / 2000000000)
    lowerHi := (7477037623 / 10000000000)
    upperLo := (6517610287 / 5000000000)
    upperHi := (6522524797 / 5000000000)
    trialLo := (373851881 / 500000000)
    trialHi := (13035220577 / 10000000000)
  }
  pair23 := {
    gainLo := (117087853 / 100000000)
    gainHi := (4684283 / 4000000)
    shiftedGain := (1171070749 / 1000000000)
    lowerLo := (4074223027 / 10000000000)
    lowerHi := (815952839 / 2000000000)
    upperLo := (7997802747 / 10000000000)
    upperHi := (2000937809 / 2500000000)
    trialLo := (127492631 / 312500000)
    trialHi := (31991211 / 40000000)
  }
  aBox := ((129089111 / 200000000), (1293361139 / 2000000000))
  bBox := ((8582724129 / 10000000000), (8596289487 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (26743679 / 1280000000)
  costHi := (13488169 / 640000000)
  pair12 := {
    gainLo := (13756087 / 10000000)
    gainHi := (68789021 / 50000000)
    shiftedGain := (1375780419 / 1000000000)
    lowerLo := (1865880819 / 2500000000)
    lowerHi := (7470259897 / 10000000000)
    upperLo := (13045047881 / 10000000000)
    upperHi := (6527413207 / 5000000000)
    trialLo := (3735129947 / 5000000000)
    trialHi := (3261261971 / 2500000000)
  }
  pair23 := {
    gainLo := (14633587 / 12500000)
    gainHi := (7317991 / 6250000)
    shiftedGain := (1170878559 / 1000000000)
    lowerLo := (2034357519 / 5000000000)
    lowerHi := (2037111947 / 5000000000)
    upperLo := (4001875153 / 5000000000)
    upperHi := (8009664717 / 10000000000)
    trialLo := (4074223891 / 10000000000)
    trialHi := (8003750309 / 10000000000)
  }
  aBox := ((100660889 / 156250000), (6454457573 / 10000000000))
  bBox := ((8596287263 / 10000000000), (860965941 / 1000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (13488169 / 640000000)
  costHi := (27208997 / 1280000000)
  pair12 := {
    gainLo := (27508751 / 20000000)
    gainHi := (137560873 / 100000000)
    shiftedGain := (1375608729 / 1000000000)
    lowerLo := (7456829739 / 10000000000)
    lowerHi := (3731762227 / 5000000000)
    upperLo := (2610964941 / 2000000000)
    upperHi := (81653457 / 62500000)
    trialLo := (7463524451 / 10000000000)
    trialHi := (3263706177 / 2500000000)
  }
  pair23 := {
    gainLo := (117049599 / 100000000)
    gainHi := (117068699 / 100000000)
    shiftedGain := (1170686989 / 1000000000)
    lowerLo := (812647703 / 2000000000)
    lowerHi := (2034357951 / 5000000000)
    upperLo := (8009663789 / 10000000000)
    upperHi := (801554501 / 1000000000)
    trialLo := (4068715899 / 10000000000)
    trialHi := (500603987 / 625000000)
  }
  aBox := ((3215160189 / 5000000000), (1288459779 / 2000000000))
  bBox := ((860965721 / 1000000000), (2155710879 / 2500000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (27208997 / 1280000000)
  costHi := (3430207 / 160000000)
  pair12 := {
    gainLo := (34381673 / 25000000)
    gainHi := (68771879 / 50000000)
    shiftedGain := (1375437579 / 1000000000)
    lowerLo := (7450176951 / 10000000000)
    lowerHi := (7456830913 / 10000000000)
    upperLo := (6532275707 / 5000000000)
    upperHi := (6537115603 / 5000000000)
    trialLo := (745683091 / 1000000000)
    trialHi := (13064551417 / 10000000000)
  }
  pair23 := {
    gainLo := (117030563 / 100000000)
    gainHi := (58524801 / 50000000)
    shiftedGain := (1170496019 / 1000000000)
    lowerLo := (811558697 / 2000000000)
    lowerHi := (4063239377 / 10000000000)
    upperLo := (1603108817 / 2000000000)
    upperHi := (1002674009 / 1250000000)
    trialLo := (2031619687 / 5000000000)
    trialHi := (1001943011 / 1250000000)
  }
  aBox := ((1604629861 / 2500000000), (3215161177 / 5000000000))
  bBox := ((431142067 / 500000000), (8635848393 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (273223 / 16000000) (3430207 / 160000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells01
