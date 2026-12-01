import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells15
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (4962539663 / 81920000000)
  costHi := (2481386161 / 40960000000)
  pair12 := {
    gainLo := (6728817 / 5000000)
    gainHi := (33644131 / 25000000)
    shiftedGain := (1345765239 / 1000000000)
    lowerLo := (325443323 / 500000000)
    lowerHi := (6508916071 / 10000000000)
    upperLo := (14559894941 / 10000000000)
    upperHi := (14559979903 / 10000000000)
    trialLo := (1627229017 / 2500000000)
    trialHi := (454996717 / 312500000)
  }
  pair23 := {
    gainLo := (1422029 / 1250000)
    gainHi := (56881261 / 50000000)
    shiftedGain := (1137625219 / 1000000000)
    lowerLo := (3261639057 / 10000000000)
    lowerHi := (815420621 / 2500000000)
    upperLo := (1775761997 / 2000000000)
    upperHi := (8878856653 / 10000000000)
    trialLo := (3261682481 / 10000000000)
    trialHi := (2219702497 / 2500000000)
  }
  aBox := ((645864413 / 1250000000), (1033394311 / 2000000000))
  bBox := ((5048238729 / 5000000000), (315517087 / 312500000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (2481386161 / 40960000000)
  costHi := (4963004981 / 81920000000)
  pair12 := {
    gainLo := (134576159 / 100000000)
    gainHi := (134576343 / 100000000)
    shiftedGain := (1345763429 / 1000000000)
    lowerLo := (6508817661 / 10000000000)
    lowerHi := (6508867271 / 10000000000)
    upperLo := (2911995703 / 2000000000)
    upperHi := (3640015869 / 2500000000)
    trialLo := (1627216817 / 2500000000)
    trialHi := (7279989259 / 5000000000)
  }
  pair23 := {
    gainLo := (56881061 / 50000000)
    gainHi := (113762323 / 100000000)
    shiftedGain := (1137623229 / 1000000000)
    lowerLo := (3261596493 / 10000000000)
    lowerHi := (652327941 / 2000000000)
    upperLo := (8878855957 / 10000000000)
    upperHi := (1109862799 / 1250000000)
    trialLo := (1630819851 / 5000000000)
    trialHi := (221971399 / 250000000)
  }
  aBox := ((2583430039 / 5000000000), (2583458091 / 5000000000))
  bBox := ((1262068213 / 1250000000), (10096614849 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (4963004981 / 81920000000)
  costHi := (124080941 / 2048000000)
  pair12 := {
    gainLo := (67287989 / 50000000)
    gainHi := (67288081 / 50000000)
    shiftedGain := (1345761619 / 1000000000)
    lowerLo := (203399027 / 312500000)
    lowerHi := (6508818473 / 10000000000)
    upperLo := (1820007761 / 1250000000)
    upperHi := (1820018381 / 1250000000)
    trialLo := (650881847 / 1000000000)
    trialHi := (14560062091 / 10000000000)
  }
  pair23 := {
    gainLo := (113761923 / 100000000)
    gainHi := (910097 / 800000)
    shiftedGain := (1137621249 / 1000000000)
    lowerLo := (652310743 / 2000000000)
    lowerHi := (3261597141 / 10000000000)
    upperLo := (138732839 / 156250000)
    upperHi := (4439474181 / 5000000000)
    trialLo := (1630798569 / 5000000000)
    trialHi := (8878901699 / 10000000000)
  }
  aBox := ((1291701177 / 2500000000), (1033372191 / 2000000000))
  bBox := ((1262076721 / 1250000000), (2524170773 / 2500000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (124080941 / 2048000000)
  costHi := (4963470299 / 81920000000)
  pair12 := {
    gainLo := (67287899 / 50000000)
    gainHi := (134575981 / 100000000)
    shiftedGain := (1345759809 / 1000000000)
    lowerLo := (6508720337 / 10000000000)
    lowerHi := (1627192419 / 2500000000)
    upperLo := (728007283 / 500000000)
    upperHi := (7280115079 / 5000000000)
    trialLo := (6508769673 / 10000000000)
    trialHi := (14560145663 / 10000000000)
  }
  pair23 := {
    gainLo := (4550469 / 4000000)
    gainHi := (56880963 / 50000000)
    shiftedGain := (1137619259 / 1000000000)
    lowerLo := (203844447 / 625000000)
    lowerHi := (3261554363 / 10000000000)
    upperLo := (4439473833 / 5000000000)
    upperHi := (8878994101 / 10000000000)
    trialLo := (81538859 / 250000000)
    trialHi := (8878947669 / 10000000000)
  }
  aBox := ((516674963 / 1000000000), (1033361117 / 2000000000))
  bBox := ((10096682011 / 10000000000), (5048375487 / 5000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (4963470299 / 81920000000)
  costHi := (2481851479 / 40960000000)
  pair12 := {
    gainLo := (134575617 / 100000000)
    gainHi := (134575801 / 100000000)
    shiftedGain := (1345758009 / 1000000000)
    lowerLo := (6508671541 / 10000000000)
    lowerHi := (1627180287 / 2500000000)
    upperLo := (1456022877 / 1000000000)
    upperHi := (14560313729 / 10000000000)
    trialLo := (1301744229 / 2000000000)
    trialHi := (14560228773 / 10000000000)
  }
  pair23 := {
    gainLo := (56880763 / 50000000)
    gainHi := (1777527 / 1562500)
    shiftedGain := (1137617279 / 1000000000)
    lowerLo := (26091747 / 80000000)
    lowerHi := (16307559 / 50000000)
    upperLo := (1775798681 / 2000000000)
    upperHi := (887904007 / 1000000000)
    trialLo := (3261511797 / 10000000000)
    trialHi := (8670892 / 9765625)
  }
  aBox := ((2583347131 / 5000000000), (5166750507 / 10000000000))
  bBox := ((10096749893 / 10000000000), (5048409607 / 5000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (2481851479 / 40960000000)
  costHi := (4963935617 / 81920000000)
  pair12 := {
    gainLo := (33643859 / 25000000)
    gainHi := (6728781 / 5000000)
    shiftedGain := (1345756199 / 1000000000)
    lowerLo := (1301724549 / 2000000000)
    lowerHi := (203396011 / 312500000)
    upperLo := (14560312341 / 10000000000)
    upperHi := (145603973 / 100000000)
    trialLo := (6508672349 / 10000000000)
    trialHi := (1820039043 / 1250000000)
  }
  pair23 := {
    gainLo := (113761327 / 100000000)
    gainHi := (113761529 / 100000000)
    shiftedGain := (1137615289 / 1000000000)
    lowerLo := (1630712799 / 5000000000)
    lowerHi := (3261469023 / 10000000000)
    upperLo := (4439519687 / 5000000000)
    upperHi := (8879086039 / 10000000000)
    trialLo := (163073451 / 500000000)
    trialHi := (8879039377 / 10000000000)
  }
  aBox := ((1033327779 / 2000000000), (5166695139 / 10000000000))
  bBox := ((5048409067 / 5000000000), (10096887453 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (4963935617 / 81920000000)
  costHi := (1241042069 / 20480000000)
  pair12 := {
    gainLo := (26915051 / 20000000)
    gainHi := (134575439 / 100000000)
    shiftedGain := (1345754389 / 1000000000)
    lowerLo := (6508573951 / 10000000000)
    lowerHi := (6508623557 / 10000000000)
    upperLo := (1820049489 / 1250000000)
    upperHi := (1456048087 / 1000000000)
    trialLo := (3254311777 / 5000000000)
    trialHi := (2912079183 / 2000000000)
  }
  pair23 := {
    gainLo := (113761129 / 100000000)
    gainHi := (11376133 / 10000000)
    shiftedGain := (1137613299 / 1000000000)
    lowerLo := (3261383037 / 10000000000)
    lowerHi := (1630713123 / 5000000000)
    upperLo := (8879085343 / 10000000000)
    upperHi := (69368217 / 78125000)
    trialLo := (3261426243 / 10000000000)
    trialHi := (4439542673 / 5000000000)
  }
  aBox := ((1291645919 / 2500000000), (5166639773 / 10000000000))
  bBox := ((2524221593 / 2500000000), (10096955511 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (1241042069 / 20480000000)
  costHi := (992880187 / 16384000000)
  pair12 := {
    gainLo := (5383003 / 4000000)
    gainHi := (67287629 / 50000000)
    shiftedGain := (1345752579 / 1000000000)
    lowerLo := (6508525427 / 10000000000)
    lowerHi := (6508574763 / 10000000000)
    upperLo := (7280239741 / 5000000000)
    upperHi := (14560563977 / 10000000000)
    trialLo := (162714369 / 250000000)
    trialHi := (2912095897 / 2000000000)
  }
  pair23 := {
    gainLo := (11376093 / 10000000)
    gainHi := (28440283 / 25000000)
    shiftedGain := (1137611319 / 1000000000)
    lowerLo := (3261340261 / 10000000000)
    lowerHi := (652276737 / 2000000000)
    upperLo := (221978277 / 250000000)
    upperHi := (8879177743 / 10000000000)
    trialLo := (1630691841 / 5000000000)
    trialHi := (8879131083 / 10000000000)
  }
  aBox := ((2583264229 / 5000000000), (5166584553 / 10000000000))
  bBox := ((1009695443 / 1000000000), (10097023567 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (992880187 / 16384000000)
  costHi := (2482316797 / 40960000000)
  pair12 := {
    gainLo := (67287447 / 50000000)
    gainHi := (67287539 / 50000000)
    shiftedGain := (1345750779 / 1000000000)
    lowerLo := (3254238317 / 5000000000)
    lowerHi := (6508526239 / 10000000000)
    upperLo := (14560562589 / 10000000000)
    upperHi := (7280323773 / 5000000000)
    trialLo := (1627131559 / 2500000000)
    trialHi := (455017581 / 312500000)
  }
  pair23 := {
    gainLo := (28440183 / 25000000)
    gainHi := (113760933 / 100000000)
    shiftedGain := (1137609329 / 1000000000)
    lowerLo := (3261297701 / 10000000000)
    lowerHi := (3261340909 / 10000000000)
    upperLo := (8879177047 / 10000000000)
    upperHi := (8879223479 / 10000000000)
    trialLo := (1630670453 / 5000000000)
    trialHi := (177583541 / 200000000)
  }
  aBox := ((5166473241 / 10000000000), (1033305867 / 2000000000))
  bBox := ((10097022487 / 10000000000), (10097091623 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (2482316797 / 40960000000)
  costHi := (4964866253 / 81920000000)
  pair12 := {
    gainLo := (134574713 / 100000000)
    gainHi := (134574897 / 100000000)
    shiftedGain := (1345748969 / 1000000000)
    lowerLo := (3254213921 / 5000000000)
    lowerHi := (3254238723 / 5000000000)
    upperLo := (7280323079 / 5000000000)
    upperHi := (7280365557 / 5000000000)
    trialLo := (6508477443 / 10000000000)
    trialHi := (14560646161 / 10000000000)
  }
  pair23 := {
    gainLo := (113760533 / 100000000)
    gainHi := (22752147 / 20000000)
    shiftedGain := (1137607349 / 1000000000)
    lowerLo := (1630627463 / 5000000000)
    lowerHi := (3261298349 / 10000000000)
    upperLo := (8879222783 / 10000000000)
    upperHi := (1775853889 / 2000000000)
    trialLo := (1630649173 / 5000000000)
    trialHi := (4439611393 / 5000000000)
  }
  aBox := ((129160447 / 250000000), (2583237059 / 5000000000))
  bBox := ((5048545271 / 5000000000), (631072491 / 625000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (4964866253 / 81920000000)
  costHi := (155159341 / 2560000000)
  pair12 := {
    gainLo := (33643633 / 25000000)
    gainHi := (33643679 / 25000000)
    shiftedGain := (1345747159 / 1000000000)
    lowerLo := (6508379051 / 10000000000)
    lowerHi := (3254214327 / 5000000000)
    upperLo := (7280364863 / 5000000000)
    upperHi := (7280407341 / 5000000000)
    trialLo := (6508428651 / 10000000000)
    trialHi := (14560729729 / 10000000000)
  }
  pair23 := {
    gainLo := (22752067 / 20000000)
    gainHi := (14220067 / 12500000)
    shiftedGain := (1137605359 / 1000000000)
    lowerLo := (3261212367 / 10000000000)
    lowerHi := (1630627787 / 5000000000)
    upperLo := (8879268749 / 10000000000)
    upperHi := (443965759 / 500000000)
    trialLo := (3261255571 / 10000000000)
    trialHi := (554954297 / 625000000)
  }
  aBox := ((1033272533 / 2000000000), (5166418757 / 10000000000))
  bBox := ((1262144847 / 1250000000), (10097227909 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (155159341 / 2560000000)
  costHi := (4965331571 / 81920000000)
  pair12 := {
    gainLo := (8410897 / 6250000)
    gainHi := (26914907 / 20000000)
    shiftedGain := (1345745349 / 1000000000)
    lowerLo := (650833053 / 1000000000)
    lowerHi := (6508379863 / 10000000000)
    upperLo := (14560813293 / 10000000000)
    upperHi := (14560897787 / 10000000000)
    trialLo := (325418993 / 500000000)
    trialHi := (910050831 / 625000000)
  }
  pair23 := {
    gainLo := (14220017 / 12500000)
    gainHi := (56880169 / 50000000)
    shiftedGain := (1137603379 / 1000000000)
    lowerLo := (3261169593 / 10000000000)
    lowerHi := (652242603 / 2000000000)
    upperLo := (2219828621 / 2500000000)
    upperHi := (1775872229 / 2000000000)
    trialLo := (815303253 / 2500000000)
    trialHi := (8879314487 / 10000000000)
  }
  aBox := ((5166307453 / 10000000000), (5166363543 / 10000000000))
  bBox := ((10097226829 / 10000000000), (252432399 / 250000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (4965331571 / 81920000000)
  costHi := (496556423 / 8192000000)
  pair12 := {
    gainLo := (134574171 / 100000000)
    gainHi := (26914871 / 20000000)
    shiftedGain := (1345743549 / 1000000000)
    lowerLo := (6508281741 / 10000000000)
    lowerHi := (3254165671 / 5000000000)
    upperLo := (14560896399 / 10000000000)
    upperHi := (14560981353 / 10000000000)
    trialLo := (6508331339 / 10000000000)
    trialHi := (7280448201 / 5000000000)
  }
  pair23 := {
    gainLo := (56879969 / 50000000)
    gainHi := (113760139 / 100000000)
    shiftedGain := (1137601389 / 1000000000)
    lowerLo := (652225407 / 2000000000)
    lowerHi := (3261170241 / 10000000000)
    upperLo := (8879360449 / 10000000000)
    upperHi := (8879406879 / 10000000000)
    trialLo := (1630585119 / 5000000000)
    trialHi := (2219840113 / 2500000000)
  }
  aBox := ((5166252241 / 10000000000), (516630833 / 1000000000))
  bBox := ((63108093 / 62500000), (1009736401 / 1000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (496556423 / 8192000000)
  costHi := (4965796889 / 81920000000)
  pair12 := {
    gainLo := (13457399 / 10000000)
    gainHi := (67287087 / 50000000)
    shiftedGain := (1345741739 / 1000000000)
    lowerLo := (813529119 / 1250000000)
    lowerHi := (813535319 / 1250000000)
    upperLo := (2912195993 / 2000000000)
    upperHi := (7280532459 / 5000000000)
    trialLo := (6508282549 / 10000000000)
    trialHi := (14219707 / 9765625)
  }
  pair23 := {
    gainLo := (113759739 / 100000000)
    gainHi := (113759941 / 100000000)
    shiftedGain := (1137599409 / 1000000000)
    lowerLo := (1630542131 / 5000000000)
    lowerHi := (1630563841 / 5000000000)
    upperLo := (8879406183 / 10000000000)
    upperHi := (8879452843 / 10000000000)
    trialLo := (3261127679 / 10000000000)
    trialHi := (4439703093 / 5000000000)
  }
  aBox := ((1033239377 / 2000000000), (2583126559 / 5000000000))
  bBox := ((1009736293 / 1000000000), (10097432239 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (4965796889 / 81920000000)
  costHi := (1241507387 / 20480000000)
  pair12 := {
    gainLo := (13457381 / 10000000)
    gainHi := (134573993 / 100000000)
    shiftedGain := (1345739929 / 1000000000)
    lowerLo := (6508184433 / 10000000000)
    lowerHi := (6508233763 / 10000000000)
    upperLo := (1456106353 / 1000000000)
    upperHi := (7280574011 / 5000000000)
    trialLo := (40676461 / 62500000)
    trialHi := (14561063533 / 10000000000)
  }
  pair23 := {
    gainLo := (113759541 / 100000000)
    gainHi := (56879871 / 50000000)
    shiftedGain := (1137597419 / 1000000000)
    lowerLo := (407630213 / 1250000000)
    lowerHi := (3261084909 / 10000000000)
    upperLo := (8879452147 / 10000000000)
    upperHi := (554968661 / 625000000)
    trialLo := (1630542453 / 5000000000)
    trialHi := (177589043 / 200000000)
  }
  aBox := ((2583070911 / 5000000000), (2583098881 / 5000000000))
  bBox := ((5048715579 / 5000000000), (10097500107 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (1241507387 / 20480000000)
  costHi := (4966262207 / 81920000000)
  pair12 := {
    gainLo := (134573629 / 100000000)
    gainHi := (134573813 / 100000000)
    shiftedGain := (1345738129 / 1000000000)
    lowerLo := (3254067823 / 5000000000)
    lowerHi := (1301637049 / 2000000000)
    upperLo := (7280573317 / 5000000000)
    upperHi := (7280615793 / 5000000000)
    trialLo := (3254092621 / 5000000000)
    trialHi := (14561146637 / 10000000000)
  }
  pair23 := {
    gainLo := (56879671 / 50000000)
    gainHi := (14219943 / 12500000)
    shiftedGain := (1137595439 / 1000000000)
    lowerLo := (815249733 / 2500000000)
    lowerHi := (203815147 / 625000000)
    upperLo := (221987447 / 250000000)
    upperHi := (8879544539 / 10000000000)
    trialLo := (3261042349 / 10000000000)
    trialHi := (8879497883 / 10000000000)
  }
  aBox := ((5166086469 / 10000000000), (5166142699 / 10000000000))
  bBox := ((5048749513 / 5000000000), (2524392083 / 2500000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (4966262207 / 81920000000)
  costHi := (2483247433 / 40960000000)
  pair12 := {
    gainLo := (16821681 / 12500000)
    gainHi := (2102713 / 1562500)
    shiftedGain := (1345736319 / 1000000000)
    lowerLo := (325404343 / 500000000)
    lowerHi := (3254068229 / 5000000000)
    upperLo := (7280615099 / 5000000000)
    upperHi := (291226303 / 200000000)
    trialLo := (1301627291 / 2000000000)
    trialHi := (14561230201 / 10000000000)
  }
  pair23 := {
    gainLo := (14219893 / 12500000)
    gainHi := (22751869 / 20000000)
    shiftedGain := (1137593449 / 1000000000)
    lowerLo := (407619547 / 1250000000)
    lowerHi := (163049979 / 500000000)
    upperLo := (8879543843 / 10000000000)
    upperHi := (887959027 / 1000000000)
    trialLo := (3260999577 / 10000000000)
    trialHi := (4439771923 / 5000000000)
  }
  aBox := ((2583015631 / 5000000000), (2583043673 / 5000000000))
  bBox := ((2524391813 / 2500000000), (10097636377 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (2483247433 / 40960000000)
  costHi := (198669101 / 3276800000)
  pair12 := {
    gainLo := (134573267 / 100000000)
    gainHi := (134573451 / 100000000)
    shiftedGain := (1345734509 / 1000000000)
    lowerLo := (3254019037 / 5000000000)
    lowerHi := (6508087671 / 10000000000)
    upperLo := (7280656881 / 5000000000)
    upperHi := (14561398713 / 10000000000)
    trialLo := (1627021917 / 2500000000)
    trialHi := (2912262753 / 2000000000)
  }
  pair23 := {
    gainLo := (22751789 / 20000000)
    gainHi := (113759147 / 100000000)
    shiftedGain := (1137591469 / 1000000000)
    lowerLo := (815228401 / 2500000000)
    lowerHi := (3260957023 / 10000000000)
    upperLo := (4439794787 / 5000000000)
    upperHi := (1109954529 / 1250000000)
    trialLo := (163047851 / 500000000)
    trialHi := (8879589577 / 10000000000)
  }
  aBox := ((645746989 / 1250000000), (5166032139 / 10000000000))
  bBox := ((10097635297 / 10000000000), (50488523 / 50000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (198669101 / 3276800000)
  costHi := (620870023 / 10240000000)
  pair12 := {
    gainLo := (134573087 / 100000000)
    gainHi := (13457327 / 10000000)
    shiftedGain := (1345732699 / 1000000000)
    lowerLo := (6507989559 / 10000000000)
    lowerHi := (1301607777 / 2000000000)
    upperLo := (582455893 / 400000000)
    upperHi := (7280740907 / 5000000000)
    trialLo := (3254019441 / 5000000000)
    trialHi := (910087333 / 625000000)
  }
  pair23 := {
    gainLo := (113758747 / 100000000)
    gainHi := (28439737 / 25000000)
    shiftedGain := (1137589479 / 1000000000)
    lowerLo := (3260871049 / 10000000000)
    lowerHi := (815228563 / 2500000000)
    upperLo := (554977221 / 625000000)
    upperHi := (4439840981 / 5000000000)
    trialLo := (3260914249 / 10000000000)
    trialHi := (8879635539 / 10000000000)
  }
  aBox := ((2582960427 / 5000000000), (5165976789 / 10000000000))
  bBox := ((63110647 / 62500000), (10097772463 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (620870023 / 10240000000)
  costHi := (4967192843 / 81920000000)
  pair12 := {
    gainLo := (67286453 / 50000000)
    gainHi := (13457309 / 10000000)
    shiftedGain := (1345730899 / 1000000000)
    lowerLo := (3253970387 / 5000000000)
    lowerHi := (650799037 / 1000000000)
    upperLo := (7280740213 / 5000000000)
    upperHi := (227524459 / 156250000)
    trialLo := (6507990367 / 10000000000)
    trialHi := (14561480429 / 10000000000)
  }
  pair23 := {
    gainLo := (28439637 / 25000000)
    gainHi := (91007 / 80000)
    shiftedGain := (1137587499 / 1000000000)
    lowerLo := (3260828279 / 10000000000)
    lowerHi := (3260871697 / 10000000000)
    upperLo := (8879681267 / 10000000000)
    upperHi := (8879727923 / 10000000000)
    trialLo := (1630435847 / 5000000000)
    trialHi := (887968127 / 1000000000)
  }
  aBox := ((2582932753 / 5000000000), (5165921731 / 10000000000))
  bBox := ((10097771383 / 10000000000), (10097840683 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (4967192843 / 81920000000)
  costHi := (2483712751 / 40960000000)
  pair12 := {
    gainLo := (5382909 / 4000000)
    gainHi := (134572909 / 100000000)
    shiftedGain := (1345729089 / 1000000000)
    lowerLo := (6507891991 / 10000000000)
    lowerHi := (3253970793 / 5000000000)
    upperLo := (3640390997 / 2500000000)
    upperHi := (14561648937 / 10000000000)
    trialLo := (6507941583 / 10000000000)
    trialHi := (14561563991 / 10000000000)
  }
  pair23 := {
    gainLo := (2275167 / 2000000)
    gainHi := (113758551 / 100000000)
    shiftedGain := (1137585509 / 1000000000)
    lowerLo := (815196431 / 2500000000)
    lowerHi := (3260828927 / 10000000000)
    upperLo := (8879727227 / 10000000000)
    upperHi := (8879773653 / 10000000000)
    trialLo := (815207231 / 2500000000)
    trialHi := (887972723 / 1000000000)
  }
  aBox := ((1033162061 / 2000000000), (5165866383 / 10000000000))
  bBox := ((10097839603 / 10000000000), (10097908723 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (2483712751 / 40960000000)
  costHi := (4967658161 / 81920000000)
  pair12 := {
    gainLo := (26914509 / 20000000)
    gainHi := (16821591 / 12500000)
    shiftedGain := (1345727279 / 1000000000)
    lowerLo := (3253921739 / 5000000000)
    lowerHi := (6507892803 / 10000000000)
    upperLo := (14561647549 / 10000000000)
    upperHi := (3640433009 / 2500000000)
    trialLo := (4067433 / 6250000)
    trialHi := (227525743 / 156250000)
  }
  pair23 := {
    gainLo := (113758151 / 100000000)
    gainHi := (113758353 / 100000000)
    shiftedGain := (1137583529 / 1000000000)
    lowerLo := (652148591 / 2000000000)
    lowerHi := (815196593 / 2500000000)
    upperLo := (8879772957 / 10000000000)
    upperHi := (2219954903 / 2500000000)
    trialLo := (3260786369 / 10000000000)
    trialHi := (55498581 / 62500000)
  }
  aBox := ((2582877553 / 5000000000), (2582905591 / 5000000000))
  bBox := ((5048953821 / 5000000000), (10097976761 / 10000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (4967658161 / 81920000000)
  costHi := (248394541 / 4096000000)
  pair12 := {
    gainLo := (33643091 / 25000000)
    gainHi := (33643137 / 25000000)
    shiftedGain := (1345725479 / 1000000000)
    lowerLo := (813474337 / 1250000000)
    lowerHi := (650784429 / 1000000000)
    upperLo := (1820216331 / 1250000000)
    upperHi := (3640453899 / 2500000000)
    trialLo := (6507844287 / 10000000000)
    trialHi := (14561730651 / 10000000000)
  }
  pair23 := {
    gainLo := (113757953 / 100000000)
    gainHi := (56879077 / 50000000)
    shiftedGain := (1137581539 / 1000000000)
    lowerLo := (3260700401 / 10000000000)
    lowerHi := (3260743603 / 10000000000)
    upperLo := (8879818917 / 10000000000)
    upperHi := (8879865341 / 10000000000)
    trialLo := (8151859 / 25000000)
    trialHi := (221995473 / 250000000)
  }
  aBox := ((5165699907 / 10000000000), (2582877991 / 5000000000))
  bBox := ((10097975681 / 10000000000), (5049022399 / 5000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (248394541 / 4096000000)
  costHi := (4968123479 / 81920000000)
  pair12 := {
    gainLo := (134572183 / 100000000)
    gainHi := (134572367 / 100000000)
    shiftedGain := (1345723669 / 1000000000)
    lowerLo := (1626936479 / 2500000000)
    lowerHi := (1626948877 / 2500000000)
    upperLo := (227528347 / 156250000)
    upperHi := (3640474789 / 2500000000)
    trialLo := (1301559101 / 2000000000)
    trialHi := (14561814211 / 10000000000)
  }
  pair23 := {
    gainLo := (56878877 / 50000000)
    gainHi := (28439489 / 25000000)
    shiftedGain := (1137579559 / 1000000000)
    lowerLo := (3260657633 / 10000000000)
    lowerHi := (3260701049 / 10000000000)
    upperLo := (1775972929 / 2000000000)
    upperHi := (8879911299 / 10000000000)
    trialLo := (1630350523 / 5000000000)
    trialHi := (1109983081 / 1250000000)
  }
  aBox := ((1033128913 / 2000000000), (322856299 / 625000000))
  bBox := ((5049021859 / 5000000000), (10098113013 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (4962539663 / 81920000000) (4968123479 / 81920000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells15
