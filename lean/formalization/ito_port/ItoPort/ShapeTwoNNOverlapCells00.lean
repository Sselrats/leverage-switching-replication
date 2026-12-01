import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells00
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (70841 / 5000000)
  costHi := (36503251 / 2560000000)
  pair12 := {
    gainLo := (2160119 / 1562500)
    gainHi := (138257481 / 100000000)
    shiftedGain := (1382574809 / 1000000000)
    lowerLo := (1937858611 / 2500000000)
    lowerHi := (1551177049 / 2000000000)
    upperLo := (12640142273 / 10000000000)
    upperHi := (12646310077 / 10000000000)
    trialLo := (3877942621 / 5000000000)
    trialHi := (3160035569 / 2500000000)
  }
  pair23 := {
    gainLo := (29458989 / 25000000)
    gainHi := (7365437 / 6250000)
    shiftedGain := (1178469919 / 1000000000)
    lowerLo := (172083767 / 400000000)
    lowerHi := (4305669587 / 10000000000)
    upperLo := (3877941701 / 5000000000)
    upperHi := (969962789 / 1250000000)
    trialLo := (269104349 / 625000000)
    trialHi := (1551176681 / 2000000000)
  }
  aBox := ((3609149627 / 5000000000), (7246999233 / 10000000000))
  bBox := ((1938969337 / 2500000000), (7785271389 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (36503251 / 2560000000)
  costHi := (3673591 / 256000000)
  pair12 := {
    gainLo := (5529511 / 4000000)
    gainHi := (138247619 / 100000000)
    shiftedGain := (1382476189 / 1000000000)
    lowerLo := (774700463 / 1000000000)
    lowerHi := (7751435799 / 10000000000)
    upperLo := (63231541 / 50000000)
    upperHi := (3163113287 / 2500000000)
    trialLo := (1937858949 / 2500000000)
    trialHi := (12646308203 / 10000000000)
  }
  pair23 := {
    gainLo := (29456237 / 25000000)
    gainHi := (117835959 / 100000000)
    shiftedGain := (1178359589 / 1000000000)
    lowerLo := (4298534911 / 10000000000)
    lowerHi := (4302095149 / 10000000000)
    upperLo := (969962659 / 1250000000)
    upperHi := (3881752161 / 5000000000)
    trialLo := (2151047573 / 5000000000)
    trialHi := (310388051 / 400000000)
  }
  aBox := ((1798092007 / 2500000000), (721830707 / 1000000000))
  bBox := ((3892631687 / 5000000000), (7811894991 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (3673591 / 256000000)
  costHi := (36968569 / 2560000000)
  pair12 := {
    gainLo := (138227957 / 100000000)
    gainHi := (69118889 / 50000000)
    shiftedGain := (1382377779 / 1000000000)
    lowerLo := (1935648803 / 2500000000)
    lowerHi := (3873502991 / 5000000000)
    upperLo := (6326225637 / 5000000000)
    upperHi := (12658572249 / 10000000000)
    trialLo := (7747005979 / 10000000000)
    trialHi := (12652451277 / 10000000000)
  }
  pair23 := {
    gainLo := (58906983 / 50000000)
    gainHi := (117824951 / 100000000)
    shiftedGain := (1178249509 / 1000000000)
    lowerLo := (4294991047 / 10000000000)
    lowerHi := (4298535883 / 10000000000)
    upperLo := (7763503283 / 10000000000)
    upperHi := (3883645111 / 5000000000)
    trialLo := (107463397 / 250000000)
    trialHi := (3881751643 / 5000000000)
  }
  aBox := ((448034237 / 625000000), (7192375173 / 10000000000))
  bBox := ((7811887647 / 10000000000), (3918203009 / 5000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (36968569 / 2560000000)
  costHi := (9300307 / 640000000)
  pair12 := {
    gainLo := (138218161 / 100000000)
    gainHi := (3455699 / 2500000)
    shiftedGain := (1382279599 / 1000000000)
    lowerLo := (7738205609 / 10000000000)
    lowerHi := (7742596561 / 10000000000)
    upperLo := (12658570377 / 10000000000)
    upperHi := (12664668131 / 10000000000)
    trialLo := (3871298279 / 5000000000)
    trialHi := (632928519 / 500000000)
  }
  pair23 := {
    gainLo := (460168 / 390625)
    gainHi := (117813969 / 100000000)
    shiftedGain := (1178139689 / 1000000000)
    lowerLo := (858292369 / 2000000000)
    lowerHi := (4294992017 / 10000000000)
    upperLo := (3883644593 / 5000000000)
    upperHi := (1942765199 / 2500000000)
    trialLo := (2147496007 / 5000000000)
    trialHi := (7767289189 / 10000000000)
  }
  aBox := ((1429281133 / 2000000000), (1433710883 / 2000000000))
  bBox := ((1959099799 / 2500000000), (157184749 / 200000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (9300307 / 640000000)
  costHi := (37433887 / 2560000000)
  pair12 := {
    gainLo := (138208387 / 100000000)
    gainHi := (34554541 / 25000000)
    shiftedGain := (1382181639 / 1000000000)
    lowerLo := (1933458923 / 2500000000)
    lowerHi := (1547641391 / 2000000000)
    upperLo := (12664666263 / 10000000000)
    upperHi := (6335370461 / 5000000000)
    trialLo := (967275869 / 1250000000)
    trialHi := (6332333133 / 5000000000)
  }
  pair23 := {
    gainLo := (4711683 / 4000000)
    gainHi := (117803011 / 100000000)
    shiftedGain := (1178030109 / 1000000000)
    lowerLo := (267996721 / 625000000)
    lowerHi := (4291462813 / 10000000000)
    upperLo := (3885529881 / 5000000000)
    upperHi := (7774815791 / 10000000000)
    trialLo := (429146281 / 1000000000)
    trialHi := (1554211953 / 2000000000)
  }
  aBox := ((3562821263 / 5000000000), (893301483 / 1250000000))
  bBox := ((7859231051 / 10000000000), (3940344187 / 5000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (37433887 / 2560000000)
  costHi := (18833273 / 1280000000)
  pair12 := {
    gainLo := (138198633 / 100000000)
    gainHi := (13820839 / 10000000)
    shiftedGain := (1382083899 / 1000000000)
    lowerLo := (3864742221 / 5000000000)
    lowerHi := (1546767407 / 2000000000)
    upperLo := (791921191 / 625000000)
    upperHi := (6338395993 / 5000000000)
    trialLo := (966729629 / 1250000000)
    trialHi := (12670739059 / 10000000000)
  }
  pair23 := {
    gainLo := (117781167 / 100000000)
    gainHi := (58896039 / 50000000)
    shiftedGain := (1177920779 / 1000000000)
    lowerLo := (4284448031 / 10000000000)
    lowerHi := (4287948503 / 10000000000)
    upperLo := (7774814759 / 10000000000)
    upperHi := (3889277649 / 5000000000)
    trialLo := (8575897 / 20000000)
    trialHi := (3887407381 / 5000000000)
  }
  aBox := ((7106036681 / 10000000000), (57005187 / 80000000))
  bBox := ((3940341163 / 5000000000), (7900980551 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (18833273 / 1280000000)
  costHi := (7579841 / 512000000)
  pair12 := {
    gainLo := (69094451 / 50000000)
    gainHi := (34549659 / 25000000)
    shiftedGain := (1381986359 / 1000000000)
    lowerLo := (482822067 / 625000000)
    lowerHi := (3864742891 / 5000000000)
    upperLo := (12676790123 / 10000000000)
    upperHi := (12385566 / 9765625)
    trialLo := (7729485779 / 10000000000)
    trialHi := (6338395063 / 5000000000)
  }
  pair23 := {
    gainLo := (58885141 / 50000000)
    gainHi := (11778117 / 10000000)
    shiftedGain := (1177811699 / 1000000000)
    lowerLo := (21404813 / 50000000)
    lowerHi := (1071112249 / 2500000000)
    upperLo := (1944638567 / 2500000000)
    upperHi := (7782280091 / 10000000000)
    trialLo := (4284448993 / 10000000000)
    trialHi := (7778554271 / 10000000000)
  }
  aBox := ((3543711287 / 5000000000), (7106042233 / 10000000000))
  bBox := ((19752437 / 25000000), (7920279503 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (7579841 / 512000000)
  costHi := (4766483 / 320000000)
  pair12 := {
    gainLo := (138179191 / 100000000)
    gainHi := (27637781 / 20000000)
    shiftedGain := (1381889049 / 1000000000)
    lowerLo := (61766721 / 80000000)
    lowerHi := (7725154409 / 10000000000)
    upperLo := (3170704431 / 2500000000)
    upperHi := (2537765139 / 2000000000)
    trialLo := (3862577203 / 5000000000)
    trialHi := (12682817727 / 10000000000)
  }
  pair23 := {
    gainLo := (58879711 / 50000000)
    gainHi := (23554057 / 20000000)
    shiftedGain := (1177702849 / 1000000000)
    lowerLo := (4277491797 / 10000000000)
    lowerHi := (4280963563 / 10000000000)
    upperLo := (7782279063 / 10000000000)
    upperHi := (7785989573 / 10000000000)
    trialLo := (107024089 / 250000000)
    trialHi := (3891139533 / 5000000000)
  }
  aBox := ((1413933893 / 2000000000), (7087427869 / 10000000000))
  bBox := ((990034251 / 1250000000), (3969358001 / 5000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (4766483 / 320000000)
  costHi := (38364523 / 2560000000)
  pair12 := {
    gainLo := (138169501 / 100000000)
    gainHi := (69089597 / 50000000)
    shiftedGain := (1381791939 / 1000000000)
    lowerLo := (3858272963 / 5000000000)
    lowerHi := (7720841459 / 10000000000)
    upperLo := (6344411919 / 5000000000)
    upperHi := (1586851227 / 1250000000)
    trialLo := (482552591 / 625000000)
    trialHi := (12688823841 / 10000000000)
  }
  pair23 := {
    gainLo := (23549717 / 20000000)
    gainHi := (4710377 / 4000000)
    shiftedGain := (1177594249 / 1000000000)
    lowerLo := (4274034899 / 10000000000)
    lowerHi := (2138746379 / 5000000000)
    upperLo := (3892994273 / 5000000000)
    upperHi := (7789684511 / 10000000000)
    trialLo := (855498551 / 2000000000)
    trialHi := (7785988549 / 10000000000)
  }
  aBox := ((7052673027 / 10000000000), (7069674537 / 10000000000))
  bBox := ((7938710731 / 10000000000), (7956394409 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (38364523 / 2560000000)
  costHi := (19298591 / 1280000000)
  pair12 := {
    gainLo := (17269979 / 12500000)
    gainHi := (4317797 / 3125000)
    shiftedGain := (1381695039 / 1000000000)
    lowerLo := (7712270357 / 10000000000)
    lowerHi := (7716547257 / 10000000000)
    upperLo := (6347403981 / 5000000000)
    upperHi := (396899127 / 312500000)
    trialLo := (3858273627 / 5000000000)
    trialHi := (2538961593 / 2000000000)
  }
  pair23 := {
    gainLo := (29434443 / 25000000)
    gainHi := (29437147 / 25000000)
    shiftedGain := (1177485879 / 1000000000)
    lowerLo := (213529607 / 500000000)
    lowerHi := (2137017929 / 5000000000)
    upperLo := (3894841743 / 5000000000)
    upperHi := (155867293 / 200000000)
    trialLo := (854807171 / 2000000000)
    trialHi := (7789683489 / 10000000000)
  }
  aBox := ((7036349973 / 10000000000), (7052677901 / 10000000000))
  bBox := ((994548667 / 1250000000), (3986698989 / 5000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (19298591 / 1280000000)
  costHi := (38829841 / 2560000000)
  pair12 := {
    gainLo := (138150183 / 100000000)
    gainHi := (27631967 / 20000000)
    shiftedGain := (1381598349 / 1000000000)
    lowerLo := (7708012859 / 10000000000)
    lowerHi := (1542454337 / 2000000000)
    upperLo := (3175192553 / 2500000000)
    upperHi := (794169573 / 625000000)
    trialLo := (3856135841 / 5000000000)
    trialHi := (2540154043 / 2000000000)
  }
  pair23 := {
    gainLo := (58863491 / 50000000)
    gainHi := (4709511 / 4000000)
    shiftedGain := (1177377749 / 1000000000)
    lowerLo := (53339539 / 125000000)
    lowerHi := (4270593097 / 10000000000)
    upperLo := (7793363627 / 10000000000)
    upperHi := (7797030413 / 10000000000)
    trialLo := (2135296547 / 5000000000)
    trialHi := (779336363 / 1000000000)
  }
  aBox := ((351031463 / 500000000), (7036354671 / 10000000000))
  bBox := ((7973393081 / 10000000000), (7989797817 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (38829841 / 2560000000)
  costHi := (125 / 8192)
  pair12 := {
    gainLo := (34535139 / 25000000)
    gainHi := (69075093 / 50000000)
    shiftedGain := (1381501859 / 1000000000)
    lowerLo := (7703774199 / 10000000000)
    lowerHi := (963501773 / 1250000000)
    upperLo := (12706711319 / 10000000000)
    upperHi := (12712632009 / 10000000000)
    trialLo := (7708014181 / 10000000000)
    trialHi := (6353355661 / 5000000000)
  }
  pair23 := {
    gainLo := (14714527 / 12500000)
    gainHi := (23545397 / 20000000)
    shiftedGain := (1177269849 / 1000000000)
    lowerLo := (1065937019 / 2500000000)
    lowerHi := (1066791019 / 2500000000)
    upperLo := (487314337 / 625000000)
    upperHi := (3900340771 / 5000000000)
    trialLo := (4267164073 / 10000000000)
    trialHi := (1559405879 / 2000000000)
  }
  aBox := ((7005455001 / 10000000000), (35103169 / 50000000))
  bBox := ((3994896539 / 5000000000), (4002824857 / 5000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (125 / 8192)
  costHi := (39295159 / 2560000000)
  pair12 := {
    gainLo := (34532737 / 25000000)
    gainHi := (138140559 / 100000000)
    shiftedGain := (1381405589 / 1000000000)
    lowerLo := (481222059 / 625000000)
    lowerHi := (3851887761 / 5000000000)
    upperLo := (12712630163 / 10000000000)
    upperHi := (794908159 / 625000000)
    trialLo := (7703775519 / 10000000000)
    trialHi := (6356315083 / 5000000000)
  }
  pair23 := {
    gainLo := (459787 / 390625)
    gainHi := (117716219 / 100000000)
    shiftedGain := (1177162189 / 1000000000)
    lowerLo := (2130173147 / 5000000000)
    lowerHi := (426374903 / 1000000000)
    upperLo := (3900340261 / 5000000000)
    upperHi := (3902159397 / 5000000000)
    trialLo := (4263749027 / 10000000000)
    trialHi := (312027221 / 400000000)
  }
  aBox := ((6990774219 / 10000000000), (3502729699 / 5000000000))
  bBox := ((8005645117 / 10000000000), (2005251703 / 2500000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (39295159 / 2560000000)
  costHi := (19763909 / 1280000000)
  pair12 := {
    gainLo := (1726517 / 1250000)
    gainHi := (138130951 / 100000000)
    shiftedGain := (1381309509 / 1000000000)
    lowerLo := (480959339 / 625000000)
    lowerHi := (962444283 / 1250000000)
    upperLo := (127185287 / 100000000)
    upperHi := (1590551033 / 1250000000)
    trialLo := (7699554261 / 10000000000)
    trialHi := (12718528703 / 10000000000)
  }
  pair23 := {
    gainLo := (3677961 / 3125000)
    gainHi := (4708219 / 4000000)
    shiftedGain := (1177054749 / 1000000000)
    lowerLo := (532119791 / 1250000000)
    lowerHi := (2130173623 / 5000000000)
    upperLo := (7804317777 / 10000000000)
    upperHi := (7807941573 / 10000000000)
    trialLo := (4260347243 / 10000000000)
    trialHi := (390215889 / 500000000)
  }
  aBox := ((1395309393 / 2000000000), (3495389243 / 5000000000))
  bBox := ((1604200469 / 2000000000), (4017954479 / 5000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (19763909 / 1280000000)
  costHi := (39760477 / 2560000000)
  pair12 := {
    gainLo := (138111793 / 100000000)
    gainHi := (138121363 / 100000000)
    shiftedGain := (1381213629 / 1000000000)
    lowerLo := (120174437 / 156250000)
    lowerHi := (7695350741 / 10000000000)
    upperLo := (12724406423 / 10000000000)
    upperHi := (1591283083 / 1250000000)
    trialLo := (3847675369 / 5000000000)
    trialHi := (6362203213 / 5000000000)
  }
  pair23 := {
    gainLo := (58842027 / 50000000)
    gainHi := (23538951 / 20000000)
    shiftedGain := (1176947549 / 1000000000)
    lowerLo := (425358347 / 1000000000)
    lowerHi := (4256959279 / 10000000000)
    upperLo := (7807940557 / 10000000000)
    upperHi := (976443829 / 1250000000)
    trialLo := (1064239819 / 2500000000)
    trialHi := (97599257 / 125000000)
  }
  aBox := ((1740684021 / 2500000000), (6976551113 / 10000000000))
  bBox := ((8035904611 / 10000000000), (4025196671 / 5000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (39760477 / 2560000000)
  costHi := (2499571 / 160000000)
  pair12 := {
    gainLo := (27620449 / 20000000)
    gainHi := (34527949 / 25000000)
    shiftedGain := (1381117959 / 1000000000)
    lowerLo := (7686995593 / 10000000000)
    lowerHi := (3845582641 / 5000000000)
    upperLo := (6365131413 / 5000000000)
    upperHi := (12736101073 / 10000000000)
    trialLo := (7691165279 / 10000000000)
    trialHi := (12730262829 / 10000000000)
  }
  pair23 := {
    gainLo := (117673379 / 100000000)
    gainHi := (117684057 / 100000000)
    shiftedGain := (1176840569 / 1000000000)
    lowerLo := (4250221959 / 10000000000)
    lowerHi := (4253584419 / 10000000000)
    upperLo := (3905774809 / 5000000000)
    upperHi := (781514571 / 1000000000)
    trialLo := (132924513 / 312500000)
    trialHi := (7811549621 / 10000000000)
  }
  aBox := ((6949309189 / 10000000000), (3481370061 / 5000000000))
  bBox := ((1610077821 / 2000000000), (252015387 / 312500000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (2499571 / 160000000)
  costHi := (20229227 / 1280000000)
  pair12 := {
    gainLo := (17260401 / 12500000)
    gainHi := (17262781 / 12500000)
    shiftedGain := (1381022479 / 1000000000)
    lowerLo := (7678710541 / 10000000000)
    lowerHi := (960874613 / 1250000000)
    upperLo := (6368049619 / 5000000000)
    upperHi := (12747713107 / 10000000000)
    trialLo := (7686996901 / 10000000000)
    trialHi := (12736099241 / 10000000000)
  }
  pair23 := {
    gainLo := (23530419 / 20000000)
    gainHi := (58836691 / 50000000)
    shiftedGain := (1176733819 / 1000000000)
    lowerLo := (848707547 / 2000000000)
    lowerHi := (2125111453 / 5000000000)
    upperLo := (3907572349 / 5000000000)
    upperHi := (3911147617 / 5000000000)
    trialLo := (4250222903 / 10000000000)
    trialHi := (7815144701 / 10000000000)
  }
  aBox := ((6923498759 / 10000000000), (11118901 / 16000000))
  bBox := ((1008061031 / 1250000000), (8091643069 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (20229227 / 1280000000)
  costHi := (10230943 / 640000000)
  pair12 := {
    gainLo := (138064249 / 100000000)
    gainHi := (138083211 / 100000000)
    shiftedGain := (1380832109 / 1000000000)
    lowerLo := (1917623361 / 2500000000)
    lowerHi := (7678711847 / 10000000000)
    upperLo := (3186927819 / 2500000000)
    upperHi := (1275924517 / 1000000000)
    trialLo := (1919677961 / 2500000000)
    trialHi := (12747711279 / 10000000000)
  }
  pair23 := {
    gainLo := (1176309 / 1000000)
    gainHi := (58826049 / 50000000)
    shiftedGain := (1176520979 / 1000000000)
    lowerLo := (4236905073 / 10000000000)
    lowerHi := (4243538679 / 10000000000)
    upperLo := (312891769 / 400000000)
    upperHi := (1565878147 / 2000000000)
    trialLo := (1060884669 / 2500000000)
    trialHi := (1955573557 / 2500000000)
  }
  aBox := ((68989293 / 100000000), (3461751257 / 5000000000))
  bBox := ((1618327823 / 2000000000), (2029386847 / 2500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (10230943 / 640000000)
  costHi := (4138909 / 256000000)
  pair12 := {
    gainLo := (138045367 / 100000000)
    gainHi := (34516063 / 25000000)
    shiftedGain := (1380642519 / 1000000000)
    lowerLo := (1532468613 / 2000000000)
    lowerHi := (1534098949 / 2000000000)
    upperLo := (2551848669 / 2000000000)
    upperHi := (12770698657 / 10000000000)
    trialLo := (3835247371 / 5000000000)
    trialHi := (3189810837 / 2500000000)
  }
  pair23 := {
    gainLo := (117609791 / 100000000)
    gainHi := (117630903 / 100000000)
    shiftedGain := (1176309029 / 1000000000)
    lowerLo := (4230322467 / 10000000000)
    lowerHi := (4236906013 / 10000000000)
    upperLo := (7829389729 / 10000000000)
    upperHi := (7836433787 / 10000000000)
    trialLo := (423690601 / 1000000000)
    trialHi := (1957347433 / 2500000000)
  }
  aBox := ((3437724971 / 5000000000), (215591653 / 312500000))
  bBox := ((1014692949 / 1250000000), (407117817 / 500000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (4138909 / 256000000)
  costHi := (5231801 / 320000000)
  pair12 := {
    gainLo := (138026559 / 100000000)
    gainHi := (13804537 / 10000000)
    shiftedGain := (1380453699 / 1000000000)
    lowerLo := (956782167 / 1250000000)
    lowerHi := (7662344361 / 10000000000)
    upperLo := (3192674209 / 2500000000)
    upperHi := (12782076143 / 10000000000)
    trialLo := (3831172179 / 5000000000)
    trialHi := (12770696839 / 10000000000)
  }
  pair23 := {
    gainLo := (3674649 / 3125000)
    gainHi := (58804897 / 50000000)
    shiftedGain := (1176097939 / 1000000000)
    lowerLo := (422378937 / 1000000000)
    lowerHi := (1057580851 / 2500000000)
    upperLo := (1567286557 / 2000000000)
    upperHi := (490214059 / 625000000)
    trialLo := (4230323401 / 10000000000)
    trialHi := (1959108197 / 2500000000)
  }
  aBox := ((21415433 / 31250000), (6875453399 / 10000000000))
  bBox := ((8142352683 / 10000000000), (2041548037 / 2500000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (5231801 / 320000000)
  costHi := (21159863 / 1280000000)
  pair12 := {
    gainLo := (69003913 / 50000000)
    gainHi := (69013281 / 50000000)
    shiftedGain := (1380265619 / 1000000000)
    lowerLo := (3823117967 / 5000000000)
    lowerHi := (3827129313 / 5000000000)
    upperLo := (1597759291 / 1250000000)
    upperHi := (12793377759 / 10000000000)
    trialLo := (7654258623 / 10000000000)
    trialHi := (12782074331 / 10000000000)
  }
  pair23 := {
    gainLo := (117567829 / 100000000)
    gainHi := (117588771 / 100000000)
    shiftedGain := (1175887709 / 1000000000)
    lowerLo := (2108652313 / 5000000000)
    lowerHi := (4223790303 / 10000000000)
    upperLo := (1568684789 / 2000000000)
    upperHi := (7850365409 / 10000000000)
    trialLo := (42237903 / 100000000)
    trialHi := (1960855987 / 2500000000)
  }
  aBox := ((6831295313 / 10000000000), (6852941893 / 10000000000))
  bBox := ((1633237723 / 2000000000), (2047288671 / 2500000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (21159863 / 1280000000)
  costHi := (10696261 / 640000000)
  pair12 := {
    gainLo := (68994583 / 50000000)
    gainHi := (138007829 / 100000000)
    shiftedGain := (1380078289 / 1000000000)
    lowerLo := (763827727 / 1000000000)
    lowerHi := (7646237219 / 10000000000)
    upperLo := (3198343987 / 2500000000)
    upperHi := (512184217 / 400000000)
    trialLo := (238944913 / 312500000)
    trialHi := (12793375951 / 10000000000)
  }
  pair23 := {
    gainLo := (58773487 / 50000000)
    gainHi := (14695979 / 12500000)
    shiftedGain := (1175678319 / 1000000000)
    lowerLo := (4210867719 / 10000000000)
    lowerHi := (4217305557 / 10000000000)
    upperLo := (3925182207 / 5000000000)
    upperHi := (982156963 / 1250000000)
    trialLo := (2108652777 / 5000000000)
    trialHi := (7850364417 / 10000000000)
  }
  aBox := ((6810436067 / 10000000000), (1366259707 / 2000000000))
  bBox := ((8189151263 / 10000000000), (8211328149 / 10000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (10696261 / 640000000)
  costHi := (21625181 / 1280000000)
  pair12 := {
    gainLo := (137970577 / 100000000)
    gainHi := (137989169 / 100000000)
    shiftedGain := (1379891689 / 1000000000)
    lowerLo := (1526075957 / 2000000000)
    lowerHi := (152765571 / 200000000)
    upperLo := (12804603619 / 10000000000)
    upperHi := (3203940259 / 2500000000)
    trialLo := (7638278547 / 10000000000)
    trialHi := (6402301811 / 5000000000)
  }
  pair23 := {
    gainLo := (587631 / 500000)
    gainHi := (117546977 / 100000000)
    shiftedGain := (1175469769 / 1000000000)
    lowerLo := (2102238611 / 5000000000)
    lowerHi := (4210868647 / 10000000000)
    upperLo := (982156839 / 1250000000)
    upperHi := (7864097327 / 10000000000)
    trialLo := (1052717161 / 2500000000)
    trialHi := (1571450943 / 2000000000)
  }
  aBox := ((3395143991 / 5000000000), (1702609797 / 2500000000))
  bBox := ((8211324829 / 10000000000), (1029098193 / 1250000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (21625181 / 1280000000)
  costHi := (273223 / 16000000)
  pair12 := {
    gainLo := (6897603 / 5000000)
    gainHi := (6898529 / 5000000)
    shiftedGain := (1379705799 / 1000000000)
    lowerLo := (1524508643 / 2000000000)
    lowerHi := (381519053 / 500000000)
    upperLo := (2563151847 / 2000000000)
    upperHi := (12826844663 / 10000000000)
    trialLo := (7630381057 / 10000000000)
    trialHi := (6407879619 / 5000000000)
  }
  pair23 := {
    gainLo := (117505507 / 100000000)
    gainHi := (117526203 / 100000000)
    shiftedGain := (1175262029 / 1000000000)
    lowerLo := (4198132647 / 10000000000)
    lowerHi := (2102239073 / 5000000000)
    upperLo := (7864096337 / 10000000000)
    upperHi := (7870890767 / 10000000000)
    trialLo := (4204478143 / 10000000000)
    trialHi := (393204817 / 500000000)
  }
  aBox := ((6770791551 / 10000000000), (6790291011 / 10000000000))
  bBox := ((2058195579 / 2500000000), (1031698293 / 1250000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (70841 / 5000000) (273223 / 16000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells00
