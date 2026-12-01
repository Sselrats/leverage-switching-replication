import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells06
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (63038483 / 1280000000)
  costHi := (31635571 / 640000000)
  pair12 := {
    gainLo := (1691421 / 1250000)
    gainHi := (33831551 / 25000000)
    shiftedGain := (1353262039 / 1000000000)
    lowerLo := (335734913 / 500000000)
    lowerHi := (6718324877 / 10000000000)
    upperLo := (11099969 / 7812500)
    upperHi := (14213943557 / 10000000000)
    trialLo := (3359162437 / 5000000000)
    trialHi := (14207960323 / 10000000000)
  }
  pair23 := {
    gainLo := (114574177 / 100000000)
    gainHi := (57293999 / 50000000)
    shiftedGain := (1145879979 / 1000000000)
    lowerLo := (172022237 / 500000000)
    lowerHi := (860892341 / 2500000000)
    upperLo := (2170762657 / 2500000000)
    upperHi := (4343208757 / 5000000000)
    trialLo := (3443569361 / 10000000000)
    trialHi := (8683050631 / 10000000000)
  }
  aBox := ((540506071 / 1000000000), (2704675779 / 5000000000))
  bBox := ((392033323 / 400000000), (306437913 / 312500000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (31635571 / 640000000)
  costHi := (63503801 / 1280000000)
  pair12 := {
    gainLo := (135301177 / 100000000)
    gainHi := (135313683 / 100000000)
    shiftedGain := (1353136829 / 1000000000)
    lowerLo := (419442649 / 625000000)
    lowerHi := (6714699131 / 10000000000)
    upperLo := (14213942121 / 10000000000)
    upperHi := (3554978229 / 2500000000)
    trialLo := (839337391 / 1250000000)
    trialHi := (3553485531 / 2500000000)
  }
  pair23 := {
    gainLo := (5728019 / 5000000)
    gainHi := (5728709 / 5000000)
    shiftedGain := (1145741799 / 1000000000)
    lowerLo := (214833029 / 625000000)
    lowerHi := (3440445421 / 10000000000)
    upperLo := (8686416781 / 10000000000)
    upperHi := (4344887653 / 5000000000)
    trialLo := (1720222709 / 5000000000)
    trialHi := (542901049 / 625000000)
  }
  aBox := ((5400786217 / 10000000000), (5405061689 / 10000000000))
  bBox := ((4903006017 / 5000000000), (4905587769 / 5000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (63503801 / 1280000000)
  costHi := (3186823 / 64000000)
  pair12 := {
    gainLo := (135288691 / 100000000)
    gainHi := (6765059 / 5000000)
    shiftedGain := (1353011799 / 1000000000)
    lowerLo := (1676869013 / 2500000000)
    lowerHi := (3355541627 / 5000000000)
    upperLo := (14219911481 / 10000000000)
    upperHi := (7112935173 / 5000000000)
    trialLo := (6711083251 / 10000000000)
    trialHi := (3554977871 / 2500000000)
  }
  pair23 := {
    gainLo := (57273301 / 50000000)
    gainHi := (114560383 / 100000000)
    shiftedGain := (1145603829 / 1000000000)
    lowerLo := (3434219377 / 10000000000)
    lowerHi := (687465829 / 2000000000)
    upperLo := (8689774573 / 10000000000)
    upperHi := (67915041 / 78125000)
    trialLo := (1718664571 / 5000000000)
    trialHi := (543110911 / 625000000)
  }
  aBox := ((337282907 / 625000000), (2700393597 / 5000000000))
  bBox := ((4905587179 / 5000000000), (981632191 / 1000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (3186823 / 64000000)
  costHi := (63969119 / 1280000000)
  pair12 := {
    gainLo := (135276223 / 100000000)
    gainHi := (67644347 / 50000000)
    shiftedGain := (1352886939 / 1000000000)
    lowerLo := (3351939757 / 5000000000)
    lowerHi := (6707476921 / 10000000000)
    upperLo := (889116807 / 625000000)
    upperHi := (14231815403 / 10000000000)
    trialLo := (3353738459 / 5000000000)
    trialHi := (2845173783 / 2000000000)
  }
  pair23 := {
    gainLo := (22906569 / 20000000)
    gainHi := (22909321 / 20000000)
    shiftedGain := (1145466049 / 1000000000)
    lowerLo := (1715558953 / 5000000000)
    lowerHi := (3434220057 / 10000000000)
    upperLo := (2173281129 / 2500000000)
    upperHi := (4348233441 / 5000000000)
    trialLo := (1717110027 / 5000000000)
    trialHi := (8693124519 / 10000000000)
  }
  aBox := ((1348070497 / 2500000000), (5396527487 / 10000000000))
  bBox := ((2454080183 / 2500000000), (30692037 / 31250000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (63969119 / 1280000000)
  costHi := (32100889 / 640000000)
  pair12 := {
    gainLo := (33815943 / 25000000)
    gainHi := (67638113 / 50000000)
    shiftedGain := (1352762259 / 1000000000)
    lowerLo := (209384139 / 312500000)
    lowerHi := (3351940191 / 5000000000)
    upperLo := (1423181397 / 1000000000)
    upperHi := (7118874299 / 5000000000)
    trialLo := (6703880379 / 10000000000)
    trialHi := (14231813973 / 10000000000)
  }
  pair23 := {
    gainLo := (28629777 / 25000000)
    gainHi := (7158303 / 6250000)
    shiftedGain := (1145328479 / 1000000000)
    lowerLo := (17140119 / 50000000)
    lowerHi := (686223717 / 2000000000)
    upperLo := (173929323 / 200000000)
    upperHi := (347992019 / 400000000)
    trialLo := (1715559291 / 5000000000)
    trialHi := (8696466153 / 10000000000)
  }
  aBox := ((215522089 / 400000000), (5392282961 / 10000000000))
  bBox := ((1227681333 / 1250000000), (9826565813 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (32100889 / 640000000)
  costHi := (64434437 / 1280000000)
  pair12 := {
    gainLo := (67625669 / 50000000)
    gainHi := (5410551 / 4000000)
    shiftedGain := (1352637749 / 1000000000)
    lowerLo := (104636169 / 156250000)
    lowerHi := (1340058663 / 2000000000)
    upperLo := (7118873583 / 5000000000)
    upperHi := (14243669963 / 10000000000)
    trialLo := (104692083 / 156250000)
    trialHi := (14237747169 / 10000000000)
  }
  pair23 := {
    gainLo := (114505391 / 100000000)
    gainHi := (114519111 / 100000000)
    shiftedGain := (1145191109 / 1000000000)
    lowerLo := (1712468517 / 5000000000)
    lowerHi := (1714012239 / 5000000000)
    upperLo := (1739959949 / 2000000000)
    upperHi := (1740625211 / 2000000000)
    trialLo := (137120979 / 400000000)
    trialHi := (2174949937 / 2500000000)
  }
  aBox := ((538383713 / 1000000000), (1347013299 / 2500000000))
  bBox := ((9826564639 / 10000000000), (4915831961 / 5000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (64434437 / 1280000000)
  costHi := (8083387 / 160000000)
  pair12 := {
    gainLo := (135238921 / 100000000)
    gainHi := (135251341 / 100000000)
    shiftedGain := (1352513409 / 1000000000)
    lowerLo := (836643323 / 1250000000)
    lowerHi := (3348357841 / 5000000000)
    upperLo := (14243668531 / 10000000000)
    upperHi := (1424957953 / 1000000000)
    trialLo := (6696715679 / 10000000000)
    trialHi := (7121834267 / 5000000000)
  }
  pair23 := {
    gainLo := (57245847 / 50000000)
    gainHi := (57252697 / 50000000)
    shiftedGain := (1145053939 / 1000000000)
    lowerLo := (3421857583 / 10000000000)
    lowerHi := (3424937711 / 10000000000)
    upperLo := (348125013 / 400000000)
    upperHi := (1741288729 / 2000000000)
    trialLo := (856234427 / 2500000000)
    trialHi := (543945333 / 625000000)
  }
  aBox := ((5379636613 / 10000000000), (53838381 / 100000000))
  bBox := ((39326651 / 40000000), (4918373129 / 5000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (8083387 / 160000000)
  costHi := (12979951 / 256000000)
  pair12 := {
    gainLo := (67613261 / 50000000)
    gainHi := (33809731 / 25000000)
    shiftedGain := (1352389239 / 1000000000)
    lowerLo := (1672397001 / 2500000000)
    lowerHi := (6693147449 / 10000000000)
    upperLo := (142495781 / 100000000)
    upperHi := (14255476857 / 10000000000)
    trialLo := (3346573723 / 5000000000)
    trialHi := (14249578103 / 10000000000)
  }
  pair23 := {
    gainLo := (114478017 / 100000000)
    gainHi := (114491697 / 100000000)
    shiftedGain := (1144916969 / 1000000000)
    lowerLo := (213674089 / 625000000)
    lowerHi := (171092913 / 500000000)
    upperLo := (1741288583 / 2000000000)
    upperHi := (870975327 / 1000000000)
    trialLo := (3421858257 / 10000000000)
    trialHi := (4353221459 / 5000000000)
  }
  aBox := ((5375450743 / 10000000000), (268981879 / 500000000))
  bBox := ((76849571 / 78125000), (9841812717 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (12979951 / 256000000)
  costHi := (32566207 / 640000000)
  pair12 := {
    gainLo := (135214139 / 100000000)
    gainHi := (5409061 / 4000000)
    shiftedGain := (1352265249 / 1000000000)
    lowerLo := (6686038467 / 10000000000)
    lowerHi := (1672397217 / 2500000000)
    upperLo := (14255475427 / 10000000000)
    upperHi := (7130681463 / 5000000000)
    trialLo := (1337917773 / 2000000000)
    trialHi := (1425547543 / 1000000000)
  }
  pair23 := {
    gainLo := (114464359 / 100000000)
    gainHi := (5723901 / 5000000)
    shiftedGain := (1144780199 / 1000000000)
    lowerLo := (853930077 / 2500000000)
    lowerHi := (34187861 / 100000000)
    upperLo := (4354876271 / 5000000000)
    upperHi := (8713055199 / 10000000000)
    trialLo := (3418786097 / 10000000000)
    trialHi := (1741950509 / 2000000000)
  }
  aBox := ((1342819737 / 2500000000), (1343862927 / 2500000000))
  bBox := ((9841811549 / 10000000000), (2461715993 / 2500000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (32566207 / 640000000)
  costHi := (65365073 / 1280000000)
  pair12 := {
    gainLo := (67600887 / 50000000)
    gainHi := (67607071 / 50000000)
    shiftedGain := (1352141419 / 1000000000)
    lowerLo := (6682498511 / 10000000000)
    lowerHi := (6686039329 / 10000000000)
    upperLo := (7130680749 / 5000000000)
    upperHi := (713361841 / 500000000)
    trialLo := (3343019663 / 5000000000)
    trialHi := (14261361501 / 10000000000)
  }
  pair23 := {
    gainLo := (114450721 / 100000000)
    gainHi := (57232181 / 50000000)
    shiftedGain := (1144643619 / 1000000000)
    lowerLo := (682532487 / 2000000000)
    lowerHi := (426965123 / 1250000000)
    upperLo := (8713054471 / 10000000000)
    upperHi := (2179087303 / 2500000000)
    trialLo := (3415720981 / 10000000000)
    trialHi := (4356527237 / 5000000000)
  }
  aBox := ((2683560811 / 5000000000), (5371279911 / 10000000000))
  bBox := ((4923431403 / 5000000000), (9851899527 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (65365073 / 1280000000)
  costHi := (16399433 / 320000000)
  pair12 := {
    gainLo := (5407577 / 4000000)
    gainHi := (135201777 / 100000000)
    shiftedGain := (1352017769 / 1000000000)
    lowerLo := (6678967531 / 10000000000)
    lowerHi := (6682499373 / 10000000000)
    upperLo := (222925553 / 156250000)
    upperHi := (7136549759 / 5000000000)
    trialLo := (668249937 / 1000000000)
    trialHi := (2853447079 / 2000000000)
  }
  pair23 := {
    gainLo := (114437103 / 100000000)
    gainHi := (28612681 / 25000000)
    shiftedGain := (1144507239 / 1000000000)
    lowerLo := (3409611783 / 10000000000)
    lowerHi := (3412663111 / 10000000000)
    upperLo := (1743269697 / 2000000000)
    upperHi := (1743927067 / 2000000000)
    trialLo := (853165777 / 2500000000)
    trialHi := (1089543561 / 1250000000)
  }
  aBox := ((2681489179 / 5000000000), (670890323 / 1250000000))
  bBox := ((9851898363 / 10000000000), (4928459929 / 5000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (16399433 / 320000000)
  costHi := (65830391 / 1280000000)
  pair12 := {
    gainLo := (135177093 / 100000000)
    gainHi := (33797357 / 25000000)
    shiftedGain := (1351894279 / 1000000000)
    lowerLo := (6675445777 / 10000000000)
    lowerHi := (6678968391 / 10000000000)
    upperLo := (14273098091 / 10000000000)
    upperHi := (7139475289 / 5000000000)
    trialLo := (1669742097 / 2500000000)
    trialHi := (7136549047 / 5000000000)
  }
  pair23 := {
    gainLo := (7151469 / 6250000)
    gainHi := (57218553 / 50000000)
    shiftedGain := (1144371059 / 1000000000)
    lowerLo := (3406568103 / 10000000000)
    lowerHi := (3409612457 / 10000000000)
    upperLo := (8719634609 / 10000000000)
    upperHi := (4361456917 / 5000000000)
    trialLo := (1704806227 / 5000000000)
    trialHi := (2179908653 / 2500000000)
  }
  aBox := ((535884907 / 1000000000), (5362979317 / 10000000000))
  bBox := ((1232114837 / 1250000000), (9861925049 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (65830391 / 1280000000)
  costHi := (1321261 / 25600000)
  pair12 := {
    gainLo := (135164777 / 100000000)
    gainHi := (16897137 / 12500000)
    shiftedGain := (1351770959 / 1000000000)
    lowerLo := (6671932933 / 10000000000)
    lowerHi := (6675446637 / 10000000000)
    upperLo := (446217161 / 312500000)
    upperHi := (1785598813 / 1250000000)
    trialLo := (3337723317 / 5000000000)
    trialHi := (2855789831 / 2000000000)
  }
  pair23 := {
    gainLo := (4576397 / 4000000)
    gainHi := (114423507 / 100000000)
    shiftedGain := (1144235069 / 1000000000)
    lowerLo := (3403531597 / 10000000000)
    lowerHi := (3406568777 / 10000000000)
    upperLo := (2180728277 / 2500000000)
    upperHi := (872618449 / 1000000000)
    trialLo := (1703284387 / 5000000000)
    trialHi := (8722913111 / 10000000000)
  }
  aBox := ((669341709 / 1250000000), (5358850027 / 10000000000))
  bBox := ((9861923889 / 10000000000), (4933457593 / 5000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (1321261 / 25600000)
  costHi := (66295709 / 1280000000)
  pair12 := {
    gainLo := (67576239 / 50000000)
    gainHi := (6758239 / 5000000)
    shiftedGain := (1351647799 / 1000000000)
    lowerLo := (6668429249 / 10000000000)
    lowerHi := (6671933791 / 10000000000)
    upperLo := (14284789079 / 10000000000)
    upperHi := (3572654713 / 2500000000)
    trialLo := (1667983447 / 2500000000)
    trialHi := (7142394541 / 5000000000)
  }
  pair23 := {
    gainLo := (22879273 / 20000000)
    gainHi := (14301241 / 12500000)
    shiftedGain := (1144099279 / 1000000000)
    lowerLo := (3400502017 / 10000000000)
    lowerHi := (340353227 / 1000000000)
    upperLo := (2181545941 / 2500000000)
    upperHi := (545590473 / 625000000)
    trialLo := (3403532267 / 10000000000)
    trialHi := (8726183767 / 10000000000)
  }
  aBox := ((5350632083 / 10000000000), (1338683657 / 2500000000))
  bBox := ((9866914027 / 10000000000), (197437807 / 200000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (66295709 / 1280000000)
  costHi := (4158023 / 80000000)
  pair12 := {
    gainLo := (33785049 / 25000000)
    gainHi := (135152481 / 100000000)
    shiftedGain := (1351524809 / 1000000000)
    lowerLo := (6664934693 / 10000000000)
    lowerHi := (3334215053 / 5000000000)
    upperLo := (3572654357 / 2500000000)
    upperHi := (7148217827 / 5000000000)
    trialLo := (6668430103 / 10000000000)
    trialHi := (14290617431 / 10000000000)
  }
  pair23 := {
    gainLo := (14297853 / 12500000)
    gainHi := (7149773 / 6250000)
    shiftedGain := (1143963679 / 1000000000)
    lowerLo := (1698739671 / 5000000000)
    lowerHi := (340050269 / 1000000000)
    upperLo := (8729446843 / 10000000000)
    upperHi := (2183175773 / 2500000000)
    trialLo := (3400502687 / 10000000000)
    trialHi := (4364723423 / 5000000000)
  }
  aBox := ((5346544219 / 10000000000), (5350633037 / 10000000000))
  bBox := ((4935944597 / 5000000000), (15802961 / 16000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (4158023 / 80000000)
  costHi := (66761027 / 1280000000)
  pair12 := {
    gainLo := (13512793 / 10000000)
    gainHi := (135140199 / 100000000)
    shiftedGain := (1351401989 / 1000000000)
    lowerLo := (1665362237 / 2500000000)
    lowerHi := (133298711 / 200000000)
    upperLo := (1429643423 / 1000000000)
    upperHi := (3575560353 / 2500000000)
    trialLo := (6664935547 / 10000000000)
    trialHi := (14296434233 / 10000000000)
  }
  pair23 := {
    gainLo := (114369303 / 100000000)
    gainHi := (114382827 / 100000000)
    shiftedGain := (1143828269 / 1000000000)
    lowerLo := (848615943 / 2500000000)
    lowerHi := (679496003 / 2000000000)
    upperLo := (272896949 / 312500000)
    upperHi := (1747190169 / 2000000000)
    trialLo := (849370003 / 2500000000)
    trialHi := (8732702371 / 10000000000)
  }
  aBox := ((2671234999 / 5000000000), (5346545171 / 10000000000))
  bBox := ((9876849471 / 10000000000), (9881796093 / 10000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (66761027 / 1280000000)
  costHi := (33496843 / 640000000)
  pair12 := {
    gainLo := (135115681 / 100000000)
    gainHi := (135127933 / 100000000)
    shiftedGain := (1351279329 / 1000000000)
    lowerLo := (3328986133 / 5000000000)
    lowerHi := (6661449803 / 10000000000)
    upperLo := (14302239989 / 10000000000)
    upperHi := (7154017841 / 5000000000)
    trialLo := (33307249 / 50000000)
    trialHi := (1787779999 / 1250000000)
  }
  pair23 := {
    gainLo := (571779 / 500000)
    gainHi := (57184653 / 50000000)
    shiftedGain := (1143693059 / 1000000000)
    lowerLo := (3391454839 / 10000000000)
    lowerHi := (848616111 / 2500000000)
    upperLo := (8735950121 / 10000000000)
    upperHi := (8739191329 / 10000000000)
    trialLo := (3394464441 / 10000000000)
    trialHi := (2183987531 / 2500000000)
  }
  aBox := ((2669204591 / 5000000000), (1335617737 / 2500000000))
  bBox := ((494089747 / 500000000), (617920439 / 625000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (33496843 / 640000000)
  costHi := (13445269 / 256000000)
  pair12 := {
    gainLo := (16887931 / 12500000)
    gainHi := (33778921 / 25000000)
    shiftedGain := (1351156839 / 1000000000)
    lowerLo := (665450433 / 1000000000)
    lowerHi := (10403083 / 15625000)
    upperLo := (715401713 / 500000000)
    upperHi := (14313818967 / 10000000000)
    trialLo := (6657973117 / 10000000000)
    trialHi := (14308034263 / 10000000000)
  }
  pair23 := {
    gainLo := (28585579 / 25000000)
    gainHi := (114355803 / 100000000)
    shiftedGain := (1143558029 / 1000000000)
    lowerLo := (423556593 / 1250000000)
    lowerHi := (339145551 / 1000000000)
    upperLo := (4369595303 / 5000000000)
    upperHi := (1092803041 / 1250000000)
    trialLo := (3391455507 / 10000000000)
    trialHi := (8739190609 / 10000000000)
  }
  aBox := ((1333590423 / 2500000000), (533841013 / 1000000000))
  bBox := ((9886725873 / 10000000000), (4945821749 / 5000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (13445269 / 256000000)
  costHi := (16864751 / 320000000)
  pair12 := {
    gainLo := (135091231 / 100000000)
    gainHi := (135103451 / 100000000)
    shiftedGain := (1351034509 / 1000000000)
    lowerLo := (6651045109 / 10000000000)
    lowerHi := (6654505183 / 10000000000)
    upperLo := (14313817547 / 10000000000)
    upperHi := (14319591297 / 10000000000)
    trialLo := (332725259 / 500000000)
    trialHi := (286276351 / 200000000)
  }
  pair23 := {
    gainLo := (28582213 / 25000000)
    gainHi := (114342319 / 100000000)
    shiftedGain := (1143423189 / 1000000000)
    lowerLo := (423182211 / 1250000000)
    lowerHi := (677690683 / 2000000000)
    upperLo := (4371211803 / 5000000000)
    upperHi := (1093206203 / 1250000000)
    trialLo := (847113353 / 2500000000)
    trialHi := (8742423609 / 10000000000)
  }
  aBox := ((2665163803 / 5000000000), (2667181319 / 5000000000))
  bBox := ((9891642349 / 10000000000), (9896545401 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (16864751 / 320000000)
  costHi := (67691663 / 1280000000)
  pair12 := {
    gainLo := (13507903 / 10000000)
    gainHi := (67545617 / 50000000)
    shiftedGain := (1350912339 / 1000000000)
    lowerLo := (6647594573 / 10000000000)
    lowerHi := (6651045961 / 10000000000)
    upperLo := (14319589877 / 10000000000)
    upperHi := (7162676349 / 5000000000)
    trialLo := (3325522979 / 5000000000)
    trialHi := (357989747 / 250000000)
  }
  pair23 := {
    gainLo := (57157703 / 50000000)
    gainHi := (22865771 / 20000000)
    shiftedGain := (1143288549 / 1000000000)
    lowerLo := (3382469203 / 10000000000)
    lowerHi := (1692729179 / 5000000000)
    upperLo := (4372824451 / 5000000000)
    upperHi := (4374433859 / 5000000000)
    trialLo := (677091671 / 2000000000)
    trialHi := (1749129781 / 2000000000)
  }
  aBox := ((2663153267 / 5000000000), (5330328551 / 10000000000))
  bBox := ((4948272127 / 5000000000), (4950716597 / 5000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (67691663 / 1280000000)
  costHi := (33962161 / 640000000)
  pair12 := {
    gainLo := (27013369 / 20000000)
    gainHi := (135079033 / 100000000)
    shiftedGain := (1350790329 / 1000000000)
    lowerLo := (6644152691 / 10000000000)
    lowerHi := (207737357 / 312500000)
    upperLo := (14325351279 / 10000000000)
    upperHi := (17913879 / 12500000)
    trialLo := (6647595421 / 10000000000)
    trialHi := (7162675641 / 5000000000)
  }
  pair23 := {
    gainLo := (114301979 / 100000000)
    gainHi := (114315409 / 100000000)
    shiftedGain := (1143154089 / 1000000000)
    lowerLo := (844871873 / 2500000000)
    lowerHi := (3382469873 / 10000000000)
    upperLo := (4374433499 / 5000000000)
    upperHi := (1750415679 / 2000000000)
    trialLo := (338246987 / 1000000000)
    trialHi := (8748867001 / 10000000000)
  }
  aBox := ((1330574639 / 2500000000), (5326307477 / 10000000000))
  bBox := ((618839503 / 625000000), (247657669 / 250000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (33962161 / 640000000)
  costHi := (68156981 / 1280000000)
  pair12 := {
    gainLo := (135054677 / 100000000)
    gainHi := (4220839 / 3125000)
    shiftedGain := (1350668479 / 1000000000)
    lowerLo := (3320359857 / 5000000000)
    lowerHi := (6644153541 / 10000000000)
    upperLo := (7165550891 / 5000000000)
    upperHi := (358421059 / 250000000)
    trialLo := (3322076769 / 5000000000)
    trialHi := (2866220357 / 2000000000)
  }
  pair23 := {
    gainLo := (11428857 / 10000000)
    gainHi := (57150991 / 50000000)
    shiftedGain := (1143019819 / 1000000000)
    lowerLo := (3376512311 / 10000000000)
    lowerHi := (3379488161 / 10000000000)
    upperLo := (4376038837 / 5000000000)
    upperHi := (8755281913 / 10000000000)
    trialLo := (1689744079 / 5000000000)
    trialHi := (8752077677 / 10000000000)
  }
  aBox := ((5318303597 / 10000000000), (5322299497 / 10000000000))
  bBox := ((619144101 / 625000000), (396446647 / 400000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (68156981 / 1280000000)
  costHi := (1709741 / 32000000)
  pair12 := {
    gainLo := (33760631 / 25000000)
    gainHi := (3376367 / 2500000)
    shiftedGain := (1350546799 / 1000000000)
    lowerLo := (3318647523 / 5000000000)
    lowerHi := (3320360281 / 5000000000)
    upperLo := (7168420471 / 5000000000)
    upperHi := (14342571147 / 10000000000)
    trialLo := (6640720559 / 10000000000)
    trialHi := (2867368189 / 2000000000)
  }
  pair23 := {
    gainLo := (114275181 / 100000000)
    gainHi := (114288573 / 100000000)
    shiftedGain := (1142885729 / 1000000000)
    lowerLo := (1686772041 / 5000000000)
    lowerHi := (3376512979 / 10000000000)
    upperLo := (4377640597 / 5000000000)
    upperHi := (4379238909 / 5000000000)
    trialLo := (211032061 / 625000000)
    trialHi := (8755281197 / 10000000000)
  }
  aBox := ((5314321581 / 10000000000), (664788067 / 1250000000))
  bBox := ((9911165033 / 10000000000), (4958005757 / 5000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (1709741 / 32000000)
  costHi := (68622299 / 1280000000)
  pair12 := {
    gainLo := (135030387 / 100000000)
    gainHi := (135042527 / 100000000)
    shiftedGain := (1350425269 / 1000000000)
    lowerLo := (6633878941 / 10000000000)
    lowerHi := (3318647947 / 5000000000)
    upperLo := (14342569731 / 10000000000)
    upperHi := (14348289119 / 10000000000)
    trialLo := (6637295891 / 10000000000)
    trialHi := (7171284867 / 5000000000)
  }
  pair23 := {
    gainLo := (114261809 / 100000000)
    gainHi := (7142199 / 6250000)
    shiftedGain := (1142751839 / 1000000000)
    lowerLo := (84264553 / 250000000)
    lowerHi := (13494179 / 40000000)
    upperLo := (8758477099 / 10000000000)
    upperHi := (8761666847 / 10000000000)
    trialLo := (3373544747 / 10000000000)
    trialHi := (4379238551 / 5000000000)
  }
  aBox := ((1327588031 / 2500000000), (2657161259 / 5000000000))
  bBox := ((9916010373 / 10000000000), (2480210807 / 2500000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (63038483 / 1280000000) (68622299 / 1280000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells06
