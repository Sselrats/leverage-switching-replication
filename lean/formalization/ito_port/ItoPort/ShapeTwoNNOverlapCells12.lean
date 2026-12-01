import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells12
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (1228478483 / 20480000000)
  costHi := (614355571 / 10240000000)
  pair12 := {
    gainLo := (134613647 / 100000000)
    gainHi := (16826797 / 12500000)
    shiftedGain := (1346143759 / 1000000000)
    lowerLo := (1629735387 / 2500000000)
    lowerHi := (3259569381 / 5000000000)
    upperLo := (7271201939 / 5000000000)
    upperHi := (14542741001 / 10000000000)
    trialLo := (6519138759 / 10000000000)
    trialHi := (14542403881 / 10000000000)
  }
  pair23 := {
    gainLo := (22760661 / 20000000)
    gainHi := (56902053 / 50000000)
    shiftedGain := (1138041059 / 1000000000)
    lowerLo := (1635229819 / 5000000000)
    lowerHi := (3270632229 / 10000000000)
    upperLo := (2217297879 / 2500000000)
    upperHi := (8869377021 / 10000000000)
    trialLo := (1635316113 / 5000000000)
    trialHi := (8869191519 / 10000000000)
  }
  aBox := ((40455877 / 78125000), (5178576333 / 10000000000))
  bBox := ((10082182067 / 10000000000), (10082457963 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (614355571 / 10240000000)
  costHi := (1228943801 / 20480000000)
  pair12 := {
    gainLo := (134612921 / 100000000)
    gainHi := (2692273 / 2000000)
    shiftedGain := (1346136499 / 1000000000)
    lowerLo := (3259372581 / 5000000000)
    lowerHi := (6518942363 / 10000000000)
    upperLo := (14542739611 / 10000000000)
    upperHi := (3635769181 / 2500000000)
    trialLo := (162973559 / 250000000)
    trialHi := (7271369807 / 5000000000)
  }
  pair23 := {
    gainLo := (28450627 / 25000000)
    gainHi := (28450827 / 25000000)
    shiftedGain := (1138033079 / 1000000000)
    lowerLo := (3270287919 / 10000000000)
    lowerHi := (3270460287 / 10000000000)
    upperLo := (8869376323 / 10000000000)
    upperHi := (4434780793 / 5000000000)
    trialLo := (817615071 / 2500000000)
    trialHi := (4434688163 / 5000000000)
  }
  aBox := ((5178129229 / 10000000000), (2589176569 / 5000000000))
  bBox := ((5041228439 / 5000000000), (10082732571 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (1228943801 / 20480000000)
  costHi := (61458823 / 1024000000)
  pair12 := {
    gainLo := (33653049 / 25000000)
    gainHi := (33653231 / 25000000)
    shiftedGain := (1346129239 / 1000000000)
    lowerLo := (325927453 / 500000000)
    lowerHi := (6518745977 / 10000000000)
    upperLo := (7271537667 / 5000000000)
    upperHi := (581736479 / 400000000)
    trialLo := (3259372987 / 5000000000)
    trialHi := (14543075337 / 10000000000)
  }
  pair23 := {
    gainLo := (11380171 / 10000000)
    gainHi := (113802511 / 100000000)
    shiftedGain := (1138025109 / 1000000000)
    lowerLo := (408764499 / 1250000000)
    lowerHi := (408786071 / 1250000000)
    upperLo := (8869560889 / 10000000000)
    upperHi := (70957971 / 80000000)
    trialLo := (654057713 / 2000000000)
    trialHi := (2217390223 / 2500000000)
  }
  aBox := ((323619139 / 625000000), (5178130111 / 10000000000))
  bBox := ((10082731487 / 10000000000), (10083007159 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (61458823 / 1024000000)
  costHi := (1229409119 / 20480000000)
  pair12 := {
    gainLo := (13461147 / 10000000)
    gainHi := (134612199 / 100000000)
    shiftedGain := (1346121989 / 1000000000)
    lowerLo := (6518352699 / 10000000000)
    lowerHi := (3259274937 / 5000000000)
    upperLo := (1817926323 / 1250000000)
    upperHi := (14543747677 / 10000000000)
    trialLo := (6518549871 / 10000000000)
    trialHi := (14543410587 / 10000000000)
  }
  pair23 := {
    gainLo := (113800913 / 100000000)
    gainHi := (113801713 / 100000000)
    shiftedGain := (1138017129 / 1000000000)
    lowerLo := (102185759 / 312500000)
    lowerHi := (3270116641 / 10000000000)
    upperLo := (8869745677 / 10000000000)
    upperHi := (8869930923 / 10000000000)
    trialLo := (1635058319 / 5000000000)
    trialHi := (110871821 / 125000000)
  }
  aBox := ((5177683241 / 10000000000), (2588953553 / 5000000000))
  bBox := ((5041503037 / 5000000000), (2520820431 / 2500000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (1229409119 / 20480000000)
  costHi := (614820889 / 10240000000)
  pair12 := {
    gainLo := (16826343 / 12500000)
    gainHi := (134611473 / 100000000)
    shiftedGain := (1346114729 / 1000000000)
    lowerLo := (101846193 / 156250000)
    lowerHi := (3259176757 / 5000000000)
    upperLo := (14543746287 / 10000000000)
    upperHi := (1454408337 / 1000000000)
    trialLo := (6518353511 / 10000000000)
    trialHi := (1454374629 / 1000000000)
  }
  pair23 := {
    gainLo := (28450029 / 25000000)
    gainHi := (28450229 / 25000000)
    shiftedGain := (1138009159 / 1000000000)
    lowerLo := (204360787 / 625000000)
    lowerHi := (3269944937 / 10000000000)
    upperLo := (354797209 / 400000000)
    upperHi := (4435057731 / 5000000000)
    trialLo := (1634972467 / 5000000000)
    trialHi := (2217482557 / 2500000000)
  }
  aBox := ((129436507 / 250000000), (5177684123 / 10000000000))
  bBox := ((7877563 / 7812500), (2520889067 / 2500000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (614820889 / 10240000000)
  costHi := (1229874437 / 20480000000)
  pair12 := {
    gainLo := (134610019 / 100000000)
    gainHi := (134610747 / 100000000)
    shiftedGain := (1346107469 / 1000000000)
    lowerLo := (6517960287 / 10000000000)
    lowerHi := (3259078583 / 5000000000)
    upperLo := (727204099 / 500000000)
    upperHi := (14544418591 / 10000000000)
    trialLo := (6518157163 / 10000000000)
    trialHi := (14544081983 / 10000000000)
  }
  pair23 := {
    gainLo := (113799319 / 100000000)
    gainHi := (113800119 / 100000000)
    shiftedGain := (1138001189 / 1000000000)
    lowerLo := (3269600903 / 10000000000)
    lowerHi := (3269773241 / 10000000000)
    upperLo := (1774022953 / 2000000000)
    upperHi := (8870299993 / 10000000000)
    trialLo := (1634886619 / 5000000000)
    trialHi := (554382173 / 625000000)
  }
  aBox := ((5177237487 / 10000000000), (5177461161 / 10000000000))
  bBox := ((630222199 / 625000000), (1008383061 / 1000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (1229874437 / 20480000000)
  costHi := (153763387 / 2560000000)
  pair12 := {
    gainLo := (134609293 / 100000000)
    gainHi := (67305011 / 50000000)
    shiftedGain := (1346100219 / 1000000000)
    lowerLo := (3258881983 / 5000000000)
    lowerHi := (3258980551 / 5000000000)
    upperLo := (14544417201 / 10000000000)
    upperHi := (1818094283 / 1250000000)
    trialLo := (6517961099 / 10000000000)
    trialHi := (3636104301 / 2500000000)
  }
  pair23 := {
    gainLo := (56899261 / 50000000)
    gainHi := (56899661 / 50000000)
    shiftedGain := (1137993219 / 1000000000)
    lowerLo := (1634714611 / 5000000000)
    lowerHi := (204350097 / 625000000)
    upperLo := (1774059859 / 2000000000)
    upperHi := (4435242257 / 5000000000)
    trialLo := (3269601549 / 10000000000)
    trialHi := (4435149649 / 5000000000)
  }
  aBox := ((5177014569 / 10000000000), (161788699 / 312500000))
  bBox := ((5041914763 / 5000000000), (10084105111 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (153763387 / 2560000000)
  costHi := (246067951 / 4096000000)
  pair12 := {
    gainLo := (16826071 / 12500000)
    gainHi := (8413081 / 6250000)
    shiftedGain := (1346092959 / 1000000000)
    lowerLo := (6517567927 / 10000000000)
    lowerHi := (325888239 / 500000000)
    upperLo := (7272376437 / 5000000000)
    upperHi := (2909017893 / 2000000000)
    trialLo := (6517764777 / 10000000000)
    trialHi := (14544752877 / 10000000000)
  }
  pair23 := {
    gainLo := (4551909 / 4000000)
    gainHi := (4551941 / 4000000)
    shiftedGain := (1137985249 / 1000000000)
    lowerLo := (3269257549 / 10000000000)
    lowerHi := (204339367 / 625000000)
    upperLo := (1108810477 / 1250000000)
    upperHi := (4435334513 / 5000000000)
    trialLo := (3269429869 / 10000000000)
    trialHi := (8870483819 / 10000000000)
  }
  aBox := ((5176791819 / 10000000000), (103540309 / 200000000))
  bBox := ((10084104027 / 10000000000), (1008437941 / 1000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (246067951 / 4096000000)
  costHi := (615286207 / 10240000000)
  pair12 := {
    gainLo := (134607843 / 100000000)
    gainHi := (134608571 / 100000000)
    shiftedGain := (1346085709 / 1000000000)
    lowerLo := (6517371901 / 10000000000)
    lowerHi := (6517568741 / 10000000000)
    upperLo := (581803523 / 400000000)
    upperHi := (2909084931 / 2000000000)
    trialLo := (3258784369 / 5000000000)
    trialHi := (7272544039 / 5000000000)
  }
  pair23 := {
    gainLo := (1778077 / 1562500)
    gainHi := (3556179 / 3125000)
    shiftedGain := (1137977279 / 1000000000)
    lowerLo := (817271471 / 2500000000)
    lowerHi := (3269258199 / 10000000000)
    upperLo := (8870668329 / 10000000000)
    upperHi := (887085353 / 1000000000)
    trialLo := (817314549 / 2500000000)
    trialHi := (2217667083 / 2500000000)
  }
  aBox := ((5176569091 / 10000000000), (51767927 / 100000000))
  bBox := ((5042189163 / 5000000000), (1260581711 / 1250000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (615286207 / 10240000000)
  costHi := (1230805073 / 20480000000)
  pair12 := {
    gainLo := (134607117 / 100000000)
    gainHi := (67303923 / 50000000)
    shiftedGain := (1346078459 / 1000000000)
    lowerLo := (3258587809 / 5000000000)
    lowerHi := (1303474543 / 2000000000)
    upperLo := (2909084653 / 2000000000)
    upperHi := (7272880149 / 5000000000)
    trialLo := (814671589 / 1250000000)
    trialHi := (3636355817 / 2500000000)
  }
  pair23 := {
    gainLo := (113796131 / 100000000)
    gainHi := (113796931 / 100000000)
    shiftedGain := (1137969309 / 1000000000)
    lowerLo := (1634457113 / 5000000000)
    lowerHi := (3269086533 / 10000000000)
    upperLo := (8870852833 / 10000000000)
    upperHi := (354841521 / 400000000)
    trialLo := (326908653 / 1000000000)
    trialHi := (2217713209 / 2500000000)
  }
  aBox := ((2588173119 / 5000000000), (1294142493 / 2500000000))
  bBox := ((2521163151 / 2500000000), (2521232031 / 2500000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (1230805073 / 20480000000)
  costHi := (307759433 / 5120000000)
  pair12 := {
    gainLo := (16825799 / 12500000)
    gainHi := (1682589 / 1250000)
    shiftedGain := (1346071199 / 1000000000)
    lowerLo := (3258489809 / 5000000000)
    lowerHi := (407323527 / 625000000)
    upperLo := (3636439727 / 2500000000)
    upperHi := (14546095469 / 10000000000)
    trialLo := (6517176429 / 10000000000)
    trialHi := (14545758911 / 10000000000)
  }
  pair23 := {
    gainLo := (56897667 / 50000000)
    gainHi := (56898067 / 50000000)
    shiftedGain := (1137961339 / 1000000000)
    lowerLo := (204296411 / 625000000)
    lowerHi := (26151319 / 80000000)
    upperLo := (8871037327 / 10000000000)
    upperHi := (8871222511 / 10000000000)
    trialLo := (408614359 / 1250000000)
    trialHi := (887103733 / 1000000000)
  }
  aBox := ((5176123553 / 10000000000), (5176347119 / 10000000000))
  bBox := ((31515397 / 31250000), (5042601179 / 5000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (307759433 / 5120000000)
  costHi := (1231270391 / 20480000000)
  pair12 := {
    gainLo := (134605667 / 100000000)
    gainHi := (26921279 / 20000000)
    shiftedGain := (1346063949 / 1000000000)
    lowerLo := (6516783631 / 10000000000)
    lowerHi := (407311277 / 625000000)
    upperLo := (14546094079 / 10000000000)
    upperHi := (1454643063 / 1000000000)
    trialLo := (6516980429 / 10000000000)
    trialHi := (7273047041 / 5000000000)
  }
  pair23 := {
    gainLo := (113794537 / 100000000)
    gainHi := (113795337 / 100000000)
    shiftedGain := (1137953369 / 1000000000)
    lowerLo := (1634285467 / 5000000000)
    lowerHi := (130749729 / 400000000)
    upperLo := (8871221813 / 10000000000)
    upperHi := (2217851747 / 2500000000)
    trialLo := (1634371611 / 5000000000)
    trialHi := (1108902727 / 1250000000)
  }
  aBox := ((517590089 / 1000000000), (2588062217 / 5000000000))
  bBox := ((5042600637 / 5000000000), (10085476571 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (1231270391 / 20480000000)
  costHi := (24630061 / 409600000)
  pair12 := {
    gainLo := (67302471 / 50000000)
    gainHi := (13460567 / 10000000)
    shiftedGain := (1346056699 / 1000000000)
    lowerLo := (814573457 / 1250000000)
    lowerHi := (1303356889 / 2000000000)
    upperLo := (363660731 / 250000000)
    upperHi := (727338289 / 500000000)
    trialLo := (3258392221 / 5000000000)
    trialHi := (14546429243 / 10000000000)
  }
  pair23 := {
    gainLo := (113793741 / 100000000)
    gainHi := (5689727 / 5000000)
    shiftedGain := (1137945399 / 1000000000)
    lowerLo := (1634199757 / 5000000000)
    lowerHi := (3268571583 / 10000000000)
    upperLo := (887140629 / 1000000000)
    upperHi := (1108948903 / 1250000000)
    trialLo := (163428579 / 500000000)
    trialHi := (8871406293 / 10000000000)
  }
  aBox := ((1035135679 / 2000000000), (5175901771 / 10000000000))
  bBox := ((10085475487 / 10000000000), (10085750583 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (24630061 / 409600000)
  costHi := (1231735709 / 20480000000)
  pair12 := {
    gainLo := (134604217 / 100000000)
    gainHi := (26920989 / 20000000)
    shiftedGain := (1346049449 / 1000000000)
    lowerLo := (1303278339 / 2000000000)
    lowerHi := (651658847 / 1000000000)
    upperLo := (14546764391 / 10000000000)
    upperHi := (14547100921 / 10000000000)
    trialLo := (6516588467 / 10000000000)
    trialHi := (7273382197 / 5000000000)
  }
  pair23 := {
    gainLo := (7112059 / 6250000)
    gainHi := (7112109 / 6250000)
    shiftedGain := (1137937439 / 1000000000)
    lowerLo := (3268227887 / 10000000000)
    lowerHi := (3268400163 / 10000000000)
    upperLo := (8871590527 / 10000000000)
    upperHi := (8871775683 / 10000000000)
    trialLo := (20427501 / 62500000)
    trialHi := (887159053 / 1000000000)
  }
  aBox := ((207018231 / 400000000), (207027171 / 400000000))
  bBox := ((10085749499 / 10000000000), (10086024753 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (1231735709 / 20480000000)
  costHi := (76998023 / 1280000000)
  pair12 := {
    gainLo := (134603491 / 100000000)
    gainHi := (6730211 / 5000000)
    shiftedGain := (1346042199 / 1000000000)
    lowerLo := (1629048869 / 2500000000)
    lowerHi := (1629098127 / 2500000000)
    upperLo := (14547099531 / 10000000000)
    upperHi := (7273718257 / 5000000000)
    trialLo := (1303278501 / 2000000000)
    trialHi := (7273549767 / 5000000000)
  }
  pair23 := {
    gainLo := (113792147 / 100000000)
    gainHi := (113792947 / 100000000)
    shiftedGain := (1137929469 / 1000000000)
    lowerLo := (817014067 / 2500000000)
    lowerHi := (408528567 / 1250000000)
    upperLo := (4435887493 / 5000000000)
    upperHi := (4435980067 / 5000000000)
    trialLo := (3268228533 / 10000000000)
    trialHi := (8871774989 / 10000000000)
  }
  aBox := ((5175233031 / 10000000000), (323466041 / 625000000))
  bBox := ((10086023669 / 10000000000), (10086299081 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (76998023 / 1280000000)
  costHi := (1232201027 / 20480000000)
  pair12 := {
    gainLo := (67301383 / 50000000)
    gainHi := (67301747 / 50000000)
    shiftedGain := (1346034939 / 1000000000)
    lowerLo := (325799977 / 500000000)
    lowerHi := (6516196289 / 10000000000)
    upperLo := (116379481 / 80000000)
    upperHi := (2909554327 / 2000000000)
    trialLo := (3258098143 / 5000000000)
    trialHi := (1818429391 / 1250000000)
  }
  pair23 := {
    gainLo := (113791351 / 100000000)
    gainHi := (2275843 / 2000000)
    shiftedGain := (1137921499 / 1000000000)
    lowerLo := (3267884871 / 10000000000)
    lowerHi := (3268056917 / 10000000000)
    upperLo := (8871959437 / 10000000000)
    upperHi := (1109018043 / 1250000000)
    trialLo := (1634028457 / 5000000000)
    trialHi := (110899493 / 125000000)
  }
  aBox := ((25875053 / 50000000), (5175233911 / 10000000000))
  bBox := ((5043148999 / 5000000000), (2521643257 / 2500000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (1232201027 / 20480000000)
  costHi := (616216843 / 10240000000)
  pair12 := {
    gainLo := (67301021 / 50000000)
    gainHi := (134602769 / 100000000)
    shiftedGain := (1346027689 / 1000000000)
    lowerLo := (6515803887 / 10000000000)
    lowerHi := (6516000353 / 10000000000)
    upperLo := (2909554049 / 2000000000)
    upperHi := (3637026571 / 2500000000)
    trialLo := (130320007 / 200000000)
    trialHi := (1818471281 / 1250000000)
  }
  pair23 := {
    gainLo := (56895277 / 50000000)
    gainHi := (56895677 / 50000000)
    shiftedGain := (1137913539 / 1000000000)
    lowerLo := (3267713267 / 10000000000)
    lowerHi := (40848569 / 125000000)
    upperLo := (8872143647 / 10000000000)
    upperHi := (1109041097 / 1250000000)
    trialLo := (3267885517 / 10000000000)
    trialHi := (177442873 / 200000000)
  }
  aBox := ((161712131 / 312500000), (5175011481 / 10000000000))
  bBox := ((2017314389 / 2000000000), (5043423477 / 5000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (616216843 / 10240000000)
  costHi := (246533269 / 4096000000)
  pair12 := {
    gainLo := (134601317 / 100000000)
    gainHi := (26920409 / 20000000)
    shiftedGain := (1346020449 / 1000000000)
    lowerLo := (814450997 / 1250000000)
    lowerHi := (65158047 / 100000000)
    upperLo := (7274052447 / 5000000000)
    upperHi := (2909688277 / 2000000000)
    trialLo := (6515804697 / 10000000000)
    trialHi := (14548104897 / 10000000000)
  }
  pair23 := {
    gainLo := (56894879 / 50000000)
    gainHi := (113790557 / 100000000)
    shiftedGain := (1137905569 / 1000000000)
    lowerLo := (1633770943 / 5000000000)
    lowerHi := (816928479 / 2500000000)
    upperLo := (8872328079 / 10000000000)
    upperHi := (8872512969 / 10000000000)
    trialLo := (3267713913 / 10000000000)
    trialHi := (4436164041 / 5000000000)
  }
  aBox := ((1034913161 / 2000000000), (323424317 / 625000000))
  bBox := ((1008684587 / 1000000000), (5043560429 / 5000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (246533269 / 4096000000)
  costHi := (308224751 / 5120000000)
  pair12 := {
    gainLo := (8412537 / 6250000)
    gainHi := (3365033 / 2500000)
    shiftedGain := (1346013199 / 1000000000)
    lowerLo := (6515412079 / 10000000000)
    lowerHi := (651560879 / 1000000000)
    upperLo := (2909687999 / 2000000000)
    upperHi := (3637194119 / 2500000000)
    trialLo := (6515608787 / 10000000000)
    trialHi := (7274219999 / 5000000000)
  }
  pair23 := {
    gainLo := (56894481 / 50000000)
    gainHi := (113789761 / 100000000)
    shiftedGain := (1137897609 / 1000000000)
    lowerLo := (204210657 / 625000000)
    lowerHi := (653508507 / 2000000000)
    upperLo := (554532017 / 625000000)
    upperHi := (138635893 / 156250000)
    trialLo := (816885633 / 2500000000)
    trialHi := (354900491 / 400000000)
  }
  aBox := ((5174343439 / 10000000000), (1034913337 / 2000000000))
  bBox := ((5043559887 / 5000000000), (10087394741 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (308224751 / 5120000000)
  costHi := (1233131663 / 20480000000)
  pair12 := {
    gainLo := (134599867 / 100000000)
    gainHi := (26920119 / 20000000)
    shiftedGain := (1346005949 / 1000000000)
    lowerLo := (3257608097 / 5000000000)
    lowerHi := (1628853223 / 2500000000)
    upperLo := (7274387543 / 5000000000)
    upperHi := (14549111557 / 10000000000)
    trialLo := (6515412889 / 10000000000)
    trialHi := (14548775089 / 10000000000)
  }
  pair23 := {
    gainLo := (22757633 / 20000000)
    gainHi := (22757793 / 20000000)
    shiftedGain := (1137889649 / 1000000000)
    lowerLo := (3267198931 / 10000000000)
    lowerHi := (3267371161 / 10000000000)
    upperLo := (1774539291 / 2000000000)
    upperHi := (4436440779 / 5000000000)
    trialLo := (1633685579 / 5000000000)
    trialHi := (4436348229 / 5000000000)
  }
  aBox := ((5174120949 / 10000000000), (5174344319 / 10000000000))
  bBox := ((10087393657 / 10000000000), (5043834391 / 5000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (1233131663 / 20480000000)
  costHi := (616682161 / 10240000000)
  pair12 := {
    gainLo := (67299571 / 50000000)
    gainHi := (13459987 / 10000000)
    shiftedGain := (1345998699 / 1000000000)
    lowerLo := (3257510161 / 5000000000)
    lowerHi := (6515217007 / 10000000000)
    upperLo := (14549110167 / 10000000000)
    upperHi := (3637361657 / 2500000000)
    trialLo := (1628804251 / 2500000000)
    trialHi := (1454911017 / 1000000000)
  }
  pair23 := {
    gainLo := (113787369 / 100000000)
    gainHi := (14223521 / 12500000)
    shiftedGain := (1137881679 / 1000000000)
    lowerLo := (3267027573 / 10000000000)
    lowerHi := (163359979 / 500000000)
    upperLo := (8872880861 / 10000000000)
    upperHi := (2218266431 / 2500000000)
    trialLo := (3267199577 / 10000000000)
    trialHi := (277277527 / 312500000)
  }
  aBox := ((5173898627 / 10000000000), (5174121829 / 10000000000))
  bBox := ((10087667699 / 10000000000), (5043971311 / 5000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (616682161 / 10240000000)
  costHi := (1233596981 / 20480000000)
  pair12 := {
    gainLo := (67299209 / 50000000)
    gainHi := (26919829 / 20000000)
    shiftedGain := (1345991449 / 1000000000)
    lowerLo := (6514824733 / 10000000000)
    lowerHi := (1303004227 / 2000000000)
    upperLo := (14549445239 / 10000000000)
    upperHi := (14549781227 / 10000000000)
    trialLo := (1628755283 / 2500000000)
    trialHi := (7274722621 / 5000000000)
  }
  pair23 := {
    gainLo := (113786573 / 100000000)
    gainHi := (28446843 / 25000000)
    shiftedGain := (1137873719 / 1000000000)
    lowerLo := (1633428111 / 5000000000)
    lowerHi := (1633514111 / 5000000000)
    upperLo := (8873065027 / 10000000000)
    upperHi := (8873249881 / 10000000000)
    trialLo := (3267028219 / 10000000000)
    trialHi := (887306503 / 1000000000)
  }
  aBox := ((5173676473 / 10000000000), (5173899507 / 10000000000))
  bBox := ((5043970769 / 5000000000), (504410813 / 500000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (1233596981 / 20480000000)
  costHi := (30845741 / 512000000)
  pair12 := {
    gainLo := (134597693 / 100000000)
    gainHi := (134598421 / 100000000)
    shiftedGain := (1345984209 / 1000000000)
    lowerLo := (3257314443 / 5000000000)
    lowerHi := (3257412773 / 5000000000)
    upperLo := (7274889919 / 5000000000)
    upperHi := (7275058139 / 5000000000)
    trialLo := (6514825543 / 10000000000)
    trialHi := (14549779841 / 10000000000)
  }
  pair23 := {
    gainLo := (113785777 / 100000000)
    gainHi := (7111661 / 6250000)
    shiftedGain := (1137865759 / 1000000000)
    lowerLo := (3266684879 / 10000000000)
    lowerHi := (3266856871 / 10000000000)
    upperLo := (277289037 / 312500000)
    upperHi := (8873434029 / 10000000000)
    trialLo := (816714217 / 2500000000)
    trialHi := (8873249187 / 10000000000)
  }
  aBox := ((2586727097 / 5000000000), (646709669 / 1250000000))
  bBox := ((10088215177 / 10000000000), (10088490057 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (30845741 / 512000000)
  costHi := (1234062299 / 20480000000)
  pair12 := {
    gainLo := (16824621 / 12500000)
    gainHi := (2103089 / 1562500)
    shiftedGain := (1345976959 / 1000000000)
    lowerLo := (6514433053 / 10000000000)
    lowerHi := (65146297 / 100000000)
    upperLo := (14550114889 / 10000000000)
    upperHi := (363761283 / 250000000)
    trialLo := (6514629697 / 10000000000)
    trialHi := (3637528723 / 2500000000)
  }
  pair23 := {
    gainLo := (113784981 / 100000000)
    gainHi := (5689289 / 5000000)
    shiftedGain := (1137857799 / 1000000000)
    lowerLo := (408314193 / 1250000000)
    lowerHi := (408335691 / 1250000000)
    upperLo := (2218358333 / 2500000000)
    upperHi := (1109202271 / 1250000000)
    trialLo := (130667421 / 400000000)
    trialHi := (1774686667 / 2000000000)
  }
  aBox := ((80831749 / 156250000), (5173455073 / 10000000000))
  bBox := ((5044244487 / 5000000000), (1261095479 / 1250000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (1228478483 / 20480000000) (1234062299 / 20480000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells12
