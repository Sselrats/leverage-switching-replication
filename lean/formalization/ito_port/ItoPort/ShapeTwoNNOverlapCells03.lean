import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells03
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (18606667 / 640000000)
  costHi := (9419663 / 320000000)
  pair12 := {
    gainLo := (68410309 / 50000000)
    gainHi := (136851059 / 100000000)
    shiftedGain := (1368510589 / 1000000000)
    lowerLo := (449425647 / 625000000)
    lowerHi := (1440282997 / 2000000000)
    upperLo := (13443878049 / 10000000000)
    upperHi := (2691996021 / 2000000000)
    trialLo := (3600707491 / 5000000000)
    trialHi := (3360969513 / 2500000000)
  }
  pair23 := {
    gainLo := (7265251 / 6250000)
    gainHi := (116277877 / 100000000)
    shiftedGain := (1162778769 / 1000000000)
    lowerLo := (1921826969 / 5000000000)
    lowerHi := (3852482049 / 10000000000)
    upperLo := (8242228147 / 10000000000)
    upperHi := (8251737021 / 10000000000)
    trialLo := (1926241023 / 5000000000)
    trialHi := (164844563 / 200000000)
  }
  aBox := ((6013429897 / 10000000000), (6028476229 / 10000000000))
  bBox := ((9073623779 / 10000000000), (9090823329 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (9419663 / 320000000)
  costHi := (3814397 / 128000000)
  pair12 := {
    gainLo := (136790317 / 100000000)
    gainHi := (136820621 / 100000000)
    shiftedGain := (1368206209 / 1000000000)
    lowerLo := (1795075213 / 2500000000)
    lowerHi := (3595405699 / 5000000000)
    upperLo := (13459978517 / 10000000000)
    upperHi := (168449577 / 125000000)
    trialLo := (1438162279 / 2000000000)
    trialHi := (336499463 / 250000000)
  }
  pair23 := {
    gainLo := (29052579 / 25000000)
    gainHi := (116244019 / 100000000)
    shiftedGain := (1162440189 / 1000000000)
    lowerLo := (153395957 / 400000000)
    lowerHi := (1921827361 / 5000000000)
    upperLo := (8251736177 / 10000000000)
    upperHi := (4130583999 / 5000000000)
    trialLo := (3843654719 / 10000000000)
    trialHi := (412586809 / 500000000)
  }
  aBox := ((5998611147 / 10000000000), (11744983 / 19531250))
  bBox := ((9090821729 / 10000000000), (569236599 / 625000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (3814397 / 128000000)
  costHi := (4826161 / 160000000)
  pair12 := {
    gainLo := (136760151 / 100000000)
    gainHi := (1709879 / 1250000)
    shiftedGain := (1367903199 / 1000000000)
    lowerLo := (143397671 / 200000000)
    lowerHi := (7180301893 / 10000000000)
    upperLo := (13475964577 / 10000000000)
    upperHi := (13491840001 / 10000000000)
    trialLo := (718030189 / 1000000000)
    trialHi := (673798229 / 500000000)
  }
  pair23 := {
    gainLo := (116176771 / 100000000)
    gainHi := (116210319 / 100000000)
    shiftedGain := (1162103189 / 1000000000)
    lowerLo := (239138413 / 625000000)
    lowerHi := (1917449853 / 5000000000)
    upperLo := (8261167157 / 10000000000)
    upperHi := (8270523617 / 10000000000)
    trialLo := (3834899703 / 10000000000)
    trialHi := (206529179 / 250000000)
  }
  aBox := ((5984010523 / 10000000000), (1499653133 / 2500000000))
  bBox := ((4553891999 / 5000000000), (4562260181 / 5000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (4826161 / 160000000)
  costHi := (19537303 / 640000000)
  pair12 := {
    gainLo := (68365059 / 50000000)
    gainHi := (68380077 / 50000000)
    shiftedGain := (1367601539 / 1000000000)
    lowerLo := (1789889151 / 2500000000)
    lowerHi := (7169884587 / 10000000000)
    upperLo := (13491838421 / 10000000000)
    upperHi := (675380189 / 500000000)
    trialLo := (896235573 / 1250000000)
    trialHi := (1686479803 / 1250000000)
  }
  pair23 := {
    gainLo := (58071689 / 50000000)
    gainHi := (58088387 / 50000000)
    shiftedGain := (1161767739 / 1000000000)
    lowerLo := (3817599401 / 10000000000)
    lowerHi := (1913107693 / 5000000000)
    upperLo := (4135261389 / 5000000000)
    upperHi := (1655961107 / 2000000000)
    trialLo := (3826215383 / 10000000000)
    trialHi := (8270522781 / 10000000000)
  }
  aBox := ((14924051 / 25000000), (2992005947 / 5000000000))
  bBox := ((912451879 / 1000000000), (182820709 / 200000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (19537303 / 640000000)
  costHi := (9884981 / 320000000)
  pair12 := {
    gainLo := (136700217 / 100000000)
    gainHi := (136730121 / 100000000)
    shiftedGain := (1367301209 / 1000000000)
    lowerLo := (7149318551 / 10000000000)
    lowerHi := (1789889409 / 2500000000)
    upperLo := (3376900551 / 2500000000)
    upperHi := (13523259089 / 10000000000)
    trialLo := (7159557633 / 10000000000)
    trialHi := (13507602207 / 10000000000)
  }
  pair23 := {
    gainLo := (14513767 / 12500000)
    gainHi := (116143381 / 100000000)
    shiftedGain := (1161433809 / 1000000000)
    lowerLo := (1904526133 / 5000000000)
    lowerHi := (3817600177 / 10000000000)
    upperLo := (82798047 / 100000000)
    upperHi := (8289014829 / 10000000000)
    trialLo := (1908800087 / 5000000000)
    trialHi := (8279804703 / 10000000000)
  }
  aBox := ((1191086841 / 2000000000), (2984810879 / 5000000000))
  bBox := ((2285258473 / 2500000000), (2289334371 / 2500000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (9884981 / 320000000)
  costHi := (20002621 / 640000000)
  pair12 := {
    gainLo := (34167611 / 25000000)
    gainHi := (6835011 / 5000000)
    shiftedGain := (1367002199 / 1000000000)
    lowerLo := (7139166943 / 10000000000)
    lowerHi := (357465979 / 500000000)
    upperLo := (13523257517 / 10000000000)
    upperHi := (13538809053 / 10000000000)
    trialLo := (7149319577 / 10000000000)
    trialHi := (169040719 / 125000000)
  }
  pair23 := {
    gainLo := (58038521 / 50000000)
    gainHi := (116110139 / 100000000)
    shiftedGain := (1161101389 / 1000000000)
    lowerLo := (475071459 / 1250000000)
    lowerHi := (3809053039 / 10000000000)
    upperLo := (2072253499 / 2500000000)
    upperHi := (82981531 / 100000000)
    trialLo := (952263259 / 2500000000)
    trialHi := (8289013999 / 10000000000)
  }
  aBox := ((5941444589 / 10000000000), (119108711 / 200000000))
  bBox := ((4578667969 / 5000000000), (229335851 / 250000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (20002621 / 640000000)
  costHi := (252941 / 8000000)
  pair12 := {
    gainLo := (136640799 / 100000000)
    gainHi := (136670447 / 100000000)
    shiftedGain := (1366704469 / 1000000000)
    lowerLo := (7129100733 / 10000000000)
    lowerHi := (7139167967 / 10000000000)
    upperLo := (2707761497 / 2000000000)
    upperHi := (13554254671 / 10000000000)
    trialLo := (1784791991 / 2500000000)
    trialHi := (211543867 / 156250000)
  }
  pair23 := {
    gainLo := (58022047 / 50000000)
    gainHi := (23215409 / 20000000)
    shiftedGain := (1160770449 / 1000000000)
    lowerLo := (1896078187 / 5000000000)
    lowerHi := (1900286221 / 5000000000)
    upperLo := (829815227 / 1000000000)
    upperHi := (519201353 / 625000000)
    trialLo := (3800572439 / 10000000000)
    trialHi := (8298152273 / 10000000000)
  }
  aBox := ((5927645647 / 10000000000), (5941445921 / 10000000000))
  bBox := ((9173432507 / 10000000000), (4594665543 / 5000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (252941 / 8000000)
  costHi := (20467939 / 640000000)
  pair12 := {
    gainLo := (136611279 / 100000000)
    gainHi := (68320401 / 50000000)
    shiftedGain := (1366408019 / 1000000000)
    lowerLo := (7119117887 / 10000000000)
    lowerHi := (7129101753 / 10000000000)
    upperLo := (13554253107 / 10000000000)
    upperHi := (13569598473 / 10000000000)
    trialLo := (28516407 / 40000000)
    trialHi := (1355425311 / 1000000000)
  }
  pair23 := {
    gainLo := (11601129 / 10000000)
    gainHi := (116044097 / 100000000)
    shiftedGain := (1160440969 / 1000000000)
    lowerLo := (75676103 / 200000000)
    lowerHi := (1896078571 / 5000000000)
    upperLo := (8307220821 / 10000000000)
    upperHi := (8316221749 / 10000000000)
    trialLo := (3792157139 / 10000000000)
    trialHi := (1038402603 / 1250000000)
  }
  aBox := ((2957015553 / 5000000000), (5927646967 / 10000000000))
  bBox := ((1837865913 / 2000000000), (9205035057 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (20467939 / 640000000)
  costHi := (10350299 / 320000000)
  pair12 := {
    gainLo := (68290941 / 50000000)
    gainHi := (68305641 / 50000000)
    shiftedGain := (1366112819 / 1000000000)
    lowerLo := (7109216747 / 10000000000)
    lowerHi := (3559559451 / 5000000000)
    upperLo := (13569596913 / 10000000000)
    upperHi := (6792421217 / 5000000000)
    trialLo := (7119118899 / 10000000000)
    trialHi := (3392399229 / 2500000000)
  }
  pair23 := {
    gainLo := (115978627 / 100000000)
    gainHi := (116011293 / 100000000)
    shiftedGain := (1160112929 / 1000000000)
    lowerLo := (3775516549 / 10000000000)
    lowerHi := (756761183 / 2000000000)
    upperLo := (2079055231 / 2500000000)
    upperHi := (333006197 / 400000000)
    trialLo := (472975739 / 1250000000)
    trialHi := (8316220927 / 10000000000)
  }
  aBox := ((5900594981 / 10000000000), (2957016207 / 5000000000))
  bBox := ((2301258387 / 2500000000), (9220552101 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (10350299 / 320000000)
  costHi := (20933257 / 640000000)
  pair12 := {
    gainLo := (136552607 / 100000000)
    gainHi := (27316377 / 20000000)
    shiftedGain := (1365818849 / 1000000000)
    lowerLo := (3549698011 / 5000000000)
    lowerHi := (3554608879 / 5000000000)
    upperLo := (13584840877 / 10000000000)
    upperHi := (679999399 / 500000000)
    trialLo := (1421843551 / 2000000000)
    trialHi := (169810511 / 125000000)
  }
  pair23 := {
    gainLo := (14493263 / 12500000)
    gainHi := (11597863 / 10000000)
    shiftedGain := (1159786299 / 1000000000)
    lowerLo := (3767289649 / 10000000000)
    lowerHi := (29496229 / 78125000)
    upperLo := (8325154103 / 10000000000)
    upperHi := (8334022131 / 10000000000)
    trialLo := (3775517309 / 10000000000)
    trialHi := (4162577053 / 5000000000)
  }
  aBox := ((1471833049 / 2500000000), (2950298139 / 5000000000))
  bBox := ((9220550603 / 10000000000), (2308971839 / 2500000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (20933257 / 640000000)
  costHi := (5291479 / 160000000)
  pair12 := {
    gainLo := (34130863 / 25000000)
    gainHi := (13655261 / 10000000)
    shiftedGain := (1365526099 / 1000000000)
    lowerLo := (7089654117 / 10000000000)
    lowerHi := (7099397029 / 10000000000)
    upperLo := (6799993213 / 5000000000)
    upperHi := (6807518513 / 5000000000)
    trialLo := (3549698513 / 5000000000)
    trialHi := (13599986429 / 10000000000)
  }
  pair23 := {
    gainLo := (57956859 / 50000000)
    gainHi := (115946107 / 100000000)
    shiftedGain := (1159461069 / 1000000000)
    lowerLo := (1879561523 / 5000000000)
    lowerHi := (376729041 / 1000000000)
    upperLo := (130219083 / 156250000)
    upperHi := (1668564969 / 2000000000)
    trialLo := (3767290407 / 10000000000)
    trialHi := (1666804263 / 2000000000)
  }
  aBox := ((5874237267 / 10000000000), (5887333481 / 10000000000))
  bBox := ((9235885869 / 10000000000), (9251046467 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (5291479 / 160000000)
  costHi := (855943 / 25600000)
  pair12 := {
    gainLo := (27298883 / 20000000)
    gainHi := (27304691 / 20000000)
    shiftedGain := (1365234549 / 1000000000)
    lowerLo := (1415997893 / 2000000000)
    lowerHi := (88620689 / 125000000)
    upperLo := (3403758869 / 2500000000)
    upperHi := (13629991457 / 10000000000)
    trialLo := (7089655117 / 10000000000)
    trialHi := (13615035479 / 10000000000)
  }
  pair23 := {
    gainLo := (115881469 / 100000000)
    gainHi := (115913721 / 100000000)
    shiftedGain := (1159137209 / 1000000000)
    lowerLo := (375101611 / 1000000000)
    lowerHi := (939780951 / 2500000000)
    upperLo := (2085706007 / 2500000000)
    upperHi := (8351563707 / 10000000000)
    trialLo := (3759123801 / 10000000000)
    trialHi := (8342824031 / 10000000000)
  }
  aBox := ((2930652789 / 5000000000), (2937119271 / 5000000000))
  bBox := ((72273789 / 78125000), (1853206823 / 2000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (855943 / 25600000)
  costHi := (10815617 / 320000000)
  pair12 := {
    gainLo := (68232747 / 50000000)
    gainHi := (68247209 / 50000000)
    shiftedGain := (1364944179 / 1000000000)
    lowerLo := (7070400531 / 10000000000)
    lowerHi := (110624851 / 156250000)
    upperLo := (13629989911 / 10000000000)
    upperHi := (13644853131 / 10000000000)
    trialLo := (7079990461 / 10000000000)
    trialHi := (6814994957 / 5000000000)
  }
  pair23 := {
    gainLo := (115849353 / 100000000)
    gainHi := (452662 / 390625)
    shiftedGain := (1158814719 / 1000000000)
    lowerLo := (3742967227 / 10000000000)
    lowerHi := (1875508433 / 5000000000)
    upperLo := (2087890723 / 2500000000)
    upperHi := (8360240423 / 10000000000)
    trialLo := (3751016863 / 10000000000)
    trialHi := (1670312579 / 2000000000)
  }
  aBox := ((2924265939 / 5000000000), (2930653421 / 5000000000))
  bBox := ((185320653 / 200000000), (9280855747 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (10815617 / 320000000)
  costHi := (21863893 / 640000000)
  pair12 := {
    gainLo := (136436689 / 100000000)
    gainHi := (136465497 / 100000000)
    shiftedGain := (1364654969 / 1000000000)
    lowerLo := (7060886469 / 10000000000)
    lowerHi := (7070401527 / 10000000000)
    upperLo := (3411212897 / 2500000000)
    upperHi := (13659622851 / 10000000000)
    trialLo := (1767600381 / 2500000000)
    trialHi := (13644851591 / 10000000000)
  }
  pair23 := {
    gainLo := (115817369 / 100000000)
    gainHi := (28962339 / 25000000)
    shiftedGain := (1158493559 / 1000000000)
    lowerLo := (746995111 / 2000000000)
    lowerHi := (3742967981 / 10000000000)
    upperLo := (8360239611 / 10000000000)
    upperHi := (8368855867 / 10000000000)
    trialLo := (1871483989 / 5000000000)
    trialHi := (4180119807 / 5000000000)
  }
  aBox := ((5835912163 / 10000000000), (5848533131 / 10000000000))
  bBox := ((2320213573 / 2500000000), (9295515393 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (21863893 / 640000000)
  costHi := (2762069 / 80000000)
  pair12 := {
    gainLo := (34101999 / 25000000)
    gainHi := (34109173 / 25000000)
    shiftedGain := (1364366919 / 1000000000)
    lowerLo := (440715321 / 625000000)
    lowerHi := (7060887461 / 10000000000)
    upperLo := (213431583 / 156250000)
    upperHi := (1709287931 / 1250000000)
    trialLo := (3530443729 / 5000000000)
    trialHi := (2731924263 / 2000000000)
  }
  pair23 := {
    gainLo := (23157103 / 20000000)
    gainHi := (28954343 / 25000000)
    shiftedGain := (1158173719 / 1000000000)
    lowerLo := (3727040021 / 10000000000)
    lowerHi := (1867488153 / 5000000000)
    upperLo := (8368855057 / 10000000000)
    upperHi := (8377411163 / 10000000000)
    trialLo := (3734976303 / 10000000000)
    trialHi := (418442753 / 500000000)
  }
  aBox := ((232937663 / 400000000), (5835913407 / 10000000000))
  bBox := ((2323878487 / 2500000000), (145469033 / 156250000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (2762069 / 80000000)
  costHi := (22329211 / 640000000)
  pair12 := {
    gainLo := (27275883 / 20000000)
    gainHi := (136407999 / 100000000)
    shiftedGain := (1364079989 / 1000000000)
    lowerLo := (1408415147 / 2000000000)
    lowerHi := (1762861531 / 2500000000)
    upperLo := (1709287739 / 1250000000)
    upperHi := (3422223919 / 2500000000)
    trialLo := (7051446121 / 10000000000)
    trialHi := (2734860383 / 2000000000)
  }
  pair23 := {
    gainLo := (11575379 / 10000000)
    gainHi := (57892759 / 50000000)
    shiftedGain := (1157855179 / 1000000000)
    lowerLo := (3719159817 / 10000000000)
    lowerHi := (372704077 / 1000000000)
    upperLo := (1675482071 / 2000000000)
    upperHi := (8385907149 / 10000000000)
    trialLo := (3727040767 / 10000000000)
    trialHi := (4188705179 / 5000000000)
  }
  aBox := ((290555823 / 500000000), (5823442809 / 10000000000))
  bBox := ((9310016677 / 10000000000), (291386487 / 312500000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (22329211 / 640000000)
  costHi := (2256187 / 64000000)
  pair12 := {
    gainLo := (27270189 / 20000000)
    gainHi := (68189709 / 50000000)
    shiftedGain := (1363794179 / 1000000000)
    lowerLo := (7032777163 / 10000000000)
    lowerHi := (88025959 / 125000000)
    upperLo := (13688894143 / 10000000000)
    upperHi := (13703400783 / 10000000000)
    trialLo := (7042076717 / 10000000000)
    trialHi := (6844447073 / 5000000000)
  }
  pair23 := {
    gainLo := (7232637 / 6250000)
    gainHi := (115753793 / 100000000)
    shiftedGain := (1157537929 / 1000000000)
    lowerLo := (3711333903 / 10000000000)
    lowerHi := (929790141 / 2500000000)
    upperLo := (8385906343 / 10000000000)
    upperHi := (1678868983 / 2000000000)
    trialLo := (3719160561 / 10000000000)
    trialHi := (4192953173 / 5000000000)
  }
  aBox := ((362433307 / 625000000), (1162223537 / 2000000000))
  bBox := ((4662183079 / 5000000000), (9338567813 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (2256187 / 64000000)
  costHi := (22794529 / 640000000)
  pair12 := {
    gainLo := (136322583 / 100000000)
    gainHi := (34087737 / 25000000)
    shiftedGain := (1363509479 / 1000000000)
    lowerLo := (1404709537 / 2000000000)
    lowerHi := (219774317 / 312500000)
    upperLo := (13703399253 / 10000000000)
    upperHi := (13717821011 / 10000000000)
    trialLo := (7032778141 / 10000000000)
    trialHi := (1712924907 / 1250000000)
  }
  pair23 := {
    gainLo := (115690719 / 100000000)
    gainHi := (23144439 / 20000000)
    shiftedGain := (1157221949 / 1000000000)
    lowerLo := (3703561259 / 10000000000)
    lowerHi := (463916831 / 1250000000)
    upperLo := (524646507 / 625000000)
    upperHi := (4201362767 / 5000000000)
    trialLo := (742266929 / 2000000000)
    trialHi := (1678868823 / 2000000000)
  }
  aBox := ((2893443387 / 5000000000), (362433383 / 625000000))
  bBox := ((2334641599 / 2500000000), (9352623119 / 10000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (22794529 / 640000000)
  costHi := (5756797 / 160000000)
  pair12 := {
    gainLo := (136294329 / 100000000)
    gainHi := (68161293 / 50000000)
    shiftedGain := (1363225859 / 1000000000)
    lowerLo := (876798321 / 1250000000)
    lowerHi := (7023548663 / 10000000000)
    upperLo := (3429454871 / 2500000000)
    upperHi := (6866078527 / 5000000000)
    trialLo := (351177433 / 500000000)
    trialHi := (13717819487 / 10000000000)
  }
  pair23 := {
    gainLo := (115659369 / 100000000)
    gainHi := (57845361 / 50000000)
    shiftedGain := (1156907219 / 1000000000)
    lowerLo := (1847920439 / 5000000000)
    lowerHi := (1851781001 / 5000000000)
    upperLo := (8402724733 / 10000000000)
    upperHi := (420552503 / 500000000)
    trialLo := (3703561999 / 10000000000)
    trialHi := (65646287 / 78125000)
  }
  aBox := ((2887487321 / 5000000000), (5786887981 / 10000000000))
  bBox := ((9352621711 / 10000000000), (9366536969 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (5756797 / 160000000)
  costHi := (23259847 / 640000000)
  pair12 := {
    gainLo := (6813309 / 5000000)
    gainHi := (34073583 / 25000000)
    shiftedGain := (1362943319 / 1000000000)
    lowerLo := (7005292127 / 10000000000)
    lowerHi := (3507193771 / 5000000000)
    upperLo := (1373215553 / 1000000000)
    upperHi := (13746411109 / 10000000000)
    trialLo := (7014387539 / 10000000000)
    trialHi := (13732155533 / 10000000000)
  }
  pair23 := {
    gainLo := (115628141 / 100000000)
    gainHi := (28914843 / 25000000)
    shiftedGain := (1156593719 / 1000000000)
    lowerLo := (3688172017 / 10000000000)
    lowerHi := (3695841619 / 10000000000)
    upperLo := (4205524631 / 5000000000)
    upperHi := (8419319269 / 10000000000)
    trialLo := (230990101 / 625000000)
    trialHi := (1682209853 / 2000000000)
  }
  aBox := ((2881596421 / 5000000000), (5774975839 / 10000000000))
  bBox := ((936653557 / 1000000000), (4690156583 / 5000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (23259847 / 640000000)
  costHi := (11746253 / 320000000)
  pair12 := {
    gainLo := (17029767 / 12500000)
    gainHi := (136266183 / 100000000)
    shiftedGain := (1362661829 / 1000000000)
    lowerLo := (6996263669 / 10000000000)
    lowerHi := (3502646549 / 5000000000)
    upperLo := (3436602397 / 2500000000)
    upperHi := (1376058383 / 1000000000)
    trialLo := (1401058619 / 2000000000)
    trialHi := (13746409591 / 10000000000)
  }
  pair23 := {
    gainLo := (115597033 / 100000000)
    gainHi := (7226759 / 6250000)
    shiftedGain := (1156281439 / 1000000000)
    lowerLo := (3680553701 / 10000000000)
    lowerHi := (922043189 / 2500000000)
    upperLo := (1052414809 / 1250000000)
    upperHi := (8427534183 / 10000000000)
    trialLo := (3688172753 / 10000000000)
    trialHi := (336772739 / 400000000)
  }
  aBox := ((718942279 / 1250000000), (360199627 / 625000000))
  bBox := ((375212471 / 400000000), (9393954917 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (11746253 / 320000000)
  costHi := (4745033 / 128000000)
  pair12 := {
    gainLo := (27242039 / 20000000)
    gainHi := (136238139 / 100000000)
    shiftedGain := (1362381389 / 1000000000)
    lowerLo := (3493649937 / 5000000000)
    lowerHi := (1749066159 / 2500000000)
    upperLo := (1720072789 / 1250000000)
    upperHi := (13774676867 / 10000000000)
    trialLo := (6996264633 / 10000000000)
    trialHi := (2752116463 / 2000000000)
  }
  pair23 := {
    gainLo := (28891511 / 25000000)
    gainHi := (28899259 / 25000000)
    shiftedGain := (1155970359 / 1000000000)
    lowerLo := (3672985213 / 10000000000)
    lowerHi := (3680554437 / 10000000000)
    upperLo := (8427533389 / 10000000000)
    upperHi := (8435695549 / 10000000000)
    trialLo := (1840277217 / 5000000000)
    trialHi := (526720837 / 625000000)
  }
  aBox := ((1148001517 / 2000000000), (5751539413 / 10000000000))
  bBox := ((1878790707 / 2000000000), (1881493109 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (4745033 / 128000000)
  costHi := (374341 / 10000000)
  pair12 := {
    gainLo := (34045589 / 25000000)
    gainHi := (68105099 / 50000000)
    shiftedGain := (1362101979 / 1000000000)
    lowerLo := (1395679953 / 2000000000)
    lowerHi := (3493650419 / 5000000000)
    upperLo := (1721834419 / 1250000000)
    upperHi := (2757738269 / 2000000000)
    trialLo := (1397460167 / 2000000000)
    trialHi := (2754935071 / 2000000000)
  }
  pair23 := {
    gainLo := (115535173 / 100000000)
    gainHi := (115566047 / 100000000)
    shiftedGain := (1155660469 / 1000000000)
    lowerLo := (73309317 / 200000000)
    lowerHi := (3672985947 / 10000000000)
    upperLo := (8435694757 / 10000000000)
    upperHi := (84438041 / 100000000)
    trialLo := (459123243 / 1250000000)
    trialHi := (210892369 / 250000000)
  }
  aBox := ((179018687 / 312500000), (2870004379 / 5000000000))
  bBox := ((9407464171 / 10000000000), (942084803 / 1000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (374341 / 10000000)
  costHi := (24190483 / 640000000)
  pair12 := {
    gainLo := (136154617 / 100000000)
    gainHi := (136182359 / 100000000)
    shiftedGain := (1361823589 / 1000000000)
    lowerLo := (3484781031 / 5000000000)
    lowerHi := (279136029 / 400000000)
    upperLo := (13788689833 / 10000000000)
    upperHi := (13802628873 / 10000000000)
    trialLo := (3489200361 / 5000000000)
    trialHi := (3447172459 / 2500000000)
  }
  pair23 := {
    gainLo := (115504417 / 100000000)
    gainHi := (14441897 / 12500000)
    shiftedGain := (1155351759 / 1000000000)
    lowerLo := (731598887 / 2000000000)
    lowerHi := (1832733291 / 5000000000)
    upperLo := (844380331 / 1000000000)
    upperHi := (8451861081 / 10000000000)
    trialLo := (3665466579 / 10000000000)
    trialHi := (8443803313 / 10000000000)
  }
  aBox := ((2858653019 / 5000000000), (5728599149 / 10000000000))
  bBox := ((9420846663 / 10000000000), (9434105927 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (18606667 / 640000000) (24190483 / 640000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells03
