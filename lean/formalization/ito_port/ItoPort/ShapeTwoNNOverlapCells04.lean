import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells04
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (24190483 / 640000000)
  costHi := (12211571 / 320000000)
  pair12 := {
    gainLo := (68063489 / 50000000)
    gainHi := (6807731 / 5000000)
    shiftedGain := (1361546199 / 1000000000)
    lowerLo := (6960786143 / 10000000000)
    lowerHi := (6969563019 / 10000000000)
    upperLo := (3450656841 / 2500000000)
    upperHi := (13816490039 / 10000000000)
    trialLo := (871195377 / 1250000000)
    trialHi := (13802627367 / 10000000000)
  }
  pair23 := {
    gainLo := (7217111 / 6250000)
    gainHi := (5775221 / 5000000)
    shiftedGain := (1155044199 / 1000000000)
    lowerLo := (3650570533 / 10000000000)
    lowerHi := (731599033 / 2000000000)
    upperLo := (4225930147 / 5000000000)
    upperHi := (8459866937 / 10000000000)
    trialLo := (1828997581 / 5000000000)
    trialHi := (8451860297 / 10000000000)
  }
  aBox := ((5706129423 / 10000000000), (1143461439 / 2000000000))
  bBox := ((1179263071 / 1250000000), (2361810389 / 2500000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (12211571 / 320000000)
  costHi := (24655801 / 640000000)
  pair12 := {
    gainLo := (136099437 / 100000000)
    gainHi := (136126981 / 100000000)
    shiftedGain := (1361269809 / 1000000000)
    lowerLo := (6952070763 / 10000000000)
    lowerHi := (6960787097 / 10000000000)
    upperLo := (13816488533 / 10000000000)
    upperHi := (691513821 / 500000000)
    trialLo := (3480393547 / 5000000000)
    trialHi := (1727061067 / 1250000000)
  }
  pair23 := {
    gainLo := (7215203 / 6250000)
    gainHi := (115473779 / 100000000)
    shiftedGain := (1154737789 / 1000000000)
    lowerLo := (1821596619 / 5000000000)
    lowerHi := (1825285631 / 5000000000)
    upperLo := (8459866151 / 10000000000)
    upperHi := (4233911311 / 5000000000)
    trialLo := (3650571259 / 10000000000)
    trialHi := (4229933077 / 5000000000)
  }
  aBox := ((2847532571 / 5000000000), (5706130573 / 10000000000))
  bBox := ((2361810051 / 2500000000), (4730129023 / 5000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (24655801 / 640000000)
  costHi := (1244423 / 32000000)
  pair12 := {
    gainLo := (136071993 / 100000000)
    gainHi := (1701243 / 1250000)
    shiftedGain := (1360994399 / 1000000000)
    lowerLo := (867926877 / 1250000000)
    lowerHi := (3476035857 / 5000000000)
    upperLo := (13830274917 / 10000000000)
    upperHi := (6921994537 / 5000000000)
    trialLo := (6952071711 / 10000000000)
    trialHi := (345756873 / 250000000)
  }
  pair23 := {
    gainLo := (3606651 / 3125000)
    gainHi := (115443251 / 100000000)
    shiftedGain := (1154432509 / 1000000000)
    lowerLo := (3635861893 / 10000000000)
    lowerHi := (728638793 / 2000000000)
    upperLo := (8467821839 / 10000000000)
    upperHi := (4237864411 / 5000000000)
    trialLo := (1821596981 / 5000000000)
    trialHi := (4233910921 / 5000000000)
  }
  aBox := ((1421027667 / 2500000000), (1423766571 / 2500000000))
  bBox := ((9460256701 / 10000000000), (1894631597 / 2000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (1244423 / 32000000)
  costHi := (25121119 / 640000000)
  pair12 := {
    gainLo := (27208929 / 20000000)
    gainHi := (34017999 / 25000000)
    shiftedGain := (1360719959 / 1000000000)
    lowerLo := (866852251 / 1250000000)
    lowerHi := (1735853991 / 2500000000)
    upperLo := (13843987573 / 10000000000)
    upperHi := (6928814521 / 5000000000)
    trialLo := (6943415961 / 10000000000)
    trialHi := (1730498447 / 1250000000)
  }
  pair23 := {
    gainLo := (57691263 / 50000000)
    gainHi := (23082567 / 20000000)
    shiftedGain := (1154128349 / 1000000000)
    lowerLo := (28348247 / 78125000)
    lowerHi := (1817931309 / 5000000000)
    upperLo := (211893201 / 250000000)
    upperHi := (4241793233 / 5000000000)
    trialLo := (727172523 / 2000000000)
    trialHi := (8475728043 / 10000000000)
  }
  aBox := ((5673263373 / 10000000000), (5684111803 / 10000000000))
  bBox := ((1184144581 / 1250000000), (9485944101 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (25121119 / 640000000)
  costHi := (12676889 / 320000000)
  pair12 := {
    gainLo := (136017391 / 100000000)
    gainHi := (17005581 / 12500000)
    shiftedGain := (1360446479 / 1000000000)
    lowerLo := (138525571 / 200000000)
    lowerHi := (6934818953 / 10000000000)
    upperLo := (1732203443 / 1250000000)
    upperHi := (3467799463 / 2500000000)
    trialLo := (138696379 / 200000000)
    trialHi := (13857627547 / 10000000000)
  }
  pair23 := {
    gainLo := (115352329 / 100000000)
    gainHi := (115382529 / 100000000)
    shiftedGain := (1153825289 / 1000000000)
    lowerLo := (144853351 / 400000000)
    lowerHi := (3628576339 / 10000000000)
    upperLo := (4241792843 / 5000000000)
    upperHi := (1698279243 / 2000000000)
    trialLo := (226786021 / 625000000)
    trialHi := (8483585689 / 10000000000)
  }
  aBox := ((5662520713 / 10000000000), (5673264501 / 10000000000))
  bBox := ((9485942771 / 10000000000), (4749309517 / 5000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (12676889 / 320000000)
  costHi := (25586437 / 640000000)
  pair12 := {
    gainLo := (135990231 / 100000000)
    gainHi := (68008697 / 50000000)
    shiftedGain := (1360173939 / 1000000000)
    lowerLo := (6917796091 / 10000000000)
    lowerHi := (6926279491 / 10000000000)
    upperLo := (13871196357 / 10000000000)
    upperHi := (6942348009 / 5000000000)
    trialLo := (108223117 / 156250000)
    trialHi := (346779909 / 250000000)
  }
  pair23 := {
    gainLo := (180191 / 156250)
    gainHi := (28838083 / 25000000)
    shiftedGain := (1153523319 / 1000000000)
    lowerLo := (3614135747 / 10000000000)
    lowerHi := (113166703 / 312500000)
    upperLo := (8491395437 / 10000000000)
    upperHi := (8499158719 / 10000000000)
    trialLo := (3621334493 / 10000000000)
    trialHi := (106142443 / 125000000)
  }
  aBox := ((5651880593 / 10000000000), (2831260917 / 5000000000))
  bBox := ((949861771 / 1000000000), (2377796227 / 2500000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (25586437 / 640000000)
  costHi := (3227387 / 80000000)
  pair12 := {
    gainLo := (135963163 / 100000000)
    gainHi := (67995117 / 50000000)
    shiftedGain := (1359902339 / 1000000000)
    lowerLo := (3454684737 / 5000000000)
    lowerHi := (691779703 / 1000000000)
    upperLo := (555387781 / 400000000)
    upperHi := (13898125037 / 10000000000)
    trialLo := (6917797027 / 10000000000)
    trialHi := (13559272 / 9765625)
  }
  pair23 := {
    gainLo := (57646129 / 50000000)
    gainHi := (115322243 / 100000000)
    shiftedGain := (1153222429 / 1000000000)
    lowerLo := (1803490461 / 5000000000)
    lowerHi := (3614136467 / 10000000000)
    upperLo := (8499157943 / 10000000000)
    upperHi := (8506874619 / 10000000000)
    trialLo := (225883529 / 625000000)
    trialHi := (4249578973 / 5000000000)
  }
  aBox := ((5641340619 / 10000000000), (1412970427 / 2500000000))
  bBox := ((9511183591 / 10000000000), (1190455527 / 1250000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (3227387 / 80000000)
  costHi := (5210351 / 128000000)
  pair12 := {
    gainLo := (67968093 / 50000000)
    gainHi := (67981583 / 50000000)
    shiftedGain := (1359631659 / 1000000000)
    lowerLo := (3450498933 / 5000000000)
    lowerHi := (690937041 / 1000000000)
    upperLo := (13898123547 / 10000000000)
    upperHi := (6955742947 / 5000000000)
    trialLo := (6909370407 / 10000000000)
    trialHi := (277962471 / 200000000)
  }
  pair23 := {
    gainLo := (115262381 / 100000000)
    gainHi := (115292261 / 100000000)
    shiftedGain := (1152922609 / 1000000000)
    lowerLo := (1799934229 / 5000000000)
    lowerHi := (90174541 / 250000000)
    upperLo := (1701374769 / 2000000000)
    upperHi := (10643181 / 12500000)
    trialLo := (3606981637 / 10000000000)
    trialHi := (1063359231 / 1250000000)
  }
  aBox := ((5630898469 / 10000000000), (176291929 / 312500000))
  bBox := ((4761821453 / 5000000000), (9535999377 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (5210351 / 128000000)
  costHi := (13142207 / 320000000)
  pair12 := {
    gainLo := (1359093 / 1000000)
    gainHi := (135936189 / 100000000)
    shiftedGain := (1359361889 / 1000000000)
    lowerLo := (6892680757 / 10000000000)
    lowerHi := (3450499399 / 5000000000)
    upperLo := (6955742203 / 5000000000)
    upperHi := (13924779067 / 10000000000)
    trialLo := (1380199759 / 2000000000)
    trialHi := (13911484409 / 10000000000)
  }
  pair23 := {
    gainLo := (3601019 / 3125000)
    gainHi := (7203899 / 6250000)
    shiftedGain := (1152623839 / 1000000000)
    lowerLo := (898199441 / 2500000000)
    lowerHi := (1799934587 / 5000000000)
    upperLo := (2128636007 / 2500000000)
    upperHi := (8522169883 / 10000000000)
    trialLo := (3599869171 / 10000000000)
    trialHi := (8514544031 / 10000000000)
  }
  aBox := ((1124110451 / 2000000000), (5630899571 / 10000000000))
  bBox := ((9535998073 / 10000000000), (954825231 / 1000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (13142207 / 320000000)
  costHi := (26517073 / 640000000)
  pair12 := {
    gainLo := (135882503 / 100000000)
    gainHi := (135909303 / 100000000)
    shiftedGain := (1359093029 / 1000000000)
    lowerLo := (688441703 / 1000000000)
    lowerHi := (3446340843 / 5000000000)
    upperLo := (6962388791 / 5000000000)
    upperHi := (3484501503 / 2500000000)
    trialLo := (6892681683 / 10000000000)
    trialHi := (2784955517 / 2000000000)
  }
  pair23 := {
    gainLo := (115202939 / 100000000)
    gainHi := (115232611 / 100000000)
    shiftedGain := (1152326109 / 1000000000)
    lowerLo := (3585768493 / 10000000000)
    lowerHi := (1796399239 / 5000000000)
    upperLo := (8522169113 / 10000000000)
    upperHi := (8529750223 / 10000000000)
    trialLo := (143711939 / 400000000)
    trialHi := (2130542279 / 2500000000)
  }
  aBox := ((1122059993 / 2000000000), (112411067 / 200000000))
  bBox := ((9548251013 / 10000000000), (956040509 / 1000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (26517073 / 640000000)
  costHi := (6687433 / 160000000)
  pair12 := {
    gainLo := (67927897 / 50000000)
    gainHi := (67941253 / 50000000)
    shiftedGain := (1358825059 / 1000000000)
    lowerLo := (3438102947 / 5000000000)
    lowerHi := (6884417957 / 10000000000)
    upperLo := (13938004529 / 10000000000)
    upperHi := (3487791919 / 2500000000)
    trialLo := (3442208977 / 5000000000)
    trialHi := (3484501133 / 2500000000)
  }
  pair23 := {
    gainLo := (115173371 / 100000000)
    gainHi := (57601471 / 50000000)
    shiftedGain := (1152029419 / 1000000000)
    lowerLo := (3578779597 / 10000000000)
    lowerHi := (1792884603 / 5000000000)
    upperLo := (1705949891 / 2000000000)
    upperHi := (8537286933 / 10000000000)
    trialLo := (3585769203 / 10000000000)
    trialHi := (4264874729 / 5000000000)
  }
  aBox := ((700017411 / 1250000000), (2805150527 / 5000000000))
  bBox := ((9560403799 / 10000000000), (9572460159 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (6687433 / 160000000)
  costHi := (26982391 / 640000000)
  pair12 := {
    gainLo := (33957293 / 25000000)
    gainHi := (135855797 / 100000000)
    shiftedGain := (1358557969 / 1000000000)
    lowerLo := (3434023283 / 5000000000)
    lowerHi := (6876206817 / 10000000000)
    upperLo := (3487791549 / 2500000000)
    upperHi := (2792852999 / 2000000000)
    trialLo := (3438103407 / 5000000000)
    trialHi := (13951166199 / 10000000000)
  }
  pair23 := {
    gainLo := (3598247 / 3125000)
    gainHi := (57586687 / 50000000)
    shiftedGain := (1151733739 / 1000000000)
    lowerLo := (892957687 / 2500000000)
    lowerHi := (894695077 / 2500000000)
    upperLo := (4268643083 / 5000000000)
    upperHi := (170895607 / 200000000)
    trialLo := (715756061 / 2000000000)
    trialHi := (8537286169 / 10000000000)
  }
  aBox := ((2795034257 / 5000000000), (5600140371 / 10000000000))
  bBox := ((4786229437 / 5000000000), (4792209629 / 5000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (26982391 / 640000000)
  costHi := (544301 / 12800000)
  pair12 := {
    gainLo := (33950659 / 25000000)
    gainHi := (5433167 / 4000000)
    shiftedGain := (1358291749 / 1000000000)
    lowerLo := (6859938279 / 10000000000)
    lowerHi := (6868047487 / 10000000000)
    upperLo := (13964263517 / 10000000000)
    upperHi := (13977298893 / 10000000000)
    trialLo := (1717011871 / 2500000000)
    trialHi := (87276647 / 62500000)
  }
  pair23 := {
    gainLo := (14389317 / 12500000)
    gainHi := (115143907 / 100000000)
    shiftedGain := (1151439069 / 1000000000)
    lowerLo := (55701893 / 156250000)
    lowerHi := (3571831457 / 10000000000)
    upperLo := (1708955917 / 2000000000)
    upperHi := (8552231313 / 10000000000)
    trialLo := (1785915727 / 5000000000)
    trialHi := (2136194897 / 2500000000)
  }
  aBox := ((5580085629 / 10000000000), (698758699 / 1250000000))
  bBox := ((9584417979 / 10000000000), (19192569 / 20000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (544301 / 12800000)
  costHi := (27447709 / 640000000)
  pair12 := {
    gainLo := (67888093 / 50000000)
    gainHi := (135802639 / 100000000)
    shiftedGain := (1358026389 / 1000000000)
    lowerLo := (6851880581 / 10000000000)
    lowerHi := (3429969599 / 5000000000)
    upperLo := (13977297417 / 10000000000)
    upperHi := (13990269793 / 10000000000)
    trialLo := (1371987839 / 2000000000)
    trialHi := (698864871 / 500000000)
  }
  pair23 := {
    gainLo := (115085267 / 100000000)
    gainHi := (115114539 / 100000000)
    shiftedGain := (1151145389 / 1000000000)
    lowerLo := (711610099 / 2000000000)
    lowerHi := (178246093 / 500000000)
    upperLo := (171044611 / 200000000)
    upperHi := (8559640143 / 10000000000)
    trialLo := (3564921857 / 10000000000)
    trialHi := (8552230553 / 10000000000)
  }
  aBox := ((1392547301 / 2500000000), (55800867 / 100000000))
  bBox := ((4798141613 / 5000000000), (2402014327 / 2500000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (27447709 / 640000000)
  costHi := (1730023 / 40000000)
  pair12 := {
    gainLo := (6787491 / 5000000)
    gainHi := (135776189 / 100000000)
    shiftedGain := (1357761889 / 1000000000)
    lowerLo := (6843872419 / 10000000000)
    lowerHi := (856485187 / 1250000000)
    upperLo := (87439177 / 62500000)
    upperHi := (1400317909 / 1000000000)
    trialLo := (6851881493 / 10000000000)
    trialHi := (13990268323 / 10000000000)
  }
  pair23 := {
    gainLo := (3595503 / 3125000)
    gainHi := (11508527 / 10000000)
    shiftedGain := (1150852699 / 1000000000)
    lowerLo := (3551218237 / 10000000000)
    lowerHi := (1779025601 / 5000000000)
    upperLo := (4279819691 / 5000000000)
    upperHi := (856700741 / 1000000000)
    trialLo := (3558051199 / 10000000000)
    trialHi := (1711927877 / 2000000000)
  }
  aBox := ((2780188663 / 5000000000), (557019027 / 1000000000))
  bBox := ((240201401 / 250000000), (601233731 / 625000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (1730023 / 40000000)
  costHi := (11118679 / 256000000)
  pair12 := {
    gainLo := (33934167 / 25000000)
    gainHi := (135749823 / 100000000)
    shiftedGain := (1357498229 / 1000000000)
    lowerLo := (1709971657 / 2500000000)
    lowerHi := (1710968333 / 2500000000)
    upperLo := (14003177619 / 10000000000)
    upperHi := (14009611007 / 10000000000)
    trialLo := (6843873329 / 10000000000)
    trialHi := (7001588811 / 5000000000)
  }
  pair23 := {
    gainLo := (115041547 / 100000000)
    gainHi := (115056099 / 100000000)
    shiftedGain := (1150560989 / 1000000000)
    lowerLo := (3547816353 / 10000000000)
    lowerHi := (3551218941 / 10000000000)
    upperLo := (171340133 / 200000000)
    upperHi := (8570675617 / 10000000000)
    trialLo := (1775609469 / 5000000000)
    trialHi := (8567006653 / 10000000000)
  }
  aBox := ((5555502541 / 10000000000), (2780189193 / 5000000000))
  bBox := ((9619738433 / 10000000000), (9625547557 / 10000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (11118679 / 256000000)
  costHi := (27913027 / 640000000)
  pair12 := {
    gainLo := (67861769 / 50000000)
    gainHi := (135736671 / 100000000)
    shiftedGain := (1357366709 / 1000000000)
    lowerLo := (6835913363 / 10000000000)
    lowerHi := (341994377 / 500000000)
    upperLo := (7004804769 / 5000000000)
    upperHi := (2803205437 / 2000000000)
    trialLo := (6839887537 / 10000000000)
    trialHi := (14009609541 / 10000000000)
  }
  pair23 := {
    gainLo := (115027021 / 100000000)
    gainHi := (2300831 / 2000000)
    shiftedGain := (1150415499 / 1000000000)
    lowerLo := (3544423607 / 10000000000)
    lowerHi := (3547817057 / 10000000000)
    upperLo := (4285337429 / 5000000000)
    upperHi := (8574333927 / 10000000000)
    trialLo := (1773908527 / 5000000000)
    trialHi := (8570674861 / 10000000000)
  }
  aBox := ((5550648307 / 10000000000), (2777751799 / 5000000000))
  bBox := ((4812773149 / 5000000000), (4815666707 / 5000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (27913027 / 640000000)
  costHi := (56058713 / 1280000000)
  pair12 := {
    gainLo := (135710427 / 100000000)
    gainHi := (135723541 / 100000000)
    shiftedGain := (1357235409 / 1000000000)
    lowerLo := (6831951663 / 10000000000)
    lowerHi := (6835914273 / 10000000000)
    upperLo := (14016025717 / 10000000000)
    upperHi := (14022429139 / 10000000000)
    trialLo := (683591427 / 1000000000)
    trialHi := (350400643 / 250000000)
  }
  pair23 := {
    gainLo := (2875313 / 2500000)
    gainHi := (7189189 / 6250000)
    shiftedGain := (1150270239 / 1000000000)
    lowerLo := (885260107 / 2500000000)
    lowerHi := (354442431 / 1000000000)
    upperLo := (8574333169 / 10000000000)
    upperHi := (536123867 / 625000000)
    trialLo := (3544424307 / 10000000000)
    trialHi := (2143583293 / 2500000000)
  }
  aBox := ((5545814289 / 10000000000), (2775324681 / 5000000000))
  bBox := ((9631332157 / 10000000000), (1927419527 / 2000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (56058713 / 1280000000)
  costHi := (14072843 / 320000000)
  pair12 := {
    gainLo := (67848669 / 50000000)
    gainHi := (13571043 / 10000000)
    shiftedGain := (1357104299 / 1000000000)
    lowerLo := (426750149 / 625000000)
    lowerHi := (1707988143 / 2500000000)
    upperLo := (1752803459 / 1250000000)
    upperHi := (3507203863 / 2500000000)
    trialLo := (6831952569 / 10000000000)
    trialHi := (560897107 / 400000000)
  }
  pair23 := {
    gainLo := (57499021 / 50000000)
    gainHi := (115012523 / 100000000)
    shiftedGain := (1150125229 / 1000000000)
    lowerLo := (1768833157 / 5000000000)
    lowerHi := (3541041131 / 10000000000)
    upperLo := (1715596223 / 2000000000)
    upperHi := (4290809997 / 5000000000)
    trialLo := (442630141 / 1250000000)
    trialHi := (4288990559 / 5000000000)
  }
  aBox := ((1108200101 / 2000000000), (5545815341 / 10000000000))
  bBox := ((9637096381 / 10000000000), (9642840169 / 10000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (14072843 / 320000000)
  costHi := (56524031 / 1280000000)
  pair12 := {
    gainLo := (33921067 / 25000000)
    gainHi := (135697341 / 100000000)
    shiftedGain := (1356973409 / 1000000000)
    lowerLo := (6824064569 / 10000000000)
    lowerHi := (1707000823 / 2500000000)
    upperLo := (2805762797 / 2000000000)
    upperHi := (7017593817 / 5000000000)
    trialLo := (6828003289 / 10000000000)
    trialHi := (3507203497 / 2500000000)
  }
  pair23 := {
    gainLo := (28745897 / 25000000)
    gainHi := (22999609 / 20000000)
    shiftedGain := (1149980449 / 1000000000)
    lowerLo := (3534301463 / 10000000000)
    lowerHi := (442208377 / 1250000000)
    upperLo := (4290809619 / 5000000000)
    upperHi := (8585248077 / 10000000000)
    trialLo := (3537667013 / 10000000000)
    trialHi := (8581619241 / 10000000000)
  }
  aBox := ((1384051613 / 2500000000), (1108200311 / 2000000000))
  bBox := ((9642838917 / 10000000000), (4824280793 / 5000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (56524031 / 1280000000)
  costHi := (5675669 / 128000000)
  pair12 := {
    gainLo := (135671219 / 100000000)
    gainHi := (135684271 / 100000000)
    shiftedGain := (1356842709 / 1000000000)
    lowerLo := (682013877 / 1000000000)
    lowerHi := (272962619 / 400000000)
    upperLo := (14035186169 / 10000000000)
    upperHi := (14041544759 / 10000000000)
    trialLo := (106626023 / 156250000)
    trialHi := (3508796543 / 2500000000)
  }
  pair23 := {
    gainLo := (114969157 / 100000000)
    gainHi := (114983591 / 100000000)
    shiftedGain := (1149835909 / 1000000000)
    lowerLo := (1765472803 / 5000000000)
    lowerHi := (883575541 / 2500000000)
    upperLo := (8585247321 / 10000000000)
    upperHi := (8588866409 / 10000000000)
    trialLo := (3534302161 / 10000000000)
    trialHi := (2146311831 / 2500000000)
  }
  aBox := ((5531432151 / 10000000000), (5536207499 / 10000000000))
  bBox := ((9648560337 / 10000000000), (9654261829 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (5675669 / 128000000)
  costHi := (56989349 / 1280000000)
  pair12 := {
    gainLo := (135658191 / 100000000)
    gainHi := (67835611 / 50000000)
    shiftedGain := (1356712219 / 1000000000)
    lowerLo := (6816224937 / 10000000000)
    lowerHi := (272805587 / 400000000)
    upperLo := (2808308659 / 2000000000)
    upperHi := (7023943437 / 5000000000)
    trialLo := (852517459 / 1250000000)
    trialHi := (7020771649 / 5000000000)
  }
  pair23 := {
    gainLo := (459819 / 400000)
    gainHi := (2874229 / 2500000)
    shiftedGain := (1149691599 / 1000000000)
    lowerLo := (3527598941 / 10000000000)
    lowerHi := (1765473153 / 5000000000)
    upperLo := (4294432827 / 5000000000)
    upperHi := (4296237387 / 5000000000)
    trialLo := (3530946303 / 10000000000)
    trialHi := (8588865657 / 10000000000)
  }
  aBox := ((2763338813 / 5000000000), (1106286639 / 2000000000))
  bBox := ((9654260583 / 10000000000), (4829970421 / 5000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (56989349 / 1280000000)
  costHi := (7152751 / 160000000)
  pair12 := {
    gainLo := (67822591 / 50000000)
    gainHi := (67829097 / 50000000)
    shiftedGain := (1356581939 / 1000000000)
    lowerLo := (6812322419 / 10000000000)
    lowerHi := (6816225841 / 10000000000)
    upperLo := (14047885411 / 10000000000)
    upperHi := (7027107499 / 5000000000)
    trialLo := (3408112919 / 5000000000)
    trialHi := (7023942707 / 5000000000)
  }
  pair23 := {
    gainLo := (57470183 / 50000000)
    gainHi := (114954753 / 100000000)
    shiftedGain := (1149547529 / 1000000000)
    lowerLo := (3524261201 / 10000000000)
    lowerHi := (88189991 / 250000000)
    upperLo := (429623701 / 500000000)
    upperHi := (4298036729 / 5000000000)
    trialLo := (3527599637 / 10000000000)
    trialHi := (8592474023 / 10000000000)
  }
  aBox := ((5521942209 / 10000000000), (5526678667 / 10000000000))
  bBox := ((4829969799 / 5000000000), (9665599393 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (7152751 / 160000000)
  costHi := (57454667 / 1280000000)
  pair12 := {
    gainLo := (135632193 / 100000000)
    gainHi := (27129037 / 20000000)
    shiftedGain := (1356451849 / 1000000000)
    lowerLo := (1702107867 / 2500000000)
    lowerHi := (3406161661 / 5000000000)
    upperLo := (439194173 / 312500000)
    upperHi := (14060528689 / 10000000000)
    trialLo := (6812323319 / 10000000000)
    trialHi := (14054213539 / 10000000000)
  }
  pair23 := {
    gainLo := (22985201 / 20000000)
    gainHi := (114940369 / 100000000)
    shiftedGain := (1149403689 / 1000000000)
    lowerLo := (3520932353 / 10000000000)
    lowerHi := (35242619 / 100000000)
    upperLo := (1719214541 / 2000000000)
    upperHi := (8599662497 / 10000000000)
    trialLo := (3524261897 / 10000000000)
    trialHi := (2149018177 / 2500000000)
  }
  aBox := ((5517225929 / 10000000000), (345121453 / 625000000))
  bBox := ((1208199769 / 1250000000), (4835618709 / 5000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (24190483 / 640000000) (57454667 / 1280000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells04
