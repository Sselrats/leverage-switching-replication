import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells07
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (68622299 / 1280000000)
  costHi := (137477257 / 2560000000)
  pair12 := {
    gainLo := (5400973 / 4000000)
    gainHi := (13503039 / 10000000)
    shiftedGain := (1350303899 / 1000000000)
    lowerLo := (6632174231 / 10000000000)
    lowerHi := (1658469947 / 2500000000)
    upperLo := (14348287703 / 10000000000)
    upperHi := (7175571911 / 5000000000)
    trialLo := (1326775957 / 2000000000)
    trialHi := (7174143853 / 5000000000)
  }
  pair23 := {
    gainLo := (11425513 / 10000000)
    gainHi := (28565453 / 25000000)
    shiftedGain := (1142618119 / 1000000000)
    lowerLo := (1684551811 / 5000000000)
    lowerHi := (842645697 / 2500000000)
    upperLo := (8761666129 / 10000000000)
    upperHi := (109540733 / 125000000)
    trialLo := (674116557 / 2000000000)
    trialHi := (2190416533 / 2500000000)
  }
  aBox := ((5308372257 / 10000000000), (5310353059 / 10000000000))
  bBox := ((992084209 / 1000000000), (4961626893 / 5000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (137477257 / 2560000000)
  costHi := (34427479 / 640000000)
  pair12 := {
    gainLo := (67509133 / 50000000)
    gainHi := (16878041 / 12500000)
    shiftedGain := (1350243279 / 1000000000)
    lowerLo := (828808921 / 1250000000)
    lowerHi := (6632175077 / 10000000000)
    upperLo := (14351142407 / 10000000000)
    upperHi := (14353996303 / 10000000000)
    trialLo := (3316087537 / 5000000000)
    trialHi := (1435114241 / 1000000000)
  }
  pair23 := {
    gainLo := (14281057 / 12500000)
    gainHi := (114255133 / 100000000)
    shiftedGain := (1142551329 / 1000000000)
    lowerLo := (105238339 / 312500000)
    lowerHi := (3369104289 / 10000000000)
    upperLo := (4381628961 / 5000000000)
    upperHi := (8764848543 / 10000000000)
    trialLo := (1684552143 / 5000000000)
    trialHi := (350530317 / 400000000)
  }
  aBox := ((663299433 / 1250000000), (663546649 / 1250000000))
  bBox := ((1240406581 / 1250000000), (2481415253 / 2500000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (34427479 / 640000000)
  costHi := (5517703 / 102400000)
  pair12 := {
    gainLo := (33753053 / 25000000)
    gainHi := (135018269 / 100000000)
    shiftedGain := (1350182689 / 1000000000)
    lowerLo := (6628770913 / 10000000000)
    lowerHi := (3315236107 / 5000000000)
    upperLo := (1794249361 / 1250000000)
    upperHi := (7178422811 / 5000000000)
    trialLo := (6630472211 / 10000000000)
    trialHi := (14353994891 / 10000000000)
  }
  pair23 := {
    gainLo := (114241787 / 100000000)
    gainHi := (114248459 / 100000000)
    shiftedGain := (1142484589 / 1000000000)
    lowerLo := (3366151797 / 10000000000)
    lowerHi := (673525503 / 2000000000)
    upperLo := (4382423913 / 5000000000)
    upperHi := (109580457 / 125000000)
    trialLo := (420953439 / 1250000000)
    trialHi := (8764847829 / 10000000000)
  }
  aBox := ((5304422047 / 10000000000), (2653198199 / 5000000000))
  bBox := ((79405279 / 80000000), (9928064537 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (5517703 / 102400000)
  costHi := (69087617 / 1280000000)
  pair12 := {
    gainLo := (135006161 / 100000000)
    gainHi := (27002443 / 20000000)
    shiftedGain := (1350122149 / 1000000000)
    lowerLo := (3313536149 / 5000000000)
    lowerHi := (3314385879 / 5000000000)
    upperLo := (14356844207 / 10000000000)
    upperHi := (574387709 / 400000000)
    trialLo := (1325754351 / 2000000000)
    trialHi := (1435684421 / 1000000000)
  }
  pair23 := {
    gainLo := (57117561 / 50000000)
    gainHi := (11424179 / 10000000)
    shiftedGain := (1142417899 / 1000000000)
    lowerLo := (672935649 / 2000000000)
    lowerHi := (210384529 / 625000000)
    upperLo := (4383217921 / 5000000000)
    upperHi := (876802293 / 1000000000)
    trialLo := (3366152461 / 10000000000)
    trialHi := (1753287169 / 2000000000)
  }
  aBox := ((530245153 / 1000000000), (265221149 / 500000000))
  bBox := ((9928063401 / 10000000000), (9930464937 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (69087617 / 1280000000)
  costHi := (138407893 / 2560000000)
  pair12 := {
    gainLo := (67500057 / 50000000)
    gainHi := (33751541 / 25000000)
    shiftedGain := (1350061639 / 1000000000)
    lowerLo := (3312687901 / 5000000000)
    lowerHi := (6627073143 / 10000000000)
    upperLo := (14359691311 / 10000000000)
    upperHi := (2872507429 / 2000000000)
    trialLo := (331353657 / 500000000)
    trialHi := (7179845657 / 5000000000)
  }
  pair23 := {
    gainLo := (114228461 / 100000000)
    gainHi := (913881 / 800000)
    shiftedGain := (1142351249 / 1000000000)
    lowerLo := (3363206189 / 10000000000)
    lowerHi := (3364678911 / 10000000000)
    upperLo := (8768022213 / 10000000000)
    upperHi := (1753921531 / 2000000000)
    trialLo := (841169727 / 2500000000)
    trialHi := (1096002777 / 1250000000)
  }
  aBox := ((5300484061 / 10000000000), (2651226231 / 5000000000))
  bBox := ((4965231901 / 5000000000), (9932862031 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (138407893 / 2560000000)
  costHi := (17330069 / 320000000)
  pair12 := {
    gainLo := (16874259 / 12500000)
    gainHi := (135000117 / 100000000)
    shiftedGain := (1350001169 / 1000000000)
    lowerLo := (6623681701 / 10000000000)
    lowerHi := (6625376647 / 10000000000)
    upperLo := (14362535731 / 10000000000)
    upperHi := (14365378413 / 10000000000)
    trialLo := (1656344161 / 2500000000)
    trialHi := (7181267867 / 5000000000)
  }
  pair23 := {
    gainLo := (22844361 / 20000000)
    gainHi := (7139279 / 6250000)
    shiftedGain := (1142284639 / 1000000000)
    lowerLo := (420216981 / 1250000000)
    lowerHi := (672641371 / 2000000000)
    upperLo := (8769606939 / 10000000000)
    upperHi := (4385595251 / 5000000000)
    trialLo := (840801713 / 2500000000)
    trialHi := (4384803471 / 5000000000)
  }
  aBox := ((264925997 / 500000000), (41410039 / 78125000))
  bBox := ((9932860897 / 10000000000), (9935255451 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (17330069 / 320000000)
  costHi := (138873211 / 2560000000)
  pair12 := {
    gainLo := (134988033 / 100000000)
    gainHi := (5399763 / 4000000)
    shiftedGain := (1349940749 / 1000000000)
    lowerLo := (6621989431 / 10000000000)
    lowerHi := (1324736509 / 2000000000)
    upperLo := (14365377 / 10000000)
    upperHi := (3592054369 / 2500000000)
    trialLo := (3311841271 / 5000000000)
    trialHi := (14365377003 / 10000000000)
  }
  pair23 := {
    gainLo := (57107577 / 50000000)
    gainHi := (7138863 / 6250000)
    shiftedGain := (1142218079 / 1000000000)
    lowerLo := (3360267219 / 10000000000)
    lowerHi := (1680868257 / 5000000000)
    upperLo := (4385594893 / 5000000000)
    upperHi := (548298217 / 625000000)
    trialLo := (3361736511 / 10000000000)
    trialHi := (8771189789 / 10000000000)
  }
  aBox := ((5296558849 / 10000000000), (5298520871 / 10000000000))
  bBox := ((4967627159 / 5000000000), (9937645583 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (138873211 / 2560000000)
  costHi := (13910587 / 256000000)
  pair12 := {
    gainLo := (67490999 / 50000000)
    gainHi := (33747009 / 25000000)
    shiftedGain := (1349880359 / 1000000000)
    lowerLo := (6620299267 / 10000000000)
    lowerHi := (3310995137 / 5000000000)
    upperLo := (14368216063 / 10000000000)
    upperHi := (1796381733 / 1250000000)
    trialLo := (6621990271 / 10000000000)
    trialHi := (7184108033 / 5000000000)
  }
  pair23 := {
    gainLo := (114208507 / 100000000)
    gainHi := (114215157 / 100000000)
    shiftedGain := (1142151569 / 1000000000)
    lowerLo := (41985001 / 125000000)
    lowerHi := (672053577 / 2000000000)
    upperLo := (2193192689 / 2500000000)
    upperHi := (1754870161 / 2000000000)
    trialLo := (1680133941 / 5000000000)
    trialHi := (8772770759 / 10000000000)
  }
  aBox := ((264730039 / 500000000), (5296559779 / 10000000000))
  bBox := ((9937644451 / 10000000000), (2485008109 / 2500000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (13910587 / 256000000)
  costHi := (139338529 / 2560000000)
  pair12 := {
    gainLo := (67487983 / 50000000)
    gainHi := (134982001 / 100000000)
    shiftedGain := (1349820009 / 1000000000)
    lowerLo := (413663183 / 625000000)
    lowerHi := (662030011 / 1000000000)
    upperLo := (3592763113 / 2500000000)
    upperHi := (14373888053 / 10000000000)
    trialLo := (6620300107 / 10000000000)
    trialHi := (2874210491 / 2000000000)
  }
  pair23 := {
    gainLo := (22840373 / 20000000)
    gainHi := (11420851 / 10000000)
    shiftedGain := (1142085099 / 1000000000)
    lowerLo := (3357334647 / 10000000000)
    lowerHi := (671760149 / 2000000000)
    upperLo := (877435009 / 1000000000)
    upperHi := (2193982067 / 2500000000)
    trialLo := (1679400371 / 5000000000)
    trialHi := (8774350093 / 10000000000)
  }
  aBox := ((5292645723 / 10000000000), (5294601709 / 10000000000))
  bBox := ((1242503913 / 1250000000), (9942416017 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (139338529 / 2560000000)
  costHi := (34892797 / 640000000)
  pair12 := {
    gainLo := (134969939 / 100000000)
    gainHi := (134975969 / 100000000)
    shiftedGain := (1349759689 / 1000000000)
    lowerLo := (6616924969 / 10000000000)
    lowerHi := (6618611771 / 10000000000)
    upperLo := (179673583 / 125000000)
    upperHi := (56159059 / 39062500)
    trialLo := (827326471 / 1250000000)
    trialHi := (14373886643 / 10000000000)
  }
  pair23 := {
    gainLo := (114195227 / 100000000)
    gainHi := (28550467 / 25000000)
    shiftedGain := (1142018679 / 1000000000)
    lowerLo := (3355870699 / 10000000000)
    lowerHi := (209833457 / 625000000)
    upperLo := (34280967 / 39062500)
    upperHi := (4388752049 / 5000000000)
    trialLo := (3357335309 / 10000000000)
    trialHi := (1755185511 / 2000000000)
  }
  aBox := ((2645346913 / 5000000000), (5292646651 / 10000000000))
  bBox := ((4971207443 / 5000000000), (2486199037 / 2500000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (34892797 / 640000000)
  costHi := (139803847 / 2560000000)
  pair12 := {
    gainLo := (33740979 / 25000000)
    gainHi := (67484971 / 50000000)
    shiftedGain := (1349699419 / 1000000000)
    lowerLo := (6615241107 / 10000000000)
    lowerHi := (6616925811 / 10000000000)
    upperLo := (3594179423 / 2500000000)
    upperHi := (14379547491 / 10000000000)
    trialLo := (413557863 / 625000000)
    trialHi := (2875343539 / 2000000000)
  }
  pair23 := {
    gainLo := (57094297 / 50000000)
    gainHi := (11419523 / 10000000)
    shiftedGain := (1141952299 / 1000000000)
    lowerLo := (1677204227 / 5000000000)
    lowerHi := (838967841 / 2500000000)
    upperLo := (8777503383 / 10000000000)
    upperHi := (8779078063 / 10000000000)
    trialLo := (3355871361 / 10000000000)
    trialHi := (4388751693 / 5000000000)
  }
  aBox := ((2644372539 / 5000000000), (5290694753 / 10000000000))
  bBox := ((9944795017 / 10000000000), (2486793209 / 2500000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (139803847 / 2560000000)
  costHi := (70018253 / 1280000000)
  pair12 := {
    gainLo := (16869737 / 12500000)
    gainHi := (134963919 / 100000000)
    shiftedGain := (1349639189 / 1000000000)
    lowerLo := (3306779529 / 5000000000)
    lowerHi := (1653810487 / 2500000000)
    upperLo := (89872163 / 62500000)
    upperHi := (1797796711 / 1250000000)
    trialLo := (1323048389 / 2000000000)
    trialHi := (14379546083 / 10000000000)
  }
  pair23 := {
    gainLo := (22836393 / 20000000)
    gainHi := (114188597 / 100000000)
    shiftedGain := (1141885969 / 1000000000)
    lowerLo := (3352947687 / 10000000000)
    lowerHi := (1677204559 / 5000000000)
    upperLo := (2194769337 / 2500000000)
    upperHi := (8780650401 / 10000000000)
    trialLo := (670881823 / 2000000000)
    trialHi := (8779077351 / 10000000000)
  }
  aBox := ((1321699791 / 2500000000), (1322186501 / 2500000000))
  bBox := ((9947171707 / 10000000000), (4974773233 / 5000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (70018253 / 1280000000)
  costHi := (28053833 / 512000000)
  pair12 := {
    gainLo := (3373797 / 2500000)
    gainHi := (134957899 / 100000000)
    shiftedGain := (1349578989 / 1000000000)
    lowerLo := (3305939549 / 5000000000)
    lowerHi := (6613559899 / 10000000000)
    upperLo := (14382372277 / 10000000000)
    upperHi := (14385197227 / 10000000000)
    trialLo := (826694987 / 1250000000)
    trialHi := (359559307 / 250000000)
  }
  pair23 := {
    gainLo := (114175341 / 100000000)
    gainHi := (7136373 / 6250000)
    shiftedGain := (1141819679 / 1000000000)
    lowerLo := (1675744309 / 5000000000)
    lowerHi := (3352948351 / 10000000000)
    upperLo := (8780649687 / 10000000000)
    upperHi := (4391110439 / 5000000000)
    trialLo := (838237087 / 2500000000)
    trialHi := (878064969 / 1000000000)
  }
  aBox := ((5284856383 / 10000000000), (5286800089 / 10000000000))
  bBox := ((4974772669 / 5000000000), (9951916671 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (28053833 / 512000000)
  costHi := (2195341 / 40000000)
  pair12 := {
    gainLo := (134945869 / 100000000)
    gainHi := (134951883 / 100000000)
    shiftedGain := (1349518829 / 1000000000)
    lowerLo := (206568797 / 312500000)
    lowerHi := (6611879939 / 10000000000)
    upperLo := (1798149477 / 1250000000)
    upperHi := (14388017643 / 10000000000)
    trialLo := (6456914 / 9765625)
    trialHi := (14385195819 / 10000000000)
  }
  pair23 := {
    gainLo := (114168721 / 100000000)
    gainHi := (7135959 / 6250000)
    shiftedGain := (1141753439 / 1000000000)
    lowerLo := (209376939 / 625000000)
    lowerHi := (1675744641 / 5000000000)
    upperLo := (2195555041 / 2500000000)
    upperHi := (4391894867 / 5000000000)
    trialLo := (3351489279 / 10000000000)
    trialHi := (8782220167 / 10000000000)
  }
  aBox := ((2641458363 / 5000000000), (5284857307 / 10000000000))
  bBox := ((1243989443 / 1250000000), (497714173 / 500000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (2195341 / 40000000)
  costHi := (140734483 / 2560000000)
  pair12 := {
    gainLo := (134939861 / 100000000)
    gainHi := (8434117 / 6250000)
    shiftedGain := (1349458719 / 1000000000)
    lowerLo := (6608525713 / 10000000000)
    lowerHi := (826275293 / 1250000000)
    upperLo := (14388016233 / 10000000000)
    upperHi := (7195417939 / 5000000000)
    trialLo := (6610202341 / 10000000000)
    trialHi := (3597004059 / 2500000000)
  }
  pair23 := {
    gainLo := (57081053 / 50000000)
    gainHi := (28542181 / 25000000)
    shiftedGain := (1141687239 / 1000000000)
    lowerLo := (1674287561 / 5000000000)
    lowerHi := (3350031687 / 10000000000)
    upperLo := (439189451 / 500000000)
    upperHi := (8785356733 / 10000000000)
    trialLo := (837507921 / 2500000000)
    trialHi := (8783789023 / 10000000000)
  }
  aBox := ((82515313 / 156250000), (105658353 / 200000000))
  bBox := ((9954282333 / 10000000000), (9956647027 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (140734483 / 2560000000)
  costHi := (70483571 / 1280000000)
  pair12 := {
    gainLo := (4216683 / 3125000)
    gainHi := (16867483 / 12500000)
    shiftedGain := (1349398639 / 1000000000)
    lowerLo := (3303425861 / 5000000000)
    lowerHi := (6608526553 / 10000000000)
    upperLo := (3597708617 / 2500000000)
    upperHi := (14393651933 / 10000000000)
    trialLo := (132170531 / 200000000)
    trialHi := (14390834471 / 10000000000)
  }
  pair23 := {
    gainLo := (22831099 / 20000000)
    gainHi := (114162109 / 100000000)
    shiftedGain := (1141621089 / 1000000000)
    lowerLo := (334712069 / 1000000000)
    lowerHi := (669715157 / 2000000000)
    upperLo := (439267801 / 500000000)
    upperHi := (2196730529 / 2500000000)
    trialLo := (1674287891 / 5000000000)
    trialHi := (8785356023 / 10000000000)
  }
  aBox := ((5279046139 / 10000000000), (1056196191 / 2000000000))
  bBox := ((9956645901 / 10000000000), (622437973 / 625000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (70483571 / 1280000000)
  costHi := (141199801 / 2560000000)
  pair12 := {
    gainLo := (8432991 / 6250000)
    gainHi := (134933859 / 100000000)
    shiftedGain := (1349338589 / 1000000000)
    lowerLo := (3302590043 / 5000000000)
    lowerHi := (3303426281 / 5000000000)
    upperLo := (3598412631 / 2500000000)
    upperHi := (115171719 / 80000000)
    trialLo := (6606852559 / 10000000000)
    trialHi := (14393650527 / 10000000000)
  }
  pair23 := {
    gainLo := (114148889 / 100000000)
    gainHi := (57077749 / 50000000)
    shiftedGain := (1141554979 / 1000000000)
    lowerLo := (1672833973 / 5000000000)
    lowerHi := (3347121353 / 10000000000)
    upperLo := (8786921403 / 10000000000)
    upperHi := (549280353 / 625000000)
    trialLo := (66942427 / 200000000)
    trialHi := (4393460703 / 5000000000)
  }
  aBox := ((5277115499 / 10000000000), (2639523531 / 5000000000))
  bBox := ((9959006443 / 10000000000), (9961364531 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (141199801 / 2560000000)
  costHi := (7071623 / 128000000)
  pair12 := {
    gainLo := (134921859 / 100000000)
    gainHi := (134927859 / 100000000)
    shiftedGain := (1349278589 / 1000000000)
    lowerLo := (6603510243 / 10000000000)
    lowerHi := (264207237 / 400000000)
    upperLo := (7198231733 / 5000000000)
    upperHi := (2879855129 / 2000000000)
    trialLo := (3302590461 / 5000000000)
    trialHi := (14396463469 / 10000000000)
  }
  pair23 := {
    gainLo := (114142287 / 100000000)
    gainHi := (28537223 / 25000000)
    shiftedGain := (1141488919 / 1000000000)
    lowerLo := (3344216667 / 10000000000)
    lowerHi := (6534509 / 19531250)
    upperLo := (1757696987 / 2000000000)
    upperHi := (8790047569 / 10000000000)
    trialLo := (669133721 / 2000000000)
    trialHi := (4394242469 / 5000000000)
  }
  aBox := ((1318796911 / 2500000000), (5277116421 / 10000000000))
  bBox := ((9961363407 / 10000000000), (2490929621 / 2500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (7071623 / 128000000)
  costHi := (141665119 / 2560000000)
  pair12 := {
    gainLo := (134915867 / 100000000)
    gainHi := (67460931 / 50000000)
    shiftedGain := (1349218619 / 1000000000)
    lowerLo := (6601842747 / 10000000000)
    lowerHi := (6603511081 / 10000000000)
    upperLo := (3599818559 / 2500000000)
    upperHi := (3600520827 / 2500000000)
    trialLo := (3301755539 / 5000000000)
    trialHi := (14399274239 / 10000000000)
  }
  pair23 := {
    gainLo := (11413569 / 10000000)
    gainHi := (11414229 / 10000000)
    shiftedGain := (1141422899 / 1000000000)
    lowerLo := (334276707 / 1000000000)
    lowerHi := (3344217329 / 10000000000)
    upperLo := (1098755857 / 1250000000)
    upperHi := (8791607643 / 10000000000)
    trialLo := (1672108663 / 5000000000)
    trialHi := (8790046859 / 10000000000)
  }
  aBox := ((210930521 / 400000000), (1055037713 / 2000000000))
  bBox := ((124546467 / 125000000), (79728551 / 80000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (141665119 / 2560000000)
  costHi := (70948889 / 1280000000)
  pair12 := {
    gainLo := (67454939 / 50000000)
    gainHi := (13491587 / 10000000)
    shiftedGain := (1349158699 / 1000000000)
    lowerLo := (3300088519 / 5000000000)
    lowerHi := (1320368717 / 2000000000)
    upperLo := (144020819 / 100000000)
    upperHi := (2880977761 / 2000000000)
    trialLo := (3300921791 / 5000000000)
    trialHi := (14402081903 / 10000000000)
  }
  pair23 := {
    gainLo := (114129097 / 100000000)
    gainHi := (114135693 / 100000000)
    shiftedGain := (1141356929 / 1000000000)
    lowerLo := (668263787 / 2000000000)
    lowerHi := (3342767733 / 10000000000)
    upperLo := (8791606931 / 10000000000)
    upperHi := (879316611 / 1000000000)
    trialLo := (334276773 / 1000000000)
    trialHi := (4395803467 / 5000000000)
  }
  aBox := ((210853647 / 400000000), (1054652789 / 2000000000))
  bBox := ((1245758469 / 1250000000), (9968416271 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (70948889 / 1280000000)
  costHi := (142130437 / 2560000000)
  pair12 := {
    gainLo := (134903893 / 100000000)
    gainHi := (134909881 / 100000000)
    shiftedGain := (1349098809 / 1000000000)
    lowerLo := (659851339 / 1000000000)
    lowerHi := (52801423 / 80000000)
    upperLo := (3601221849 / 2500000000)
    upperHi := (14407691669 / 10000000000)
    trialLo := (412511117 / 625000000)
    trialHi := (14404887399 / 10000000000)
  }
  pair23 := {
    gainLo := (28530627 / 25000000)
    gainHi := (1141291 / 1000000)
    shiftedGain := (1141290999 / 1000000000)
    lowerLo := (3339872257 / 10000000000)
    lowerHi := (3341319597 / 10000000000)
    upperLo := (4396582699 / 5000000000)
    upperHi := (8794722973 / 10000000000)
    trialLo := (1670659797 / 5000000000)
    trialHi := (8793165401 / 10000000000)
  }
  aBox := ((32933889 / 62500000), (1054268419 / 2000000000))
  bBox := ((9968415149 / 10000000000), (1994152099 / 2000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (142130437 / 2560000000)
  costHi := (17795387 / 320000000)
  pair12 := {
    gainLo := (134897911 / 100000000)
    gainHi := (16862987 / 12500000)
    shiftedGain := (1349038959 / 1000000000)
    lowerLo := (6596851523 / 10000000000)
    lowerHi := (6598514227 / 10000000000)
    upperLo := (14407690261 / 10000000000)
    upperHi := (14410492373 / 10000000000)
    trialLo := (412407139 / 625000000)
    trialHi := (1800961283 / 1250000000)
  }
  pair23 := {
    gainLo := (28528981 / 25000000)
    gainHi := (114122511 / 100000000)
    shiftedGain := (1141225109 / 1000000000)
    lowerLo := (417303407 / 1250000000)
    lowerHi := (3339872919 / 10000000000)
    upperLo := (8794722261 / 10000000000)
    upperHi := (8796277997 / 10000000000)
    trialLo := (834968229 / 2500000000)
    trialHi := (1099340283 / 1250000000)
  }
  aBox := ((526750621 / 1000000000), (2634711579 / 5000000000))
  bBox := ((4985379687 / 5000000000), (1994620311 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (17795387 / 320000000)
  costHi := (28519151 / 512000000)
  pair12 := {
    gainLo := (67445967 / 50000000)
    gainHi := (67448957 / 50000000)
    shiftedGain := (1348979139 / 1000000000)
    lowerLo := (1648797997 / 2500000000)
    lowerHi := (6596852359 / 10000000000)
    upperLo := (7205245483 / 5000000000)
    upperHi := (14413289983 / 10000000000)
    trialLo := (1649213089 / 2500000000)
    trialHi := (14410490969 / 10000000000)
  }
  pair23 := {
    gainLo := (3565917 / 3125000)
    gainHi := (114115927 / 100000000)
    shiftedGain := (1141159269 / 1000000000)
    lowerLo := (834245927 / 2500000000)
    lowerHi := (3338427917 / 10000000000)
    upperLo := (4398138643 / 5000000000)
    upperHi := (4398915711 / 5000000000)
    trialLo := (1669213957 / 5000000000)
    trialHi := (8796277289 / 10000000000)
  }
  aBox := ((329099577 / 625000000), (658438391 / 1250000000))
  bBox := ((4986550217 / 5000000000), (9975439271 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (28519151 / 512000000)
  costHi := (71414207 / 1280000000)
  pair12 := {
    gainLo := (3372149 / 2500000)
    gainHi := (134891937 / 100000000)
    shiftedGain := (1348919369 / 1000000000)
    lowerLo := (6593534227 / 10000000000)
    lowerHi := (824399103 / 1250000000)
    upperLo := (112603817 / 78125000)
    upperHi := (14416085439 / 10000000000)
    trialLo := (6595192821 / 10000000000)
    trialHi := (14413288579 / 10000000000)
  }
  pair23 := {
    gainLo := (114102769 / 100000000)
    gainHi := (114109347 / 100000000)
    shiftedGain := (1141093469 / 1000000000)
    lowerLo := (3335541831 / 10000000000)
    lowerHi := (3336984369 / 10000000000)
    upperLo := (8797830711 / 10000000000)
    upperHi := (2199845753 / 2500000000)
    trialLo := (1668492183 / 5000000000)
    trialHi := (4398915357 / 5000000000)
  }
  aBox := ((5263683143 / 10000000000), (1316398537 / 2500000000))
  bBox := ((9975438151 / 10000000000), (9977773837 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (68622299 / 1280000000) (71414207 / 1280000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells07
