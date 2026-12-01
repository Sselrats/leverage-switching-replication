import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells14
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (619008751 / 10240000000)
  costHi := (2476267663 / 40960000000)
  pair12 := {
    gainLo := (134584297 / 100000000)
    gainHi := (134584661 / 100000000)
    shiftedGain := (1345846609 / 1000000000)
    lowerLo := (3255506241 / 5000000000)
    lowerHi := (3255555347 / 5000000000)
    upperLo := (3639034297 / 2500000000)
    upperHi := (14556305317 / 10000000000)
    trialLo := (6511110691 / 10000000000)
    trialHi := (14556137191 / 10000000000)
  }
  pair23 := {
    gainLo := (5688553 / 5000000)
    gainHi := (113771461 / 100000000)
    shiftedGain := (1137714609 / 1000000000)
    lowerLo := (1631759171 / 5000000000)
    lowerHi := (3263604591 / 10000000000)
    upperLo := (1109593051 / 1250000000)
    upperHi := (1109604637 / 1250000000)
    trialLo := (815901147 / 2500000000)
    trialHi := (8876744411 / 10000000000)
  }
  aBox := ((5169349633 / 10000000000), (5169461231 / 10000000000))
  bBox := ((5046704677 / 5000000000), (2018709373 / 2000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (2476267663 / 40960000000)
  costHi := (1238250161 / 20480000000)
  pair12 := {
    gainLo := (26916787 / 20000000)
    gainHi := (1345843 / 1000000)
    shiftedGain := (1345842999 / 1000000000)
    lowerLo := (6510914817 / 10000000000)
    lowerHi := (1302202659 / 2000000000)
    upperLo := (1819537991 / 1250000000)
    upperHi := (3639118129 / 2500000000)
    trialLo := (1627753323 / 2500000000)
    trialHi := (14556303931 / 10000000000)
  }
  pair23 := {
    gainLo := (113770663 / 100000000)
    gainHi := (113771063 / 100000000)
    shiftedGain := (1137710629 / 1000000000)
    lowerLo := (3263432959 / 10000000000)
    lowerHi := (3263518991 / 10000000000)
    upperLo := (8876836399 / 10000000000)
    upperHi := (4438464427 / 5000000000)
    trialLo := (815879747 / 2500000000)
    trialHi := (4438418201 / 5000000000)
  }
  aBox := ((5169238919 / 10000000000), (5169350511 / 10000000000))
  bBox := ((10093545783 / 10000000000), (10093683289 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (1238250161 / 20480000000)
  costHi := (2476732981 / 40960000000)
  pair12 := {
    gainLo := (134583573 / 100000000)
    gainHi := (67291969 / 50000000)
    shiftedGain := (1345839379 / 1000000000)
    lowerLo := (3255408577 / 5000000000)
    lowerHi := (6510915629 / 10000000000)
    upperLo := (14556471127 / 10000000000)
    upperHi := (14556639713 / 10000000000)
    trialLo := (3255457813 / 5000000000)
    trialHi := (1455647113 / 1000000000)
  }
  pair23 := {
    gainLo := (56885133 / 50000000)
    gainHi := (56885333 / 50000000)
    shiftedGain := (1137706659 / 1000000000)
    lowerLo := (1631673789 / 5000000000)
    lowerHi := (3263433607 / 10000000000)
    upperLo := (8876928157 / 10000000000)
    upperHi := (887702061 / 1000000000)
    trialLo := (815858401 / 2500000000)
    trialHi := (55480801 / 62500000)
  }
  aBox := ((5169128211 / 10000000000), (5169239797 / 10000000000))
  bBox := ((10093682207 / 10000000000), (10093819707 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (2476732981 / 40960000000)
  costHi := (61924141 / 1024000000)
  pair12 := {
    gainLo := (134583211 / 100000000)
    gainHi := (16822947 / 12500000)
    shiftedGain := (1345835759 / 1000000000)
    lowerLo := (1302143899 / 2000000000)
    lowerHi := (6510817967 / 10000000000)
    upperLo := (3639159581 / 2500000000)
    upperHi := (3639201727 / 2500000000)
    trialLo := (1627704491 / 2500000000)
    trialHi := (14556638327 / 10000000000)
  }
  pair23 := {
    gainLo := (28442467 / 25000000)
    gainHi := (113770269 / 100000000)
    shiftedGain := (1137702689 / 1000000000)
    lowerLo := (3263261983 / 10000000000)
    lowerHi := (1631674113 / 5000000000)
    upperLo := (8877019913 / 10000000000)
    upperHi := (4438556297 / 5000000000)
    trialLo := (3263348223 / 10000000000)
    trialHi := (2219254979 / 2500000000)
  }
  aBox := ((5169017361 / 10000000000), (5169129089 / 10000000000))
  bBox := ((5046909313 / 5000000000), (100939563 / 100000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (61924141 / 1024000000)
  costHi := (2477198299 / 40960000000)
  pair12 := {
    gainLo := (2691657 / 2000000)
    gainHi := (67291607 / 50000000)
    shiftedGain := (1345832139 / 1000000000)
    lowerLo := (6510622109 / 10000000000)
    lowerHi := (1627680077 / 2500000000)
    upperLo := (14556805519 / 10000000000)
    upperHi := (7278486819 / 5000000000)
    trialLo := (1302144061 / 2000000000)
    trialHi := (7278402761 / 5000000000)
  }
  pair23 := {
    gainLo := (113769471 / 100000000)
    gainHi := (113769871 / 100000000)
    shiftedGain := (1137698709 / 1000000000)
    lowerLo := (1631588303 / 5000000000)
    lowerHi := (3263262631 / 10000000000)
    upperLo := (4438555949 / 5000000000)
    upperHi := (4438602173 / 5000000000)
    trialLo := (815815657 / 2500000000)
    trialHi := (8877111901 / 10000000000)
  }
  aBox := ((5168906809 / 10000000000), (8076591 / 15625000))
  bBox := ((5046977609 / 5000000000), (630880783 / 625000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (2477198299 / 40960000000)
  costHi := (1238715479 / 20480000000)
  pair12 := {
    gainLo := (16822811 / 12500000)
    gainHi := (134582853 / 100000000)
    shiftedGain := (1345828529 / 1000000000)
    lowerLo := (813815557 / 1250000000)
    lowerHi := (6510622921 / 10000000000)
    upperLo := (14556972249 / 10000000000)
    upperHi := (14557140827 / 10000000000)
    trialLo := (3255311459 / 5000000000)
    trialHi := (3639243063 / 2500000000)
  }
  pair23 := {
    gainLo := (113769073 / 100000000)
    gainHi := (56884737 / 50000000)
    shiftedGain := (1137694739 / 1000000000)
    lowerLo := (652618203 / 2000000000)
    lowerHi := (1631588627 / 5000000000)
    upperLo := (177544073 / 200000000)
    upperHi := (4438648163 / 5000000000)
    trialLo := (3263177251 / 10000000000)
    trialHi := (8877203653 / 10000000000)
  }
  aBox := ((5168795971 / 10000000000), (5168907687 / 10000000000))
  bBox := ((10094091447 / 10000000000), (1009422911 / 1000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (1238715479 / 20480000000)
  costHi := (2477663617 / 40960000000)
  pair12 := {
    gainLo := (67291063 / 50000000)
    gainHi := (134582491 / 100000000)
    shiftedGain := (1345824909 / 1000000000)
    lowerLo := (3255213403 / 5000000000)
    lowerHi := (1627631317 / 2500000000)
    upperLo := (14557139439 / 10000000000)
    upperHi := (7278654007 / 5000000000)
    trialLo := (1302105053 / 2000000000)
    trialHi := (7278569721 / 5000000000)
  }
  pair23 := {
    gainLo := (28442169 / 25000000)
    gainHi := (28442269 / 25000000)
    shiftedGain := (1137690759 / 1000000000)
    lowerLo := (3263005641 / 10000000000)
    lowerHi := (3263091663 / 10000000000)
    upperLo := (887729563 / 1000000000)
    upperHi := (8877388073 / 10000000000)
    trialLo := (163154583 / 500000000)
    trialHi := (8877295633 / 10000000000)
  }
  aBox := ((1292171321 / 2500000000), (5168796849 / 10000000000))
  bBox := ((10094228029 / 10000000000), (10094365507 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (2477663617 / 40960000000)
  costHi := (619474069 / 10240000000)
  pair12 := {
    gainLo := (33645441 / 25000000)
    gainHi := (134582129 / 100000000)
    shiftedGain := (1345821289 / 1000000000)
    lowerLo := (162758229 / 250000000)
    lowerHi := (3255213809 / 5000000000)
    upperLo := (7278653313 / 5000000000)
    upperHi := (14557475199 / 10000000000)
    trialLo := (1302085523 / 2000000000)
    trialHi := (14557306629 / 10000000000)
  }
  pair23 := {
    gainLo := (113768279 / 100000000)
    gainHi := (113768679 / 100000000)
    shiftedGain := (1137686789 / 1000000000)
    lowerLo := (3262920269 / 10000000000)
    lowerHi := (3263006289 / 10000000000)
    upperLo := (8877387377 / 10000000000)
    upperHi := (4438739909 / 5000000000)
    trialLo := (1631503143 / 5000000000)
    trialHi := (443869369 / 500000000)
  }
  aBox := ((2584287301 / 5000000000), (2584343081 / 5000000000))
  bBox := ((5047182213 / 5000000000), (10094501899 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (619474069 / 10240000000)
  costHi := (495625787 / 8192000000)
  pair12 := {
    gainLo := (134581403 / 100000000)
    gainHi := (134581767 / 100000000)
    shiftedGain := (1345817669 / 1000000000)
    lowerLo := (3255115893 / 5000000000)
    lowerHi := (1627582493 / 2500000000)
    upperLo := (14557473811 / 10000000000)
    upperHi := (14557641919 / 10000000000)
    trialLo := (6510329969 / 10000000000)
    trialHi := (7278736907 / 5000000000)
  }
  pair23 := {
    gainLo := (113767881 / 100000000)
    gainHi := (56884141 / 50000000)
    shiftedGain := (1137682819 / 1000000000)
    lowerLo := (815708671 / 2500000000)
    lowerHi := (3262920917 / 10000000000)
    upperLo := (4438739561 / 5000000000)
    upperHi := (554848237 / 625000000)
    trialLo := (1631460457 / 5000000000)
    trialHi := (71019833 / 80000000)
  }
  aBox := ((206738557 / 400000000), (129214387 / 250000000))
  bBox := ((5047250409 / 5000000000), (5047319143 / 5000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (495625787 / 8192000000)
  costHi := (1239180797 / 20480000000)
  pair12 := {
    gainLo := (134581041 / 100000000)
    gainHi := (67290703 / 50000000)
    shiftedGain := (1345814059 / 1000000000)
    lowerLo := (3255067073 / 5000000000)
    lowerHi := (3255116299 / 5000000000)
    upperLo := (14557640531 / 10000000000)
    upperHi := (14557809099 / 10000000000)
    trialLo := (1302046519 / 2000000000)
    trialHi := (7278820267 / 5000000000)
  }
  pair23 := {
    gainLo := (28441871 / 25000000)
    gainHi := (28441971 / 25000000)
    shiftedGain := (1137678839 / 1000000000)
    lowerLo := (815687329 / 2500000000)
    lowerHi := (815708833 / 2500000000)
    upperLo := (1109696387 / 1250000000)
    upperHi := (2219415883 / 2500000000)
    trialLo := (3262835329 / 10000000000)
    trialHi := (8877571099 / 10000000000)
  }
  aBox := ((2584176627 / 5000000000), (5168464803 / 10000000000))
  bBox := ((2018927441 / 2000000000), (10094774667 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (1239180797 / 20480000000)
  costHi := (2478594253 / 40960000000)
  pair12 := {
    gainLo := (134580679 / 100000000)
    gainHi := (33645261 / 25000000)
    shiftedGain := (1345810439 / 1000000000)
    lowerLo := (6510036509 / 10000000000)
    lowerHi := (3255067479 / 5000000000)
    upperLo := (14557807711 / 10000000000)
    upperHi := (3639494069 / 2500000000)
    trialLo := (1302026991 / 2000000000)
    trialHi := (7278903857 / 5000000000)
  }
  pair23 := {
    gainLo := (113767087 / 100000000)
    gainHi := (113767487 / 100000000)
    shiftedGain := (1137674869 / 1000000000)
    lowerLo := (65253279 / 200000000)
    lowerHi := (815687491 / 2500000000)
    upperLo := (2219415709 / 2500000000)
    upperHi := (8877755271 / 10000000000)
    trialLo := (3262749961 / 10000000000)
    trialHi := (8877662839 / 10000000000)
  }
  aBox := ((1292060647 / 2500000000), (1292088533 / 2500000000))
  bBox := ((5047386793 / 5000000000), (10094911043 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (2478594253 / 40960000000)
  costHi := (77463341 / 1280000000)
  pair12 := {
    gainLo := (67290159 / 50000000)
    gainHi := (67290341 / 50000000)
    shiftedGain := (1345806819 / 1000000000)
    lowerLo := (1301987829 / 2000000000)
    lowerHi := (6510037321 / 10000000000)
    upperLo := (1819746861 / 1250000000)
    upperHi := (14558142989 / 10000000000)
    trialLo := (3255018659 / 5000000000)
    trialHi := (14557974891 / 10000000000)
  }
  pair23 := {
    gainLo := (113766689 / 100000000)
    gainHi := (11376709 / 10000000)
    shiftedGain := (1137670899 / 1000000000)
    lowerLo := (326257837 / 1000000000)
    lowerHi := (1631332299 / 5000000000)
    upperLo := (4438877287 / 5000000000)
    upperHi := (4438923619 / 5000000000)
    trialLo := (652532919 / 2000000000)
    trialHi := (8877754577 / 10000000000)
  }
  aBox := ((646016491 / 1250000000), (2584121733 / 5000000000))
  bBox := ((5047454981 / 5000000000), (5047523707 / 5000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (77463341 / 1280000000)
  costHi := (2479059571 / 40960000000)
  pair12 := {
    gainLo := (33644989 / 25000000)
    gainHi := (134580321 / 100000000)
    shiftedGain := (1345803209 / 1000000000)
    lowerLo := (3254920757 / 5000000000)
    lowerHi := (6509939957 / 10000000000)
    upperLo := (14558141601 / 10000000000)
    upperHi := (7279155081 / 5000000000)
    trialLo := (3254969977 / 5000000000)
    trialHi := (3639535401 / 2500000000)
  }
  pair23 := {
    gainLo := (28441573 / 25000000)
    gainHi := (28441673 / 25000000)
    shiftedGain := (1137666919 / 1000000000)
    lowerLo := (203905813 / 625000000)
    lowerHi := (1631289509 / 5000000000)
    upperLo := (4438923271 / 5000000000)
    upperHi := (2219484743 / 2500000000)
    trialLo := (652515803 / 2000000000)
    trialHi := (1775569309 / 2000000000)
  }
  aBox := ((646002659 / 1250000000), (1033626561 / 2000000000))
  bBox := ((10095046333 / 10000000000), (10095183779 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (2479059571 / 40960000000)
  costHi := (247929223 / 4096000000)
  pair12 := {
    gainLo := (67289797 / 50000000)
    gainHi := (134579959 / 100000000)
    shiftedGain := (1345799589 / 1000000000)
    lowerLo := (3254871943 / 5000000000)
    lowerHi := (3254921163 / 5000000000)
    upperLo := (14558308773 / 10000000000)
    upperHi := (3639619333 / 2500000000)
    trialLo := (6509842323 / 10000000000)
    trialHi := (1819788597 / 1250000000)
  }
  pair23 := {
    gainLo := (22753179 / 20000000)
    gainHi := (22753259 / 20000000)
    shiftedGain := (1137662949 / 1000000000)
    lowerLo := (3262407647 / 10000000000)
    lowerHi := (407811707 / 1250000000)
    upperLo := (2219484569 / 2500000000)
    upperHi := (554876919 / 625000000)
    trialLo := (3262493653 / 10000000000)
    trialHi := (8877938279 / 10000000000)
  }
  aBox := ((2583955311 / 5000000000), (103360443 / 200000000))
  bBox := ((5047591349 / 5000000000), (504766007 / 500000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (247929223 / 4096000000)
  costHi := (2479524889 / 40960000000)
  pair12 := {
    gainLo := (134579233 / 100000000)
    gainHi := (134579597 / 100000000)
    shiftedGain := (1345795969 / 1000000000)
    lowerLo := (1627411633 / 2500000000)
    lowerHi := (3254872349 / 5000000000)
    upperLo := (14558475943 / 10000000000)
    upperHi := (14558644037 / 10000000000)
    trialLo := (1301948939 / 2000000000)
    trialHi := (7279237973 / 5000000000)
  }
  pair23 := {
    gainLo := (56882749 / 50000000)
    gainHi := (56882949 / 50000000)
    shiftedGain := (1137658979 / 1000000000)
    lowerLo := (203895143 / 625000000)
    lowerHi := (652481659 / 2000000000)
    upperLo := (8878030007 / 10000000000)
    upperHi := (8878122433 / 10000000000)
    trialLo := (815602073 / 2500000000)
    trialHi := (887803001 / 1000000000)
  }
  aBox := ((1291950031 / 2500000000), (10335823 / 20000000))
  bBox := ((10095319059 / 10000000000), (2019091263 / 2000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (2479524889 / 40960000000)
  costHi := (619939387 / 10240000000)
  pair12 := {
    gainLo := (134578871 / 100000000)
    gainHi := (33644809 / 25000000)
    shiftedGain := (1345792359 / 1000000000)
    lowerLo := (650954891 / 1000000000)
    lowerHi := (406852959 / 625000000)
    upperLo := (14558642649 / 10000000000)
    upperHi := (7279405601 / 5000000000)
    trialLo := (6509647341 / 10000000000)
    trialHi := (3639660663 / 2500000000)
  }
  pair23 := {
    gainLo := (1137651 / 1000000)
    gainHi := (113765501 / 100000000)
    shiftedGain := (1137655009 / 1000000000)
    lowerLo := (3262236717 / 10000000000)
    lowerHi := (407790367 / 1250000000)
    upperLo := (8878121737 / 10000000000)
    upperHi := (8878214391 / 10000000000)
    trialLo := (3262322933 / 10000000000)
    trialHi := (443906087 / 500000000)
  }
  aBox := ((5167689339 / 10000000000), (5167801001 / 10000000000))
  bBox := ((5047727617 / 5000000000), (2523898211 / 2500000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (619939387 / 10240000000)
  costHi := (2479990207 / 40960000000)
  pair12 := {
    gainLo := (134578509 / 100000000)
    gainHi := (67289437 / 50000000)
    shiftedGain := (1345788739 / 1000000000)
    lowerLo := (1627362823 / 2500000000)
    lowerHi := (3254774861 / 5000000000)
    upperLo := (7279404907 / 5000000000)
    upperHi := (2911795673 / 2000000000)
    trialLo := (6509549719 / 10000000000)
    trialHi := (14558809817 / 10000000000)
  }
  pair23 := {
    gainLo := (113764703 / 100000000)
    gainHi := (113765103 / 100000000)
    shiftedGain := (1137651029 / 1000000000)
    lowerLo := (1631075681 / 5000000000)
    lowerHi := (652447473 / 2000000000)
    upperLo := (1775642739 / 2000000000)
    upperHi := (8878306117 / 10000000000)
    trialLo := (1631118681 / 5000000000)
    trialHi := (4439106849 / 5000000000)
  }
  aBox := ((1033515741 / 2000000000), (645961277 / 1250000000))
  bBox := ((10095591763 / 10000000000), (2523932297 / 2500000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (2479990207 / 40960000000)
  costHi := (1240111433 / 20480000000)
  pair12 := {
    gainLo := (33644537 / 25000000)
    gainHi := (8411157 / 6250000)
    shiftedGain := (1345785119 / 1000000000)
    lowerLo := (6509353947 / 10000000000)
    lowerHi := (813681513 / 1250000000)
    upperLo := (909936061 / 625000000)
    upperHi := (14559145063 / 10000000000)
    trialLo := (6509452101 / 10000000000)
    trialHi := (14558976979 / 10000000000)
  }
  pair23 := {
    gainLo := (56882153 / 50000000)
    gainHi := (56882353 / 50000000)
    shiftedGain := (1137647059 / 1000000000)
    lowerLo := (3262066009 / 10000000000)
    lowerHi := (326215201 / 1000000000)
    upperLo := (443915271 / 500000000)
    upperHi := (110979973 / 125000000)
    trialLo := (3262152007 / 10000000000)
    trialHi := (8878305423 / 10000000000)
  }
  aBox := ((2583734111 / 5000000000), (2583789791 / 5000000000))
  bBox := ((2523932027 / 2500000000), (2523966337 / 2500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (1240111433 / 20480000000)
  costHi := (99218221 / 1638400000)
  pair12 := {
    gainLo := (67288893 / 50000000)
    gainHi := (134578151 / 100000000)
    shiftedGain := (1345781509 / 1000000000)
    lowerLo := (1301851267 / 2000000000)
    lowerHi := (6509354759 / 10000000000)
    upperLo := (582365747 / 400000000)
    upperHi := (14559312221 / 10000000000)
    trialLo := (1627338689 / 2500000000)
    trialHi := (7279571839 / 5000000000)
  }
  pair23 := {
    gainLo := (113763909 / 100000000)
    gainHi := (113764309 / 100000000)
    shiftedGain := (1137643089 / 1000000000)
    lowerLo := (3261980657 / 10000000000)
    lowerHi := (3262066657 / 10000000000)
    upperLo := (8878397143 / 10000000000)
    upperHi := (221962239 / 250000000)
    trialLo := (1631033327 / 5000000000)
    trialHi := (4439198573 / 5000000000)
  }
  aBox := ((2583678799 / 5000000000), (5167469099 / 10000000000))
  bBox := ((10095864267 / 10000000000), (5048000841 / 5000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (99218221 / 1638400000)
  costHi := (310086023 / 5120000000)
  pair12 := {
    gainLo := (5383097 / 4000000)
    gainHi := (134577789 / 100000000)
    shiftedGain := (1345777889 / 1000000000)
    lowerLo := (6509158997 / 10000000000)
    lowerHi := (6509257147 / 10000000000)
    upperLo := (909956927 / 625000000)
    upperHi := (7279739457 / 5000000000)
    trialLo := (813657143 / 1250000000)
    trialHi := (2911862167 / 2000000000)
  }
  pair23 := {
    gainLo := (14220439 / 12500000)
    gainHi := (14220489 / 12500000)
    shiftedGain := (1137639119 / 1000000000)
    lowerLo := (815473827 / 2500000000)
    lowerHi := (652396261 / 2000000000)
    upperLo := (277452777 / 312500000)
    upperHi := (8878581279 / 10000000000)
    trialLo := (1630990651 / 5000000000)
    trialHi := (8878488867 / 10000000000)
  }
  aBox := ((2583623563 / 5000000000), (1291839619 / 2500000000))
  bBox := ((10096000601 / 10000000000), (1009613783 / 1000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (310086023 / 5120000000)
  costHi := (2480920843 / 40960000000)
  pair12 := {
    gainLo := (134577063 / 100000000)
    gainHi := (33644357 / 25000000)
    shiftedGain := (1345774279 / 1000000000)
    lowerLo := (6509061391 / 10000000000)
    lowerHi := (50852811 / 78125000)
    upperLo := (7279738763 / 5000000000)
    upperHi := (14559646067 / 10000000000)
    trialLo := (1301831961 / 2000000000)
    trialHi := (14559477529 / 10000000000)
  }
  pair23 := {
    gainLo := (56881557 / 50000000)
    gainHi := (22752703 / 20000000)
    shiftedGain := (1137635149 / 1000000000)
    lowerLo := (1630904873 / 5000000000)
    lowerHi := (815473989 / 2500000000)
    upperLo := (8878580583 / 10000000000)
    upperHi := (4439336613 / 5000000000)
    trialLo := (3261895953 / 10000000000)
    trialHi := (4439290293 / 5000000000)
  }
  aBox := ((322946023 / 625000000), (1291812001 / 2500000000))
  bBox := ((40384547 / 40000000), (10096274333 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (2480920843 / 40960000000)
  costHi := (992414869 / 16384000000)
  pair12 := {
    gainLo := (67288441 / 50000000)
    gainHi := (67288533 / 50000000)
    shiftedGain := (1345770659 / 1000000000)
    lowerLo := (650901259 / 1000000000)
    lowerHi := (6509062203 / 10000000000)
    upperLo := (7279822339 / 5000000000)
    upperHi := (7279864821 / 5000000000)
    trialLo := (32545311 / 50000000)
    trialHi := (14559644681 / 10000000000)
  }
  pair23 := {
    gainLo := (28440729 / 25000000)
    gainHi := (113763117 / 100000000)
    shiftedGain := (1137631169 / 1000000000)
    lowerLo := (163088359 / 500000000)
    lowerHi := (1630905197 / 5000000000)
    upperLo := (887867253 / 1000000000)
    upperHi := (1109839871 / 1250000000)
    trialLo := (3261810391 / 10000000000)
    trialHi := (8878672533 / 10000000000)
  }
  aBox := ((322942571 / 625000000), (1033427449 / 2000000000))
  bBox := ((10096273253 / 10000000000), (10096342403 / 10000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (992414869 / 16384000000)
  costHi := (1240576751 / 20480000000)
  pair12 := {
    gainLo := (134576701 / 100000000)
    gainHi := (26915377 / 20000000)
    shiftedGain := (1345768849 / 1000000000)
    lowerLo := (6508963789 / 10000000000)
    lowerHi := (3254506701 / 5000000000)
    upperLo := (7279864127 / 5000000000)
    upperHi := (14559813217 / 10000000000)
    trialLo := (6509013399 / 10000000000)
    trialHi := (14559728257 / 10000000000)
  }
  pair23 := {
    gainLo := (113762717 / 100000000)
    gainHi := (113762919 / 100000000)
    shiftedGain := (1137629189 / 1000000000)
    lowerLo := (8154311 / 25000000)
    lowerHi := (815441957 / 2500000000)
    upperLo := (138729973 / 156250000)
    upperHi := (8878764941 / 10000000000)
    trialLo := (130470713 / 400000000)
    trialHi := (355148731 / 400000000)
  }
  aBox := ((5167025761 / 10000000000), (2583541007 / 5000000000))
  bBox := ((5048170661 / 5000000000), (10096410651 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (1240576751 / 20480000000)
  costHi := (4962539663 / 81920000000)
  pair12 := {
    gainLo := (134576521 / 100000000)
    gainHi := (2102761 / 1562500)
    shiftedGain := (1345767039 / 1000000000)
    lowerLo := (6508915259 / 10000000000)
    lowerHi := (6508964601 / 10000000000)
    upperLo := (14559811829 / 10000000000)
    upperHi := (14559896329 / 10000000000)
    trialLo := (3254482299 / 5000000000)
    trialHi := (1819976479 / 1250000000)
  }
  pair23 := {
    gainLo := (113762519 / 100000000)
    gainHi := (711017 / 625000)
    shiftedGain := (1137627199 / 1000000000)
    lowerLo := (815420459 / 2500000000)
    lowerHi := (407715631 / 1250000000)
    upperLo := (1775752849 / 2000000000)
    upperHi := (8878810681 / 10000000000)
    trialLo := (652345009 / 2000000000)
    trialHi := (1109845531 / 1250000000)
  }
  aBox := ((5166970677 / 10000000000), (2583513319 / 5000000000))
  bBox := ((10096409571 / 10000000000), (10096478539 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (619008751 / 10240000000) (4962539663 / 81920000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells14
