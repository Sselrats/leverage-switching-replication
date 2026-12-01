import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells16
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (4968123479 / 81920000000)
  costHi := (2484178069 / 40960000000)
  pair12 := {
    gainLo := (134572003 / 100000000)
    gainHi := (67286093 / 50000000)
    shiftedGain := (1345721859 / 1000000000)
    lowerLo := (1301539481 / 2000000000)
    lowerHi := (6507746727 / 10000000000)
    upperLo := (1820237221 / 1250000000)
    upperHi := (14561982253 / 10000000000)
    trialLo := (1626936681 / 2500000000)
    trialHi := (14561897771 / 10000000000)
  }
  pair23 := {
    gainLo := (28439389 / 25000000)
    gainHi := (113757757 / 100000000)
    shiftedGain := (1137577569 / 1000000000)
    lowerLo := (81515377 / 250000000)
    lowerHi := (3260658281 / 10000000000)
    upperLo := (8879910603 / 10000000000)
    upperHi := (4439978513 / 5000000000)
    trialLo := (1630329139 / 5000000000)
    trialHi := (4439955303 / 5000000000)
  }
  aBox := ((1033117903 / 2000000000), (5165645441 / 10000000000))
  bBox := ((10098111933 / 10000000000), (2524545217 / 2500000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (2484178069 / 40960000000)
  costHi := (4968588797 / 81920000000)
  pair12 := {
    gainLo := (67285911 / 50000000)
    gainHi := (67286003 / 50000000)
    shiftedGain := (1345720059 / 1000000000)
    lowerLo := (3253824313 / 5000000000)
    lowerHi := (813462277 / 1250000000)
    upperLo := (2912396173 / 2000000000)
    upperHi := (14562065811 / 10000000000)
    trialLo := (6507698213 / 10000000000)
    trialHi := (3640495217 / 2500000000)
  }
  pair23 := {
    gainLo := (113757357 / 100000000)
    gainHi := (113757559 / 100000000)
    shiftedGain := (1137575589 / 1000000000)
    lowerLo := (3260572313 / 10000000000)
    lowerHi := (203788483 / 625000000)
    upperLo := (8879956331 / 10000000000)
    upperHi := (1110000373 / 1250000000)
    trialLo := (130424629 / 400000000)
    trialHi := (4439978167 / 5000000000)
  }
  aBox := ((206621367 / 400000000), (5165590391 / 10000000000))
  bBox := ((2524544947 / 2500000000), (252456227 / 250000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (4968588797 / 81920000000)
  costHi := (310551341 / 5120000000)
  pair12 := {
    gainLo := (134571641 / 100000000)
    gainHi := (5382873 / 4000000)
    shiftedGain := (1345718249 / 1000000000)
    lowerLo := (6507599847 / 10000000000)
    lowerHi := (6507649437 / 10000000000)
    upperLo := (14562064423 / 10000000000)
    upperHi := (14562149369 / 10000000000)
    trialLo := (3253824717 / 5000000000)
    trialHi := (7281032213 / 5000000000)
  }
  pair23 := {
    gainLo := (113757159 / 100000000)
    gainHi := (1421967 / 1250000)
    shiftedGain := (1137573599 / 1000000000)
    lowerLo := (3260529761 / 10000000000)
    lowerHi := (3260572961 / 10000000000)
    upperLo := (555000143 / 625000000)
    upperHi := (888004871 / 1000000000)
    trialLo := (1630286479 / 5000000000)
    trialHi := (8880002291 / 10000000000)
  }
  aBox := ((2582739491 / 5000000000), (5165535051 / 10000000000))
  bBox := ((1262281 / 1250000), (1262289639 / 1250000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (310551341 / 5120000000)
  costHi := (993810823 / 16384000000)
  pair12 := {
    gainLo := (134571461 / 100000000)
    gainHi := (33642911 / 25000000)
    shiftedGain := (1345716439 / 1000000000)
    lowerLo := (6507551339 / 10000000000)
    lowerHi := (3253800329 / 5000000000)
    upperLo := (14562147981 / 10000000000)
    upperHi := (910139529 / 625000000)
    trialLo := (1301520131 / 2000000000)
    trialHi := (910134249 / 625000000)
  }
  pair23 := {
    gainLo := (113756961 / 100000000)
    gainHi := (56878581 / 50000000)
    shiftedGain := (1137571619 / 1000000000)
    lowerLo := (3260487209 / 10000000000)
    lowerHi := (3260530409 / 10000000000)
    upperLo := (4440024007 / 5000000000)
    upperHi := (2220023609 / 2500000000)
    trialLo := (1630265203 / 5000000000)
    trialHi := (8880048017 / 10000000000)
  }
  aBox := ((80709749 / 156250000), (2582739929 / 5000000000))
  bBox := ((39446547 / 39062500), (10098384963 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (993810823 / 16384000000)
  costHi := (2484643387 / 40960000000)
  pair12 := {
    gainLo := (1682141 / 1250000)
    gainHi := (16821433 / 12500000)
    shiftedGain := (1345714639 / 1000000000)
    lowerLo := (3253751281 / 5000000000)
    lowerHi := (130151043 / 200000000)
    upperLo := (3640557769 / 2500000000)
    upperHi := (14562316021 / 10000000000)
    trialLo := (6507552147 / 10000000000)
    trialHi := (14562231079 / 10000000000)
  }
  pair23 := {
    gainLo := (56878381 / 50000000)
    gainHi := (28439241 / 25000000)
    shiftedGain := (1137569639 / 1000000000)
    lowerLo := (815111111 / 2500000000)
    lowerHi := (3260487857 / 10000000000)
    upperLo := (444004687 / 500000000)
    upperHi := (8880140391 / 10000000000)
    trialLo := (1630243927 / 5000000000)
    trialHi := (8880093743 / 10000000000)
  }
  aBox := ((25826843 / 50000000), (1291356203 / 2500000000))
  bBox := ((10098383883 / 10000000000), (10098453171 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (2484643387 / 40960000000)
  costHi := (4969519433 / 81920000000)
  pair12 := {
    gainLo := (134571099 / 100000000)
    gainHi := (134571283 / 100000000)
    shiftedGain := (1345712829 / 1000000000)
    lowerLo := (3253726893 / 5000000000)
    lowerHi := (6507503373 / 10000000000)
    upperLo := (14562314633 / 10000000000)
    upperHi := (1820299947 / 1250000000)
    trialLo := (650750337 / 1000000000)
    trialHi := (3640578659 / 2500000000)
  }
  pair23 := {
    gainLo := (28439141 / 25000000)
    gainHi := (22751353 / 20000000)
    shiftedGain := (1137567649 / 1000000000)
    lowerLo := (3260401893 / 10000000000)
    lowerHi := (3260445091 / 10000000000)
    upperLo := (555008731 / 625000000)
    upperHi := (2220046529 / 2500000000)
    trialLo := (101888909 / 312500000)
    trialHi := (8880139699 / 10000000000)
  }
  aBox := ((5165313411 / 10000000000), (1291342369 / 2500000000))
  bBox := ((10098452091 / 10000000000), (10098521199 / 10000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (4969519433 / 81920000000)
  costHi := (1242438023 / 20480000000)
  pair12 := {
    gainLo := (134570919 / 100000000)
    gainHi := (67285551 / 50000000)
    shiftedGain := (1345711019 / 1000000000)
    lowerLo := (40671283 / 62500000)
    lowerHi := (6507454597 / 10000000000)
    upperLo := (14562398189 / 10000000000)
    upperHi := (1456248267 / 1000000000)
    trialLo := (3253727297 / 5000000000)
    trialHi := (910149887 / 625000000)
  }
  pair23 := {
    gainLo := (22751273 / 20000000)
    gainHi := (113756567 / 100000000)
    shiftedGain := (1137565669 / 1000000000)
    lowerLo := (407544891 / 1250000000)
    lowerHi := (3260402541 / 10000000000)
    upperLo := (444009271 / 500000000)
    upperHi := (8880232071 / 10000000000)
    trialLo := (1630201269 / 5000000000)
    trialHi := (8880185423 / 10000000000)
  }
  aBox := ((5165258223 / 10000000000), (5165314287 / 10000000000))
  bBox := ((10098520119 / 10000000000), (403943569 / 400000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (1242438023 / 20480000000)
  costHi := (4969984751 / 81920000000)
  pair12 := {
    gainLo := (67285369 / 50000000)
    gainHi := (67285461 / 50000000)
    shiftedGain := (1345709219 / 1000000000)
    lowerLo := (1301471301 / 2000000000)
    lowerHi := (6507406091 / 10000000000)
    upperLo := (7281240641 / 5000000000)
    upperHi := (582502649 / 400000000)
    trialLo := (813425761 / 1250000000)
    trialHi := (2912496257 / 2000000000)
  }
  pair23 := {
    gainLo := (113756167 / 100000000)
    gainHi := (7109773 / 6250000)
    shiftedGain := (1137563679 / 1000000000)
    lowerLo := (3260316579 / 10000000000)
    lowerHi := (101886243 / 312500000)
    upperLo := (71041851 / 80000000)
    upperHi := (4440138897 / 5000000000)
    trialLo := (3260359773 / 10000000000)
    trialHi := (4440115689 / 5000000000)
  }
  aBox := ((5165203037 / 10000000000), (51652591 / 100000000))
  bBox := ((2019717629 / 2000000000), (40394629 / 40000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (4969984751 / 81920000000)
  costHi := (9940202161 / 163840000000)
  pair12 := {
    gainLo := (16821331 / 12500000)
    gainHi := (134570741 / 100000000)
    shiftedGain := (1345707409 / 1000000000)
    lowerLo := (6507332253 / 10000000000)
    lowerHi := (1626839329 / 2500000000)
    upperLo := (14562564837 / 10000000000)
    upperHi := (14562607771 / 10000000000)
    trialLo := (6507357313 / 10000000000)
    trialHi := (364064121 / 250000000)
  }
  pair23 := {
    gainLo := (28439017 / 25000000)
    gainHi := (11375617 / 10000000)
    shiftedGain := (1137561699 / 1000000000)
    lowerLo := (407536913 / 1250000000)
    lowerHi := (1630158613 / 5000000000)
    upperLo := (4440138549 / 5000000000)
    upperHi := (555018791 / 625000000)
    trialLo := (3260317223 / 10000000000)
    trialHi := (8880277101 / 10000000000)
  }
  aBox := ((5165175517 / 10000000000), (5165203913 / 10000000000))
  bBox := ((1009865617 / 1000000000), (10098691173 / 10000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (9940202161 / 163840000000)
  costHi := (497021741 / 8192000000)
  pair12 := {
    gainLo := (134570557 / 100000000)
    gainHi := (134570651 / 100000000)
    shiftedGain := (1345706509 / 1000000000)
    lowerLo := (6507307731 / 10000000000)
    lowerHi := (813416633 / 1250000000)
    upperLo := (14562606383 / 10000000000)
    upperHi := (14562649779 / 10000000000)
    trialLo := (6507333061 / 10000000000)
    trialHi := (7281303193 / 5000000000)
  }
  pair23 := {
    gainLo := (1777437 / 1562500)
    gainHi := (113756071 / 100000000)
    shiftedGain := (1137560709 / 1000000000)
    lowerLo := (652054763 / 2000000000)
    lowerHi := (203768497 / 625000000)
    upperLo := (222007499 / 250000000)
    upperHi := (2220080937 / 2500000000)
    trialLo := (3260295949 / 10000000000)
    trialHi := (8880299963 / 10000000000)
  }
  aBox := ((2582573853 / 5000000000), (5165176393 / 10000000000))
  bBox := ((10098690093 / 10000000000), (10098725453 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (497021741 / 8192000000)
  costHi := (9940667479 / 163840000000)
  pair12 := {
    gainLo := (134570467 / 100000000)
    gainHi := (420533 / 312500)
    shiftedGain := (1345705599 / 1000000000)
    lowerLo := (6507283479 / 10000000000)
    lowerHi := (6507308543 / 10000000000)
    upperLo := (14562648391 / 10000000000)
    upperHi := (582507653 / 400000000)
    trialLo := (325365427 / 500000000)
    trialHi := (7281324197 / 5000000000)
  }
  pair23 := {
    gainLo := (113755869 / 100000000)
    gainHi := (113755971 / 100000000)
    shiftedGain := (1137559709 / 1000000000)
    lowerLo := (163012627 / 500000000)
    lowerHi := (1630137231 / 5000000000)
    upperLo := (2220080763 / 2500000000)
    upperHi := (8880346609 / 10000000000)
    trialLo := (3260274459 / 10000000000)
    trialHi := (1776064611 / 2000000000)
  }
  aBox := ((5165120187 / 10000000000), (5165148583 / 10000000000))
  bBox := ((5049362187 / 5000000000), (3231603 / 3200000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (9940667479 / 163840000000)
  costHi := (4970450069 / 81920000000)
  pair12 := {
    gainLo := (134570377 / 100000000)
    gainHi := (13457047 / 10000000)
    shiftedGain := (1345704699 / 1000000000)
    lowerLo := (1626814807 / 2500000000)
    lowerHi := (6507284291 / 10000000000)
    upperLo := (14562689937 / 10000000000)
    upperHi := (1456273287 / 1000000000)
    trialLo := (101676317 / 156250000)
    trialHi := (728134497 / 500000000)
  }
  pair23 := {
    gainLo := (11375577 / 10000000)
    gainHi := (3554871 / 3125000)
    shiftedGain := (1137558719 / 1000000000)
    lowerLo := (1630115633 / 5000000000)
    lowerHi := (815063297 / 2500000000)
    upperLo := (8880345913 / 10000000000)
    upperHi := (888036947 / 1000000000)
    trialLo := (652050637 / 2000000000)
    trialHi := (2220086479 / 2500000000)
  }
  aBox := ((1291273167 / 2500000000), (5165121063 / 10000000000))
  bBox := ((2019751659 / 2000000000), (631174581 / 625000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (4970450069 / 81920000000)
  costHi := (9941132797 / 163840000000)
  pair12 := {
    gainLo := (67285143 / 50000000)
    gainHi := (6728519 / 5000000)
    shiftedGain := (1345703799 / 1000000000)
    lowerLo := (6507234707 / 10000000000)
    lowerHi := (6507260039 / 10000000000)
    upperLo := (7281365741 / 5000000000)
    upperHi := (7281387439 / 5000000000)
    trialLo := (1626815009 / 2500000000)
    trialHi := (2912546297 / 2000000000)
  }
  pair23 := {
    gainLo := (113755671 / 100000000)
    gainHi := (113755773 / 100000000)
    shiftedGain := (1137557729 / 1000000000)
    lowerLo := (407526249 / 1250000000)
    lowerHi := (1630115957 / 5000000000)
    upperLo := (4440184387 / 5000000000)
    upperHi := (8880392331 / 10000000000)
    trialLo := (3260231911 / 10000000000)
    trialHi := (8880368777 / 10000000000)
  }
  aBox := ((1291266251 / 2500000000), (1033018709 / 2000000000))
  bBox := ((10098792217 / 10000000000), (10098827397 / 10000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (9941132797 / 163840000000)
  costHi := (621335341 / 10240000000)
  pair12 := {
    gainLo := (33642549 / 25000000)
    gainHi := (134570289 / 100000000)
    shiftedGain := (1345702889 / 1000000000)
    lowerLo := (1301442091 / 2000000000)
    lowerHi := (3253617759 / 5000000000)
    upperLo := (1456277349 / 1000000000)
    upperHi := (14562816423 / 10000000000)
    trialLo := (1301447103 / 2000000000)
    trialHi := (14562773493 / 10000000000)
  }
  pair23 := {
    gainLo := (113755571 / 100000000)
    gainHi := (56877837 / 50000000)
    shiftedGain := (1137556739 / 1000000000)
    lowerLo := (3260188503 / 10000000000)
    lowerHi := (40752633 / 125000000)
    upperLo := (1776078327 / 2000000000)
    upperHi := (8880415423 / 10000000000)
    trialLo := (3260210637 / 10000000000)
    trialHi := (4440195819 / 5000000000)
  }
  aBox := ((258251867 / 500000000), (129126647 / 250000000))
  bBox := ((10098826317 / 10000000000), (10098861497 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (621335341 / 10240000000)
  costHi := (1988319623 / 32768000000)
  pair12 := {
    gainLo := (67285053 / 50000000)
    gainHi := (134570199 / 100000000)
    shiftedGain := (1345701989 / 1000000000)
    lowerLo := (1626796551 / 2500000000)
    lowerHi := (6507211267 / 10000000000)
    upperLo := (2912563007 / 2000000000)
    upperHi := (910178623 / 625000000)
    trialLo := (12709397 / 19531250)
    trialHi := (7281407519 / 5000000000)
  }
  pair23 := {
    gainLo := (7109717 / 6250000)
    gainHi := (56877787 / 50000000)
    shiftedGain := (1137555739 / 1000000000)
    lowerLo := (3260167229 / 10000000000)
    lowerHi := (3260189151 / 10000000000)
    upperLo := (8880414727 / 10000000000)
    upperHi := (8880438283 / 10000000000)
    trialLo := (815047287 / 2500000000)
    trialHi := (888041473 / 1000000000)
  }
  aBox := ((2582504911 / 5000000000), (5165038217 / 10000000000))
  bBox := ((10098860417 / 10000000000), (10098895417 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (1988319623 / 32768000000)
  costHi := (4970915387 / 81920000000)
  pair12 := {
    gainLo := (26914003 / 20000000)
    gainHi := (134570109 / 100000000)
    shiftedGain := (1345701089 / 1000000000)
    lowerLo := (1626790421 / 2500000000)
    lowerHi := (813398377 / 1250000000)
    upperLo := (14562856581 / 10000000000)
    upperHi := (582515999 / 400000000)
    trialLo := (6507187013 / 10000000000)
    trialHi := (1820357073 / 1250000000)
  }
  pair23 := {
    gainLo := (113755373 / 100000000)
    gainHi := (4550219 / 4000000)
    shiftedGain := (1137554749 / 1000000000)
    lowerLo := (652029191 / 2000000000)
    lowerHi := (3260167877 / 10000000000)
    upperLo := (2220109397 / 2500000000)
    upperHi := (1110057643 / 1250000000)
    trialLo := (1630083937 / 5000000000)
    trialHi := (8880437591 / 10000000000)
  }
  aBox := ((5164982159 / 10000000000), (5165010699 / 10000000000))
  bBox := ((5049447169 / 5000000000), (10098929517 / 10000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (4970915387 / 81920000000)
  costHi := (9942063433 / 163840000000)
  pair12 := {
    gainLo := (5382797 / 4000000)
    gainHi := (67285009 / 50000000)
    shiftedGain := (1345700179 / 1000000000)
    lowerLo := (6507137433 / 10000000000)
    lowerHi := (1301432499 / 2000000000)
    upperLo := (14562898587 / 10000000000)
    upperHi := (182036769 / 125000000)
    trialLo := (1626790623 / 2500000000)
    trialHi := (1456289859 / 1000000000)
  }
  pair23 := {
    gainLo := (56877637 / 50000000)
    gainHi := (7109711 / 6250000)
    shiftedGain := (1137553759 / 1000000000)
    lowerLo := (1630062341 / 5000000000)
    lowerHi := (3260146603 / 10000000000)
    upperLo := (277514389 / 312500000)
    upperHi := (2220121001 / 2500000000)
    trialLo := (16300733 / 50000000)
    trialHi := (8880460451 / 10000000000)
  }
  aBox := ((2582477321 / 5000000000), (1032996607 / 2000000000))
  bBox := ((10098928437 / 10000000000), (10098963437 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (9942063433 / 163840000000)
  costHi := (2485574023 / 40960000000)
  pair12 := {
    gainLo := (26913967 / 20000000)
    gainHi := (16821241 / 12500000)
    shiftedGain := (1345699279 / 1000000000)
    lowerLo := (6507113183 / 10000000000)
    lowerHi := (1301427649 / 2000000000)
    upperLo := (3640735033 / 2500000000)
    upperHi := (2912596613 / 2000000000)
    trialLo := (3253569121 / 5000000000)
    trialHi := (2912588027 / 2000000000)
  }
  pair23 := {
    gainLo := (4550207 / 4000000)
    gainHi := (113755277 / 100000000)
    shiftedGain := (1137552769 / 1000000000)
    lowerLo := (203756463 / 625000000)
    lowerHi := (3260125329 / 10000000000)
    upperLo := (2220120827 / 2500000000)
    upperHi := (555031679 / 625000000)
    trialLo := (1630062663 / 5000000000)
    trialHi := (8880483311 / 10000000000)
  }
  aBox := ((41319417 / 80000000), (2582477759 / 5000000000))
  bBox := ((10098962357 / 10000000000), (2524749339 / 2500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (2485574023 / 40960000000)
  costHi := (9942528751 / 163840000000)
  pair12 := {
    gainLo := (8410609 / 6250000)
    gainHi := (67284919 / 50000000)
    shiftedGain := (1345698379 / 1000000000)
    lowerLo := (6507088663 / 10000000000)
    lowerHi := (3253556997 / 5000000000)
    upperLo := (14562981677 / 10000000000)
    upperHi := (14563025071 / 10000000000)
    trialLo := (6507113991 / 10000000000)
    trialHi := (182037271 / 125000000)
  }
  pair23 := {
    gainLo := (4550203 / 4000000)
    gainHi := (56877589 / 50000000)
    shiftedGain := (1137551779 / 1000000000)
    lowerLo := (2546939 / 7812500)
    lowerHi := (407513007 / 1250000000)
    upperLo := (8880506169 / 10000000000)
    upperHi := (1776105991 / 2000000000)
    trialLo := (3260104053 / 10000000000)
    trialHi := (2220126543 / 2500000000)
  }
  aBox := ((5164899317 / 10000000000), (5164928001 / 10000000000))
  bBox := ((2524749069 / 2500000000), (5049515817 / 5000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (9942528751 / 163840000000)
  costHi := (994276141 / 16384000000)
  pair12 := {
    gainLo := (67284827 / 50000000)
    gainHi := (134569747 / 100000000)
    shiftedGain := (1345697469 / 1000000000)
    lowerLo := (6507064413 / 10000000000)
    lowerHi := (3253544737 / 5000000000)
    upperLo := (3640755921 / 2500000000)
    upperHi := (1820383327 / 1250000000)
    trialLo := (6507089471 / 10000000000)
    trialHi := (14563023687 / 10000000000)
  }
  pair23 := {
    gainLo := (3554843 / 3125000)
    gainHi := (56877539 / 50000000)
    shiftedGain := (1137550779 / 1000000000)
    lowerLo := (3260060647 / 10000000000)
    lowerHi := (407510321 / 1250000000)
    upperLo := (444026463 / 500000000)
    upperHi := (1776110563 / 2000000000)
    trialLo := (652016513 / 2000000000)
    trialHi := (8880529263 / 10000000000)
  }
  aBox := ((5164871801 / 10000000000), (2582450097 / 5000000000))
  bBox := ((5049515277 / 5000000000), (10099065553 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (994276141 / 16384000000)
  costHi := (9942994069 / 163840000000)
  pair12 := {
    gainLo := (33642391 / 25000000)
    gainHi := (134569657 / 100000000)
    shiftedGain := (1345696569 / 1000000000)
    lowerLo := (6507040163 / 10000000000)
    lowerHi := (813383153 / 1250000000)
    upperLo := (3640766307 / 2500000000)
    upperHi := (45509713 / 31250000)
    trialLo := (6507065221 / 10000000000)
    trialHi := (14563065231 / 10000000000)
  }
  pair23 := {
    gainLo := (113754877 / 100000000)
    gainHi := (113754979 / 100000000)
    shiftedGain := (1137549789 / 1000000000)
    lowerLo := (3260039373 / 10000000000)
    lowerHi := (1630030647 / 5000000000)
    upperLo := (222013803 / 250000000)
    upperHi := (355223027 / 400000000)
    trialLo := (3260061291 / 10000000000)
    trialHi := (8880552123 / 10000000000)
  }
  aBox := ((1032968857 / 2000000000), (5164872677 / 10000000000))
  bBox := ((10099064473 / 10000000000), (10099099471 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (9942994069 / 163840000000)
  costHi := (1242903341 / 20480000000)
  pair12 := {
    gainLo := (134569473 / 100000000)
    gainHi := (134569567 / 100000000)
    shiftedGain := (1345695669 / 1000000000)
    lowerLo := (1626753911 / 2500000000)
    lowerHi := (3253520487 / 5000000000)
    upperLo := (14563106773 / 10000000000)
    upperHi := (7281575083 / 5000000000)
    trialLo := (6507040971 / 10000000000)
    trialHi := (1820388347 / 1250000000)
  }
  pair23 := {
    gainLo := (56877389 / 50000000)
    gainHi := (88871 / 78125)
    shiftedGain := (1137548799 / 1000000000)
    lowerLo := (32600181 / 100000000)
    lowerHi := (3260040021 / 10000000000)
    upperLo := (444028749 / 500000000)
    upperHi := (1776119707 / 2000000000)
    trialLo := (1630020009 / 5000000000)
    trialHi := (8880574983 / 10000000000)
  }
  aBox := ((322801039 / 625000000), (5164845161 / 10000000000))
  bBox := ((10099098391 / 10000000000), (78899481 / 78125000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (1242903341 / 20480000000)
  costHi := (9943459387 / 163840000000)
  pair12 := {
    gainLo := (134569383 / 100000000)
    gainHi := (33642369 / 25000000)
    shiftedGain := (1345694759 / 1000000000)
    lowerLo := (3253495697 / 5000000000)
    lowerHi := (1301403291 / 2000000000)
    upperLo := (14563148779 / 10000000000)
    upperHi := (1456319171 / 1000000000)
    trialLo := (1626754113 / 2500000000)
    trialHi := (7281574391 / 5000000000)
  }
  pair23 := {
    gainLo := (113754679 / 100000000)
    gainHi := (113754781 / 100000000)
    shiftedGain := (1137547809 / 1000000000)
    lowerLo := (3259996827 / 10000000000)
    lowerHi := (815004687 / 2500000000)
    upperLo := (8880597839 / 10000000000)
    upperHi := (1776124279 / 2000000000)
    trialLo := (652003749 / 2000000000)
    trialHi := (4440298921 / 5000000000)
  }
  aBox := ((1291197277 / 2500000000), (2065927 / 4000000))
  bBox := ((10099132489 / 10000000000), (5049583743 / 5000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (9943459387 / 163840000000)
  costHi := (4971846023 / 81920000000)
  pair12 := {
    gainLo := (134569293 / 100000000)
    gainHi := (67284693 / 50000000)
    shiftedGain := (1345693859 / 1000000000)
    lowerLo := (1301393429 / 2000000000)
    lowerHi := (3253496103 / 5000000000)
    upperLo := (14563190323 / 10000000000)
    upperHi := (7281616627 / 5000000000)
    trialLo := (6506992203 / 10000000000)
    trialHi := (7281595163 / 5000000000)
  }
  pair23 := {
    gainLo := (113754579 / 100000000)
    gainHi := (56877341 / 50000000)
    shiftedGain := (1137546819 / 1000000000)
    lowerLo := (162998767 / 500000000)
    lowerHi := (130399899 / 400000000)
    upperLo := (8880620699 / 10000000000)
    upperHi := (1776128897 / 2000000000)
    trialLo := (101874921 / 312500000)
    trialHi := (4440310351 / 5000000000)
  }
  aBox := ((645595181 / 1250000000), (1032957997 / 2000000000))
  bBox := ((5049583203 / 5000000000), (10099201583 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (4968123479 / 81920000000) (4971846023 / 81920000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells16
