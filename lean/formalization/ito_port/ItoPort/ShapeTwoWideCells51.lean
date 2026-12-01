import ItoPort.ShapeTwoWideCoverChecker

/-! Finite exact arithmetic for complete cost and normalized-state cells. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 32000000
namespace ItoPort.ShapeTwoWideCells51
open Switching Set ShapeTwoPairBoxChecker ShapeTwoWideCellChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoWideMarginBounds ShapeTwoWideWeightBounds

def pair12 : Data where
  gainLo := (34678749509 / 25000000000)
  gainHi := (138742109267 / 100000000000)
  shiftedGain := (1387421092669 / 1000000000000)
  lowerLo := (7974832338739 / 10000000000000)
  lowerHi := (3994337371947 / 5000000000000)
  upperLo := (6161765948069 / 5000000000000)
  upperHi := (12342036292127 / 10000000000000)
  trialLo := (7988674743891 / 10000000000000)
  trialHi := (12323531896141 / 10000000000000)

theorem valid12 : pair12.Valid 24 24 1 2 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor <;> norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_0 : Cell := ⟨0, (1 / 8)⟩

theorem checked12_0 : cell12_0.Valid pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell12_0]
  · right
    norm_num [cell12_0, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_1 : Cell := ⟨(1 / 8), (1 / 4)⟩

theorem checked12_1 : cell12_1.Valid pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell12_1]
  · left
    constructor
    · norm_num [cell12_1, pair12, stateBox]
    · norm_num [cell12_1, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_2 : Cell := ⟨(1 / 4), (1 / 2)⟩

theorem checked12_2 : cell12_2.Valid pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell12_2]
  · left
    constructor
    · norm_num [cell12_2, pair12, stateBox]
    · norm_num [cell12_2, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_3 : Cell := ⟨(1 / 2), (3 / 4)⟩

theorem checked12_3 : cell12_3.Valid pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell12_3]
  · left
    constructor
    · norm_num [cell12_3, pair12, stateBox]
    · norm_num [cell12_3, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_4 : Cell := ⟨(3 / 4), 1⟩

theorem checked12_4 : cell12_4.Valid pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell12_4]
  · left
    constructor
    · norm_num [cell12_4, pair12, stateBox]
    · norm_num [cell12_4, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover12 : SpatialCover pair12 24 24 1 2 3 (6376069 / 640000000) (3258879 / 320000000) 0 1 := by
  exact checked12_0.covers.trans (checked12_1.covers.trans (checked12_2.covers.trans (checked12_3.covers.trans (checked12_4.covers))))

def pair23 : Data where
  gainLo := (5917960753 / 5000000000)
  gainHi := (29597398141 / 25000000000)
  shiftedGain := (1183895925639 / 1000000000000)
  lowerLo := (4480374905489 / 10000000000000)
  lowerHi := (4491344162993 / 10000000000000)
  upperLo := (755807224853 / 1000000000000)
  upperHi := (378486465901 / 500000000000)
  trialLo := (449134416299 / 1000000000000)
  trialHi := (7558072248533 / 10000000000000)

theorem valid23 : pair23.Valid 24 24 2 3 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor <;> norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_0 : Cell := ⟨0, (1 / 4)⟩

theorem checked23_0 : cell23_0.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_0]
  · right
    norm_num [cell23_0, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_1 : Cell := ⟨(1 / 4), (3 / 8)⟩

theorem checked23_1 : cell23_1.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_1]
  · left
    constructor
    · norm_num [cell23_1, pair23, stateBox]
    · norm_num [cell23_1, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_2 : Cell := ⟨(3 / 8), (1 / 2)⟩

theorem checked23_2 : cell23_2.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_2]
  · left
    constructor
    · norm_num [cell23_2, pair23, stateBox]
    · norm_num [cell23_2, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_3 : Cell := ⟨(1 / 2), (5 / 8)⟩

theorem checked23_3 : cell23_3.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_3]
  · left
    constructor
    · norm_num [cell23_3, pair23, stateBox]
    · norm_num [cell23_3, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_4 : Cell := ⟨(5 / 8), (11 / 16)⟩

theorem checked23_4 : cell23_4.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_4]
  · left
    constructor
    · norm_num [cell23_4, pair23, stateBox]
    · norm_num [cell23_4, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_5 : Cell := ⟨(11 / 16), (3 / 4)⟩

theorem checked23_5 : cell23_5.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_5]
  · left
    constructor
    · norm_num [cell23_5, pair23, stateBox]
    · norm_num [cell23_5, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_6 : Cell := ⟨(3 / 4), (13 / 16)⟩

theorem checked23_6 : cell23_6.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_6]
  · left
    constructor
    · norm_num [cell23_6, pair23, stateBox]
    · norm_num [cell23_6, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_7 : Cell := ⟨(13 / 16), (7 / 8)⟩

theorem checked23_7 : cell23_7.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_7]
  · left
    constructor
    · norm_num [cell23_7, pair23, stateBox]
    · norm_num [cell23_7, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_8 : Cell := ⟨(7 / 8), (29 / 32)⟩

theorem checked23_8 : cell23_8.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_8]
  · left
    constructor
    · norm_num [cell23_8, pair23, stateBox]
    · norm_num [cell23_8, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_9 : Cell := ⟨(29 / 32), (15 / 16)⟩

theorem checked23_9 : cell23_9.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_9]
  · left
    constructor
    · norm_num [cell23_9, pair23, stateBox]
    · norm_num [cell23_9, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_10 : Cell := ⟨(15 / 16), (61 / 64)⟩

theorem checked23_10 : cell23_10.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_10]
  · left
    constructor
    · norm_num [cell23_10, pair23, stateBox]
    · norm_num [cell23_10, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_11 : Cell := ⟨(61 / 64), (31 / 32)⟩

theorem checked23_11 : cell23_11.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_11]
  · left
    constructor
    · norm_num [cell23_11, pair23, stateBox]
    · norm_num [cell23_11, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_12 : Cell := ⟨(31 / 32), (63 / 64)⟩

theorem checked23_12 : cell23_12.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_12]
  · left
    constructor
    · norm_num [cell23_12, pair23, stateBox]
    · norm_num [cell23_12, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_13 : Cell := ⟨(63 / 64), 1⟩

theorem checked23_13 : cell23_13.Valid pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) := by
  constructor
  · norm_num [cell23_13]
  · left
    constructor
    · norm_num [cell23_13, pair23, stateBox]
    · norm_num [cell23_13, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover23 : SpatialCover pair23 24 24 2 3 1 (6376069 / 640000000) (3258879 / 320000000) 0 1 := by
  exact checked23_0.covers.trans (checked23_1.covers.trans (checked23_2.covers.trans (checked23_3.covers.trans (checked23_4.covers.trans (checked23_5.covers.trans (checked23_6.covers.trans (checked23_7.covers.trans (checked23_8.covers.trans (checked23_9.covers.trans (checked23_10.covers.trans (checked23_11.covers.trans (checked23_12.covers.trans (checked23_13.covers)))))))))))))

def row : ShapeTwoWideCoverChecker.Row := ⟨(6376069 / 640000000), (3258879 / 320000000), pair12, pair23⟩

theorem row_valid : row.Valid 24 24 := ⟨valid12, valid23, cover12, cover23⟩

theorem covered : ShapeTwoWideCoverChecker.Covered 24 24 (6376069 / 640000000) (3258879 / 320000000) := row_valid.covers

end ItoPort.ShapeTwoWideCells51
