import ItoPort.ShapeTwoWideCoverChecker

/-! Finite exact arithmetic for complete cost and normalized-state cells. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 32000000
namespace ItoPort.ShapeTwoWideCells38
open Switching Set ShapeTwoPairBoxChecker ShapeTwoWideCellChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoWideMarginBounds ShapeTwoWideWeightBounds

def pair12 : Data where
  gainLo := (5564659223 / 4000000000)
  gainHi := (34843381629 / 25000000000)
  shiftedGain := (1393735265159 / 1000000000000)
  lowerLo := (8192350081847 / 10000000000000)
  lowerHi := (4174472737817 / 5000000000000)
  upperLo := (11855576795469 / 10000000000000)
  upperHi := (241116091643 / 200000000000)
  trialLo := (8348945475631 / 10000000000000)
  trialHi := (740973549717 / 625000000000)

theorem valid12 : pair12.Valid 24 24 1 2 (17003 / 3200000) (141691 / 20000000) := by
  constructor <;> norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_0 : Cell := ⟨0, (1 / 8)⟩

theorem checked12_0 : cell12_0.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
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

theorem checked12_1 : cell12_1.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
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

def cell12_2 : Cell := ⟨(1 / 4), (3 / 8)⟩

theorem checked12_2 : cell12_2.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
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

def cell12_3 : Cell := ⟨(3 / 8), (1 / 2)⟩

theorem checked12_3 : cell12_3.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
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

def cell12_4 : Cell := ⟨(1 / 2), (3 / 4)⟩

theorem checked12_4 : cell12_4.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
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

def cell12_5 : Cell := ⟨(3 / 4), 1⟩

theorem checked12_5 : cell12_5.Valid pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell12_5]
  · left
    constructor
    · norm_num [cell12_5, pair12, stateBox]
    · norm_num [cell12_5, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover12 : SpatialCover pair12 24 24 1 2 3 (17003 / 3200000) (141691 / 20000000) 0 1 := by
  exact checked12_0.covers.trans (checked12_1.covers.trans (checked12_2.covers.trans (checked12_3.covers.trans (checked12_4.covers.trans (checked12_5.covers)))))

def pair23 : Data where
  gainLo := (11880933381 / 10000000000)
  gainHi := (14887226039 / 12500000000)
  shiftedGain := (1190978083119 / 1000000000000)
  lowerLo := (4651728990457 / 10000000000000)
  lowerHi := (4773777557789 / 10000000000000)
  upperLo := (3629668320927 / 5000000000000)
  upperHi := (1477617227579 / 2000000000000)
  trialLo := (2386888778893 / 5000000000000)
  trialHi := (7259336641857 / 10000000000000)

theorem valid23 : pair23.Valid 24 24 2 3 (17003 / 3200000) (141691 / 20000000) := by
  constructor <;> norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_0 : Cell := ⟨0, (1 / 8)⟩

theorem checked23_0 : cell23_0.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell23_0]
  · right
    norm_num [cell23_0, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_1 : Cell := ⟨(1 / 8), (1 / 4)⟩

theorem checked23_1 : cell23_1.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_2 : Cell := ⟨(1 / 4), (3 / 8)⟩

theorem checked23_2 : cell23_2.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_3 : Cell := ⟨(3 / 8), (7 / 16)⟩

theorem checked23_3 : cell23_3.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_4 : Cell := ⟨(7 / 16), (1 / 2)⟩

theorem checked23_4 : cell23_4.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_5 : Cell := ⟨(1 / 2), (9 / 16)⟩

theorem checked23_5 : cell23_5.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_6 : Cell := ⟨(9 / 16), (5 / 8)⟩

theorem checked23_6 : cell23_6.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_7 : Cell := ⟨(5 / 8), (11 / 16)⟩

theorem checked23_7 : cell23_7.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_8 : Cell := ⟨(11 / 16), (3 / 4)⟩

theorem checked23_8 : cell23_8.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_9 : Cell := ⟨(3 / 4), (25 / 32)⟩

theorem checked23_9 : cell23_9.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_10 : Cell := ⟨(25 / 32), (13 / 16)⟩

theorem checked23_10 : cell23_10.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_11 : Cell := ⟨(13 / 16), (27 / 32)⟩

theorem checked23_11 : cell23_11.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_12 : Cell := ⟨(27 / 32), (7 / 8)⟩

theorem checked23_12 : cell23_12.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_13 : Cell := ⟨(7 / 8), (29 / 32)⟩

theorem checked23_13 : cell23_13.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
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

def cell23_14 : Cell := ⟨(29 / 32), (15 / 16)⟩

theorem checked23_14 : cell23_14.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell23_14]
  · left
    constructor
    · norm_num [cell23_14, pair23, stateBox]
    · norm_num [cell23_14, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_15 : Cell := ⟨(15 / 16), (31 / 32)⟩

theorem checked23_15 : cell23_15.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell23_15]
  · left
    constructor
    · norm_num [cell23_15, pair23, stateBox]
    · norm_num [cell23_15, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_16 : Cell := ⟨(31 / 32), (63 / 64)⟩

theorem checked23_16 : cell23_16.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell23_16]
  · left
    constructor
    · norm_num [cell23_16, pair23, stateBox]
    · norm_num [cell23_16, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_17 : Cell := ⟨(63 / 64), 1⟩

theorem checked23_17 : cell23_17.Valid pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) := by
  constructor
  · norm_num [cell23_17]
  · left
    constructor
    · norm_num [cell23_17, pair23, stateBox]
    · norm_num [cell23_17, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover23 : SpatialCover pair23 24 24 2 3 1 (17003 / 3200000) (141691 / 20000000) 0 1 := by
  exact checked23_0.covers.trans (checked23_1.covers.trans (checked23_2.covers.trans (checked23_3.covers.trans (checked23_4.covers.trans (checked23_5.covers.trans (checked23_6.covers.trans (checked23_7.covers.trans (checked23_8.covers.trans (checked23_9.covers.trans (checked23_10.covers.trans (checked23_11.covers.trans (checked23_12.covers.trans (checked23_13.covers.trans (checked23_14.covers.trans (checked23_15.covers.trans (checked23_16.covers.trans (checked23_17.covers)))))))))))))))))

def row : ShapeTwoWideCoverChecker.Row := ⟨(17003 / 3200000), (141691 / 20000000), pair12, pair23⟩

theorem row_valid : row.Valid 24 24 := ⟨valid12, valid23, cover12, cover23⟩

theorem covered : ShapeTwoWideCoverChecker.Covered 24 24 (17003 / 3200000) (141691 / 20000000) := row_valid.covers

end ItoPort.ShapeTwoWideCells38
