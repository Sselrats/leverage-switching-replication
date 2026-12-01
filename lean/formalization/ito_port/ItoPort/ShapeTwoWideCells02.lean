import ItoPort.ShapeTwoWideCoverChecker

/-! Finite exact arithmetic for complete cost and normalized-state cells. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 32000000
namespace ItoPort.ShapeTwoWideCells02
open Switching Set ShapeTwoPairBoxChecker ShapeTwoWideCellChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoWideMarginBounds ShapeTwoWideWeightBounds

def pair12 : Data where
  gainLo := (140599418239 / 100000000000)
  gainHi := (140599559031 / 100000000000)
  shiftedGain := (1405995590309 / 1000000000000)
  lowerLo := (4973244310863 / 5000000000000)
  lowerHi := (99498155051 / 100000000000)
  upperLo := (2010070591521 / 2000000000000)
  upperHi := (2513425739953 / 2500000000000)
  trialLo := (9949815505097 / 10000000000000)
  trialHi := (1256294119701 / 1250000000000)

theorem valid12 : pair12.Valid 24 24 1 2 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor <;> norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_0 : Cell := ⟨0, (1 / 32)⟩

theorem checked12_0 : cell12_0.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_0]
  · right
    norm_num [cell12_0, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_1 : Cell := ⟨(1 / 32), (1 / 16)⟩

theorem checked12_1 : cell12_1.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_1]
  · right
    norm_num [cell12_1, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_2 : Cell := ⟨(1 / 16), (3 / 32)⟩

theorem checked12_2 : cell12_2.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell12_3 : Cell := ⟨(3 / 32), (1 / 8)⟩

theorem checked12_3 : cell12_3.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell12_4 : Cell := ⟨(1 / 8), (5 / 32)⟩

theorem checked12_4 : cell12_4.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell12_5 : Cell := ⟨(5 / 32), (3 / 16)⟩

theorem checked12_5 : cell12_5.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell12_6 : Cell := ⟨(3 / 16), (7 / 32)⟩

theorem checked12_6 : cell12_6.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_6]
  · left
    constructor
    · norm_num [cell12_6, pair12, stateBox]
    · norm_num [cell12_6, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_7 : Cell := ⟨(7 / 32), (1 / 4)⟩

theorem checked12_7 : cell12_7.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_7]
  · left
    constructor
    · norm_num [cell12_7, pair12, stateBox]
    · norm_num [cell12_7, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_8 : Cell := ⟨(1 / 4), (9 / 32)⟩

theorem checked12_8 : cell12_8.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_8]
  · left
    constructor
    · norm_num [cell12_8, pair12, stateBox]
    · norm_num [cell12_8, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_9 : Cell := ⟨(9 / 32), (5 / 16)⟩

theorem checked12_9 : cell12_9.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_9]
  · left
    constructor
    · norm_num [cell12_9, pair12, stateBox]
    · norm_num [cell12_9, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_10 : Cell := ⟨(5 / 16), (11 / 32)⟩

theorem checked12_10 : cell12_10.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_10]
  · left
    constructor
    · norm_num [cell12_10, pair12, stateBox]
    · norm_num [cell12_10, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_11 : Cell := ⟨(11 / 32), (3 / 8)⟩

theorem checked12_11 : cell12_11.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_11]
  · left
    constructor
    · norm_num [cell12_11, pair12, stateBox]
    · norm_num [cell12_11, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_12 : Cell := ⟨(3 / 8), (13 / 32)⟩

theorem checked12_12 : cell12_12.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_12]
  · left
    constructor
    · norm_num [cell12_12, pair12, stateBox]
    · norm_num [cell12_12, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_13 : Cell := ⟨(13 / 32), (7 / 16)⟩

theorem checked12_13 : cell12_13.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_13]
  · left
    constructor
    · norm_num [cell12_13, pair12, stateBox]
    · norm_num [cell12_13, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_14 : Cell := ⟨(7 / 16), (15 / 32)⟩

theorem checked12_14 : cell12_14.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_14]
  · left
    constructor
    · norm_num [cell12_14, pair12, stateBox]
    · norm_num [cell12_14, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_15 : Cell := ⟨(15 / 32), (1 / 2)⟩

theorem checked12_15 : cell12_15.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_15]
  · left
    constructor
    · norm_num [cell12_15, pair12, stateBox]
    · norm_num [cell12_15, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_16 : Cell := ⟨(1 / 2), (17 / 32)⟩

theorem checked12_16 : cell12_16.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_16]
  · left
    constructor
    · norm_num [cell12_16, pair12, stateBox]
    · norm_num [cell12_16, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_17 : Cell := ⟨(17 / 32), (9 / 16)⟩

theorem checked12_17 : cell12_17.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_17]
  · left
    constructor
    · norm_num [cell12_17, pair12, stateBox]
    · norm_num [cell12_17, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_18 : Cell := ⟨(9 / 16), (19 / 32)⟩

theorem checked12_18 : cell12_18.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_18]
  · left
    constructor
    · norm_num [cell12_18, pair12, stateBox]
    · norm_num [cell12_18, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_19 : Cell := ⟨(19 / 32), (5 / 8)⟩

theorem checked12_19 : cell12_19.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_19]
  · left
    constructor
    · norm_num [cell12_19, pair12, stateBox]
    · norm_num [cell12_19, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_20 : Cell := ⟨(5 / 8), (21 / 32)⟩

theorem checked12_20 : cell12_20.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_20]
  · left
    constructor
    · norm_num [cell12_20, pair12, stateBox]
    · norm_num [cell12_20, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_21 : Cell := ⟨(21 / 32), (11 / 16)⟩

theorem checked12_21 : cell12_21.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_21]
  · left
    constructor
    · norm_num [cell12_21, pair12, stateBox]
    · norm_num [cell12_21, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_22 : Cell := ⟨(11 / 16), (23 / 32)⟩

theorem checked12_22 : cell12_22.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_22]
  · left
    constructor
    · norm_num [cell12_22, pair12, stateBox]
    · norm_num [cell12_22, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_23 : Cell := ⟨(23 / 32), (3 / 4)⟩

theorem checked12_23 : cell12_23.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_23]
  · left
    constructor
    · norm_num [cell12_23, pair12, stateBox]
    · norm_num [cell12_23, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_24 : Cell := ⟨(3 / 4), (25 / 32)⟩

theorem checked12_24 : cell12_24.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_24]
  · left
    constructor
    · norm_num [cell12_24, pair12, stateBox]
    · norm_num [cell12_24, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_25 : Cell := ⟨(25 / 32), (13 / 16)⟩

theorem checked12_25 : cell12_25.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_25]
  · left
    constructor
    · norm_num [cell12_25, pair12, stateBox]
    · norm_num [cell12_25, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_26 : Cell := ⟨(13 / 16), (27 / 32)⟩

theorem checked12_26 : cell12_26.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_26]
  · left
    constructor
    · norm_num [cell12_26, pair12, stateBox]
    · norm_num [cell12_26, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_27 : Cell := ⟨(27 / 32), (7 / 8)⟩

theorem checked12_27 : cell12_27.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_27]
  · left
    constructor
    · norm_num [cell12_27, pair12, stateBox]
    · norm_num [cell12_27, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_28 : Cell := ⟨(7 / 8), (29 / 32)⟩

theorem checked12_28 : cell12_28.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_28]
  · left
    constructor
    · norm_num [cell12_28, pair12, stateBox]
    · norm_num [cell12_28, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_29 : Cell := ⟨(29 / 32), (15 / 16)⟩

theorem checked12_29 : cell12_29.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_29]
  · left
    constructor
    · norm_num [cell12_29, pair12, stateBox]
    · norm_num [cell12_29, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_30 : Cell := ⟨(15 / 16), (31 / 32)⟩

theorem checked12_30 : cell12_30.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_30]
  · left
    constructor
    · norm_num [cell12_30, pair12, stateBox]
    · norm_num [cell12_30, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell12_31 : Cell := ⟨(31 / 32), 1⟩

theorem checked12_31 : cell12_31.Valid pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell12_31]
  · left
    constructor
    · norm_num [cell12_31, pair12, stateBox]
    · norm_num [cell12_31, pair12, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover12 : SpatialCover pair12 24 24 1 2 3 (665977 / 5242880000000) (403833 / 2621440000000) 0 1 := by
  exact checked12_0.covers.trans (checked12_1.covers.trans (checked12_2.covers.trans (checked12_3.covers.trans (checked12_4.covers.trans (checked12_5.covers.trans (checked12_6.covers.trans (checked12_7.covers.trans (checked12_8.covers.trans (checked12_9.covers.trans (checked12_10.covers.trans (checked12_11.covers.trans (checked12_12.covers.trans (checked12_13.covers.trans (checked12_14.covers.trans (checked12_15.covers.trans (checked12_16.covers.trans (checked12_17.covers.trans (checked12_18.covers.trans (checked12_19.covers.trans (checked12_20.covers.trans (checked12_21.covers.trans (checked12_22.covers.trans (checked12_23.covers.trans (checked12_24.covers.trans (checked12_25.covers.trans (checked12_26.covers.trans (checked12_27.covers.trans (checked12_28.covers.trans (checked12_29.covers.trans (checked12_30.covers.trans (checked12_31.covers)))))))))))))))))))))))))))))))

def pair23 : Data where
  gainLo := (15059546341 / 12500000000)
  gainHi := (24095305859 / 20000000000)
  shiftedGain := (1204765292949 / 1000000000000)
  lowerLo := (5961881299497 / 10000000000000)
  lowerHi := (5964254217369 / 10000000000000)
  upperLo := (3017887099543 / 5000000000000)
  upperHi := (6038151016509 / 10000000000000)
  trialLo := (2982127108683 / 5000000000000)
  trialHi := (6035774199089 / 10000000000000)

theorem valid23 : pair23.Valid 24 24 2 3 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor <;> norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_0 : Cell := ⟨0, (1 / 64)⟩

theorem checked23_0 : cell23_0.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_0]
  · right
    norm_num [cell23_0, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_1 : Cell := ⟨(1 / 64), (1 / 32)⟩

theorem checked23_1 : cell23_1.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_1]
  · right
    norm_num [cell23_1, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_2 : Cell := ⟨(1 / 32), (3 / 64)⟩

theorem checked23_2 : cell23_2.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_2]
  · right
    norm_num [cell23_2, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_3 : Cell := ⟨(3 / 64), (1 / 16)⟩

theorem checked23_3 : cell23_3.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_4 : Cell := ⟨(1 / 16), (5 / 64)⟩

theorem checked23_4 : cell23_4.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_5 : Cell := ⟨(5 / 64), (3 / 32)⟩

theorem checked23_5 : cell23_5.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_6 : Cell := ⟨(3 / 32), (7 / 64)⟩

theorem checked23_6 : cell23_6.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_7 : Cell := ⟨(7 / 64), (1 / 8)⟩

theorem checked23_7 : cell23_7.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_8 : Cell := ⟨(1 / 8), (9 / 64)⟩

theorem checked23_8 : cell23_8.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_9 : Cell := ⟨(9 / 64), (5 / 32)⟩

theorem checked23_9 : cell23_9.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_10 : Cell := ⟨(5 / 32), (11 / 64)⟩

theorem checked23_10 : cell23_10.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_11 : Cell := ⟨(11 / 64), (3 / 16)⟩

theorem checked23_11 : cell23_11.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_12 : Cell := ⟨(3 / 16), (13 / 64)⟩

theorem checked23_12 : cell23_12.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_13 : Cell := ⟨(13 / 64), (7 / 32)⟩

theorem checked23_13 : cell23_13.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_14 : Cell := ⟨(7 / 32), (15 / 64)⟩

theorem checked23_14 : cell23_14.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_15 : Cell := ⟨(15 / 64), (1 / 4)⟩

theorem checked23_15 : cell23_15.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_16 : Cell := ⟨(1 / 4), (17 / 64)⟩

theorem checked23_16 : cell23_16.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_17 : Cell := ⟨(17 / 64), (9 / 32)⟩

theorem checked23_17 : cell23_17.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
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

def cell23_18 : Cell := ⟨(9 / 32), (19 / 64)⟩

theorem checked23_18 : cell23_18.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_18]
  · left
    constructor
    · norm_num [cell23_18, pair23, stateBox]
    · norm_num [cell23_18, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_19 : Cell := ⟨(19 / 64), (5 / 16)⟩

theorem checked23_19 : cell23_19.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_19]
  · left
    constructor
    · norm_num [cell23_19, pair23, stateBox]
    · norm_num [cell23_19, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_20 : Cell := ⟨(5 / 16), (21 / 64)⟩

theorem checked23_20 : cell23_20.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_20]
  · left
    constructor
    · norm_num [cell23_20, pair23, stateBox]
    · norm_num [cell23_20, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_21 : Cell := ⟨(21 / 64), (11 / 32)⟩

theorem checked23_21 : cell23_21.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_21]
  · left
    constructor
    · norm_num [cell23_21, pair23, stateBox]
    · norm_num [cell23_21, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_22 : Cell := ⟨(11 / 32), (23 / 64)⟩

theorem checked23_22 : cell23_22.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_22]
  · left
    constructor
    · norm_num [cell23_22, pair23, stateBox]
    · norm_num [cell23_22, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_23 : Cell := ⟨(23 / 64), (3 / 8)⟩

theorem checked23_23 : cell23_23.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_23]
  · left
    constructor
    · norm_num [cell23_23, pair23, stateBox]
    · norm_num [cell23_23, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_24 : Cell := ⟨(3 / 8), (25 / 64)⟩

theorem checked23_24 : cell23_24.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_24]
  · left
    constructor
    · norm_num [cell23_24, pair23, stateBox]
    · norm_num [cell23_24, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_25 : Cell := ⟨(25 / 64), (13 / 32)⟩

theorem checked23_25 : cell23_25.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_25]
  · left
    constructor
    · norm_num [cell23_25, pair23, stateBox]
    · norm_num [cell23_25, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_26 : Cell := ⟨(13 / 32), (27 / 64)⟩

theorem checked23_26 : cell23_26.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_26]
  · left
    constructor
    · norm_num [cell23_26, pair23, stateBox]
    · norm_num [cell23_26, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_27 : Cell := ⟨(27 / 64), (7 / 16)⟩

theorem checked23_27 : cell23_27.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_27]
  · left
    constructor
    · norm_num [cell23_27, pair23, stateBox]
    · norm_num [cell23_27, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_28 : Cell := ⟨(7 / 16), (29 / 64)⟩

theorem checked23_28 : cell23_28.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_28]
  · left
    constructor
    · norm_num [cell23_28, pair23, stateBox]
    · norm_num [cell23_28, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_29 : Cell := ⟨(29 / 64), (15 / 32)⟩

theorem checked23_29 : cell23_29.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_29]
  · left
    constructor
    · norm_num [cell23_29, pair23, stateBox]
    · norm_num [cell23_29, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_30 : Cell := ⟨(15 / 32), (31 / 64)⟩

theorem checked23_30 : cell23_30.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_30]
  · left
    constructor
    · norm_num [cell23_30, pair23, stateBox]
    · norm_num [cell23_30, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_31 : Cell := ⟨(31 / 64), (1 / 2)⟩

theorem checked23_31 : cell23_31.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_31]
  · left
    constructor
    · norm_num [cell23_31, pair23, stateBox]
    · norm_num [cell23_31, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_32 : Cell := ⟨(1 / 2), (33 / 64)⟩

theorem checked23_32 : cell23_32.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_32]
  · left
    constructor
    · norm_num [cell23_32, pair23, stateBox]
    · norm_num [cell23_32, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_33 : Cell := ⟨(33 / 64), (17 / 32)⟩

theorem checked23_33 : cell23_33.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_33]
  · left
    constructor
    · norm_num [cell23_33, pair23, stateBox]
    · norm_num [cell23_33, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_34 : Cell := ⟨(17 / 32), (35 / 64)⟩

theorem checked23_34 : cell23_34.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_34]
  · left
    constructor
    · norm_num [cell23_34, pair23, stateBox]
    · norm_num [cell23_34, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_35 : Cell := ⟨(35 / 64), (9 / 16)⟩

theorem checked23_35 : cell23_35.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_35]
  · left
    constructor
    · norm_num [cell23_35, pair23, stateBox]
    · norm_num [cell23_35, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_36 : Cell := ⟨(9 / 16), (37 / 64)⟩

theorem checked23_36 : cell23_36.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_36]
  · left
    constructor
    · norm_num [cell23_36, pair23, stateBox]
    · norm_num [cell23_36, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_37 : Cell := ⟨(37 / 64), (19 / 32)⟩

theorem checked23_37 : cell23_37.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_37]
  · left
    constructor
    · norm_num [cell23_37, pair23, stateBox]
    · norm_num [cell23_37, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_38 : Cell := ⟨(19 / 32), (39 / 64)⟩

theorem checked23_38 : cell23_38.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_38]
  · left
    constructor
    · norm_num [cell23_38, pair23, stateBox]
    · norm_num [cell23_38, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_39 : Cell := ⟨(39 / 64), (5 / 8)⟩

theorem checked23_39 : cell23_39.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_39]
  · left
    constructor
    · norm_num [cell23_39, pair23, stateBox]
    · norm_num [cell23_39, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_40 : Cell := ⟨(5 / 8), (41 / 64)⟩

theorem checked23_40 : cell23_40.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_40]
  · left
    constructor
    · norm_num [cell23_40, pair23, stateBox]
    · norm_num [cell23_40, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_41 : Cell := ⟨(41 / 64), (21 / 32)⟩

theorem checked23_41 : cell23_41.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_41]
  · left
    constructor
    · norm_num [cell23_41, pair23, stateBox]
    · norm_num [cell23_41, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_42 : Cell := ⟨(21 / 32), (43 / 64)⟩

theorem checked23_42 : cell23_42.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_42]
  · left
    constructor
    · norm_num [cell23_42, pair23, stateBox]
    · norm_num [cell23_42, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_43 : Cell := ⟨(43 / 64), (11 / 16)⟩

theorem checked23_43 : cell23_43.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_43]
  · left
    constructor
    · norm_num [cell23_43, pair23, stateBox]
    · norm_num [cell23_43, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_44 : Cell := ⟨(11 / 16), (45 / 64)⟩

theorem checked23_44 : cell23_44.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_44]
  · left
    constructor
    · norm_num [cell23_44, pair23, stateBox]
    · norm_num [cell23_44, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_45 : Cell := ⟨(45 / 64), (23 / 32)⟩

theorem checked23_45 : cell23_45.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_45]
  · left
    constructor
    · norm_num [cell23_45, pair23, stateBox]
    · norm_num [cell23_45, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_46 : Cell := ⟨(23 / 32), (47 / 64)⟩

theorem checked23_46 : cell23_46.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_46]
  · left
    constructor
    · norm_num [cell23_46, pair23, stateBox]
    · norm_num [cell23_46, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_47 : Cell := ⟨(47 / 64), (3 / 4)⟩

theorem checked23_47 : cell23_47.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_47]
  · left
    constructor
    · norm_num [cell23_47, pair23, stateBox]
    · norm_num [cell23_47, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_48 : Cell := ⟨(3 / 4), (49 / 64)⟩

theorem checked23_48 : cell23_48.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_48]
  · left
    constructor
    · norm_num [cell23_48, pair23, stateBox]
    · norm_num [cell23_48, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_49 : Cell := ⟨(49 / 64), (25 / 32)⟩

theorem checked23_49 : cell23_49.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_49]
  · left
    constructor
    · norm_num [cell23_49, pair23, stateBox]
    · norm_num [cell23_49, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_50 : Cell := ⟨(25 / 32), (51 / 64)⟩

theorem checked23_50 : cell23_50.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_50]
  · left
    constructor
    · norm_num [cell23_50, pair23, stateBox]
    · norm_num [cell23_50, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_51 : Cell := ⟨(51 / 64), (13 / 16)⟩

theorem checked23_51 : cell23_51.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_51]
  · left
    constructor
    · norm_num [cell23_51, pair23, stateBox]
    · norm_num [cell23_51, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_52 : Cell := ⟨(13 / 16), (53 / 64)⟩

theorem checked23_52 : cell23_52.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_52]
  · left
    constructor
    · norm_num [cell23_52, pair23, stateBox]
    · norm_num [cell23_52, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_53 : Cell := ⟨(53 / 64), (27 / 32)⟩

theorem checked23_53 : cell23_53.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_53]
  · left
    constructor
    · norm_num [cell23_53, pair23, stateBox]
    · norm_num [cell23_53, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_54 : Cell := ⟨(27 / 32), (55 / 64)⟩

theorem checked23_54 : cell23_54.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_54]
  · left
    constructor
    · norm_num [cell23_54, pair23, stateBox]
    · norm_num [cell23_54, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_55 : Cell := ⟨(55 / 64), (7 / 8)⟩

theorem checked23_55 : cell23_55.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_55]
  · left
    constructor
    · norm_num [cell23_55, pair23, stateBox]
    · norm_num [cell23_55, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_56 : Cell := ⟨(7 / 8), (57 / 64)⟩

theorem checked23_56 : cell23_56.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_56]
  · left
    constructor
    · norm_num [cell23_56, pair23, stateBox]
    · norm_num [cell23_56, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_57 : Cell := ⟨(57 / 64), (29 / 32)⟩

theorem checked23_57 : cell23_57.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_57]
  · left
    constructor
    · norm_num [cell23_57, pair23, stateBox]
    · norm_num [cell23_57, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_58 : Cell := ⟨(29 / 32), (59 / 64)⟩

theorem checked23_58 : cell23_58.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_58]
  · left
    constructor
    · norm_num [cell23_58, pair23, stateBox]
    · norm_num [cell23_58, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_59 : Cell := ⟨(59 / 64), (15 / 16)⟩

theorem checked23_59 : cell23_59.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_59]
  · left
    constructor
    · norm_num [cell23_59, pair23, stateBox]
    · norm_num [cell23_59, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_60 : Cell := ⟨(15 / 16), (61 / 64)⟩

theorem checked23_60 : cell23_60.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_60]
  · left
    constructor
    · norm_num [cell23_60, pair23, stateBox]
    · norm_num [cell23_60, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_61 : Cell := ⟨(61 / 64), (31 / 32)⟩

theorem checked23_61 : cell23_61.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_61]
  · left
    constructor
    · norm_num [cell23_61, pair23, stateBox]
    · norm_num [cell23_61, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_62 : Cell := ⟨(31 / 32), (63 / 64)⟩

theorem checked23_62 : cell23_62.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_62]
  · left
    constructor
    · norm_num [cell23_62, pair23, stateBox]
    · norm_num [cell23_62, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def cell23_63 : Cell := ⟨(63 / 64), 1⟩

theorem checked23_63 : cell23_63.Valid pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) := by
  constructor
  · norm_num [cell23_63]
  · left
    constructor
    · norm_num [cell23_63, pair23, stateBox]
    · norm_num [cell23_63, pair23, Data.gainBox, Data.lowerBox, stateBox, errorBound, slopeBound,
      curveBoxLower, curveBoxUpper, inversePart, gapBoxLower, rewardGap, GeneratorIdentity.reward,
      weightBox, partialAreaLower, partialAreaUpper, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.poly, ThetaPolynomial.term,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem cover23 : SpatialCover pair23 24 24 2 3 1 (665977 / 5242880000000) (403833 / 2621440000000) 0 1 := by
  exact checked23_0.covers.trans (checked23_1.covers.trans (checked23_2.covers.trans (checked23_3.covers.trans (checked23_4.covers.trans (checked23_5.covers.trans (checked23_6.covers.trans (checked23_7.covers.trans (checked23_8.covers.trans (checked23_9.covers.trans (checked23_10.covers.trans (checked23_11.covers.trans (checked23_12.covers.trans (checked23_13.covers.trans (checked23_14.covers.trans (checked23_15.covers.trans (checked23_16.covers.trans (checked23_17.covers.trans (checked23_18.covers.trans (checked23_19.covers.trans (checked23_20.covers.trans (checked23_21.covers.trans (checked23_22.covers.trans (checked23_23.covers.trans (checked23_24.covers.trans (checked23_25.covers.trans (checked23_26.covers.trans (checked23_27.covers.trans (checked23_28.covers.trans (checked23_29.covers.trans (checked23_30.covers.trans (checked23_31.covers.trans (checked23_32.covers.trans (checked23_33.covers.trans (checked23_34.covers.trans (checked23_35.covers.trans (checked23_36.covers.trans (checked23_37.covers.trans (checked23_38.covers.trans (checked23_39.covers.trans (checked23_40.covers.trans (checked23_41.covers.trans (checked23_42.covers.trans (checked23_43.covers.trans (checked23_44.covers.trans (checked23_45.covers.trans (checked23_46.covers.trans (checked23_47.covers.trans (checked23_48.covers.trans (checked23_49.covers.trans (checked23_50.covers.trans (checked23_51.covers.trans (checked23_52.covers.trans (checked23_53.covers.trans (checked23_54.covers.trans (checked23_55.covers.trans (checked23_56.covers.trans (checked23_57.covers.trans (checked23_58.covers.trans (checked23_59.covers.trans (checked23_60.covers.trans (checked23_61.covers.trans (checked23_62.covers.trans (checked23_63.covers)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def row : ShapeTwoWideCoverChecker.Row := ⟨(665977 / 5242880000000), (403833 / 2621440000000), pair12, pair23⟩

theorem row_valid : row.Valid 24 24 := ⟨valid12, valid23, cover12, cover23⟩

theorem covered : ShapeTwoWideCoverChecker.Covered 24 24 (665977 / 5242880000000) (403833 / 2621440000000) := row_valid.covers

end ItoPort.ShapeTwoWideCells02
