import ItoPort.ShapeTwoSuccessorDataProjection
import ItoPort.ShapeTwoResidualBounds
import ItoPort.ShapeTwoSuccessorMonotoneChecker

/-!
# Exact rational NN slope boxes on the successor cost interval

All finite inequalities are checked by `norm_num`. The external mesh producer
only proposes rational endpoints; no numerical report is a proof premise.
-/

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
namespace ItoPort.ShapeTwoSuccessorMonotoneData
open Switching Set ShapeTwoIntervalKernel ShapeTwoCurveBounds FourThresholdRootBoxes
open ShapeTwoPairBoxChecker ShapeTwoSuccessorDataTools

namespace Cell0

def costLo : ℝ := (38 / 625)
def costHi : ℝ := (309 / 5000)

def pair12 : Data where
  gainLo := (1344990383 / 1000000000)
  gainHi := (336405989 / 250000000)
  shiftedGain := (84101497 / 62500000)
  lowerLo := (6488097227 / 10000000000)
  lowerHi := (1626277329 / 2500000000)
  upperLo := (14566416637 / 10000000000)
  upperHi := (291912339 / 200000000)
  trialLo := (6505109257 / 10000000000)
  trialHi := (7283208367 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1136774309 / 1000000000)
  gainHi := (284367509 / 250000000)
  shiftedGain := (71091877 / 62500000)
  lowerLo := (1621716613 / 5000000000)
  lowerHi := (3258347909 / 10000000000)
  upperLo := (8882393263 / 10000000000)
  upperHi := (8898417221 / 10000000000)
  trialLo := (1629173931 / 5000000000)
  trialHi := (1776478663 / 2000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := pair12.gainHi + pair23.gainHi - 1

def outer : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2571700763 / 5000000000) (2581327727 / 5000000000) (10101797857 / 10000000000) (10125555631 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [PairCost.meanReward, gainLo, gainHi, pair12, pair23])
    (by norm_num)
    (by norm_num [gainLo, gainHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

theorem orders : pair23.lowerHi < outer.lowerLo ∧ outer.lowerHi < pair12.lowerLo ∧
    pair12.lowerHi < pair23.upperLo ∧ pair23.upperHi < outer.upperLo ∧
    outer.upperHi < pair12.upperLo := by
  norm_num [pair12, pair23, outer]

theorem slope_positive_numeric :
    0 < 2 * durationLower 24 24 outer.lowerHi pair12.upperLo *
        durationLower 24 24 pair23.lowerHi pair23.upperLo -
      2 * durationUpper 24 24 pair23.lowerLo outer.lowerHi *
        durationUpper 24 24 pair12.lowerLo pair12.upperHi -
      durationUpper 24 24 pair12.lowerLo pair12.upperHi *
        durationUpper 24 24 pair23.lowerLo pair23.upperHi := by
  norm_num [pair12, pair23, outer, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  outer := outer
  root_order := orders
  ratios := by norm_num [pair12, pair23, outer]
  lower23_nonneg := by norm_num [pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  slope := slope_positive_numeric

end Cell0

namespace Cell1

def costLo : ℝ := (309 / 5000)
def costHi : ℝ := (319 / 5000)

def pair12 : Data where
  gainLo := (671867579 / 500000000)
  gainHi := (336247601 / 250000000)
  shiftedGain := (840619 / 625000)
  lowerLo := (6454672637 / 10000000000)
  lowerHi := (3244048897 / 5000000000)
  upperLo := (14595615979 / 10000000000)
  upperHi := (3663313359 / 2500000000)
  trialLo := (811012217 / 1250000000)
  trialHi := (3648904019 / 2500000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (567698417 / 500000000)
  gainHi := (113677433 / 100000000)
  shiftedGain := (568387163 / 500000000)
  lowerLo := (3214068773 / 10000000000)
  lowerHi := (40542921 / 125000000)
  upperLo := (8898416733 / 10000000000)
  upperHi := (8929950023 / 10000000000)
  trialLo := (3243433633 / 10000000000)
  trialHi := (556151049 / 625000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := pair12.gainHi + pair23.gainHi - 1

def outer : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2552865727 / 5000000000) (5143402137 / 10000000000) (5062777439 / 5000000000) (2034429879 / 2000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [PairCost.meanReward, gainLo, gainHi, pair12, pair23])
    (by norm_num)
    (by norm_num [gainLo, gainHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

theorem orders : pair23.lowerHi < outer.lowerLo ∧ outer.lowerHi < pair12.lowerLo ∧
    pair12.lowerHi < pair23.upperLo ∧ pair23.upperHi < outer.upperLo ∧
    outer.upperHi < pair12.upperLo := by
  norm_num [pair12, pair23, outer]

theorem slope_positive_numeric :
    0 < 2 * durationLower 24 24 outer.lowerHi pair12.upperLo *
        durationLower 24 24 pair23.lowerHi pair23.upperLo -
      2 * durationUpper 24 24 pair23.lowerLo outer.lowerHi *
        durationUpper 24 24 pair12.lowerLo pair12.upperHi -
      durationUpper 24 24 pair12.lowerLo pair12.upperHi *
        durationUpper 24 24 pair23.lowerLo pair23.upperHi := by
  norm_num [pair12, pair23, outer, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  outer := outer
  root_order := orders
  ratios := by norm_num [pair12, pair23, outer]
  lower23_nonneg := by norm_num [pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  slope := slope_positive_numeric

end Cell1

namespace Cell2

def costLo : ℝ := (319 / 5000)
def costHi : ℝ := (339 / 5000)

def pair12 : Data where
  gainLo := (670635027 / 500000000)
  gainHi := (1343735179 / 1000000000)
  shiftedGain := (53749407 / 40000000)
  lowerLo := (6390072507 / 10000000000)
  lowerHi := (3227336599 / 5000000000)
  upperLo := (14653252469 / 10000000000)
  upperHi := (14765655349 / 10000000000)
  trialLo := (6454673141 / 10000000000)
  trialHi := (7326626283 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (226539037 / 200000000)
  gainHi := (227079371 / 200000000)
  shiftedGain := (1135396851 / 1000000000)
  lowerLo := (1578542127 / 5000000000)
  lowerHi := (401758653 / 1250000000)
  upperLo := (8929949539 / 10000000000)
  upperHi := (8991077101 / 10000000000)
  trialLo := (3214069177 / 10000000000)
  trialHi := (892994959 / 1000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := pair12.gainHi + pair23.gainHi - 1

def outer : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2516744587 / 5000000000) (638216507 / 1250000000) (10172148651 / 10000000000) (10261918919 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [PairCost.meanReward, gainLo, gainHi, pair12, pair23])
    (by norm_num)
    (by norm_num [gainLo, gainHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

theorem orders : pair23.lowerHi < outer.lowerLo ∧ outer.lowerHi < pair12.lowerLo ∧
    pair12.lowerHi < pair23.upperLo ∧ pair23.upperHi < outer.upperLo ∧
    outer.upperHi < pair12.upperLo := by
  norm_num [pair12, pair23, outer]

theorem slope_positive_numeric :
    0 < 2 * durationLower 24 24 outer.lowerHi pair12.upperLo *
        durationLower 24 24 pair23.lowerHi pair23.upperLo -
      2 * durationUpper 24 24 pair23.lowerLo outer.lowerHi *
        durationUpper 24 24 pair12.lowerLo pair12.upperHi -
      durationUpper 24 24 pair12.lowerLo pair12.upperHi *
        durationUpper 24 24 pair23.lowerLo pair23.upperHi := by
  norm_num [pair12, pair23, outer, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  outer := outer
  root_order := orders
  ratios := by norm_num [pair12, pair23, outer]
  lower23_nonneg := by norm_num [pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  slope := slope_positive_numeric

end Cell2

namespace Cell3

def costLo : ℝ := (339 / 5000)
def costHi : ℝ := (379 / 5000)

def pair12 : Data where
  gainLo := (1336505941 / 1000000000)
  gainHi := (53650803 / 40000000)
  shiftedGain := (1341270071 / 1000000000)
  lowerLo := (6268871613 / 10000000000)
  lowerHi := (199689783 / 312500000)
  upperLo := (1476565439 / 1000000000)
  upperHi := (3745050887 / 2500000000)
  trialLo := (6390073 / 10000000)
  trialHi := (7382827243 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (112748787 / 100000000)
  gainHi := (566347603 / 500000000)
  shiftedGain := (566347601 / 500000000)
  lowerLo := (3049322943 / 10000000000)
  lowerHi := (3157084699 / 10000000000)
  upperLo := (71928613 / 80000000)
  upperHi := (9106391791 / 10000000000)
  trialLo := (3157084653 / 10000000000)
  trialHi := (359643067 / 400000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := pair12.gainHi + pair23.gainHi - 1

def outer : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4899742199 / 10000000000) (2516744879 / 5000000000) (10261918193 / 10000000000) (5214771683 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [PairCost.meanReward, gainLo, gainHi, pair12, pair23])
    (by norm_num)
    (by norm_num [gainLo, gainHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

theorem orders : pair23.lowerHi < outer.lowerLo ∧ outer.lowerHi < pair12.lowerLo ∧
    pair12.lowerHi < pair23.upperLo ∧ pair23.upperHi < outer.upperLo ∧
    outer.upperHi < pair12.upperLo := by
  norm_num [pair12, pair23, outer]

theorem slope_positive_numeric :
    0 < 2 * durationLower 24 24 outer.lowerHi pair12.upperLo *
        durationLower 24 24 pair23.lowerHi pair23.upperLo -
      2 * durationUpper 24 24 pair23.lowerLo outer.lowerHi *
        durationUpper 24 24 pair12.lowerLo pair12.upperHi -
      durationUpper 24 24 pair12.lowerLo pair12.upperHi *
        durationUpper 24 24 pair23.lowerLo pair23.upperHi := by
  norm_num [pair12, pair23, outer, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  outer := outer
  root_order := orders
  ratios := by norm_num [pair12, pair23, outer]
  lower23_nonneg := by norm_num [pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  slope := slope_positive_numeric

end Cell3

namespace Cell4

def costLo : ℝ := (379 / 5000)
def costHi : ℝ := (17 / 200)

def pair12 : Data where
  gainLo := (266253861 / 200000000)
  gainHi := (668252981 / 500000000)
  shiftedGain := (668252979 / 500000000)
  lowerLo := (6140674451 / 10000000000)
  lowerHi := (3134436071 / 5000000000)
  upperLo := (3745050651 / 2500000000)
  upperHi := (950781837 / 625000000)
  trialLo := (6268872087 / 10000000000)
  trialHi := (14980202699 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (35055839 / 31250000)
  gainHi := (1127487891 / 1000000000)
  shiftedGain := (1127487887 / 1000000000)
  lowerLo := (2934080249 / 10000000000)
  lowerHi := (1524661689 / 5000000000)
  upperLo := (9106391327 / 10000000000)
  upperHi := (922920683 / 1000000000)
  trialLo := (762330833 / 2500000000)
  trialHi := (569149461 / 625000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := pair12.gainHi + pair23.gainHi - 1

def outer : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2380228149 / 5000000000) (4899742753 / 10000000000) (1042954267 / 1000000000) (2651515577 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [PairCost.meanReward, gainLo, gainHi, pair12, pair23])
    (by norm_num)
    (by norm_num [gainLo, gainHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

theorem orders : pair23.lowerHi < outer.lowerLo ∧ outer.lowerHi < pair12.lowerLo ∧
    pair12.lowerHi < pair23.upperLo ∧ pair23.upperHi < outer.upperLo ∧
    outer.upperHi < pair12.upperLo := by
  norm_num [pair12, pair23, outer]

theorem slope_positive_numeric :
    0 < 2 * durationLower 24 24 outer.lowerHi pair12.upperLo *
        durationLower 24 24 pair23.lowerHi pair23.upperLo -
      2 * durationUpper 24 24 pair23.lowerLo outer.lowerHi *
        durationUpper 24 24 pair12.lowerLo pair12.upperHi -
      durationUpper 24 24 pair12.lowerLo pair12.upperHi *
        durationUpper 24 24 pair23.lowerLo pair23.upperHi := by
  norm_num [pair12, pair23, outer, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  outer := outer
  root_order := orders
  ratios := by norm_num [pair12, pair23, outer]
  lower23_nonneg := by norm_num [pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  slope := slope_positive_numeric

end Cell4

/-- The five certified closed cells cover the complete requested cost interval. -/
theorem covered {c : ℝ} (hc : c ∈ Icc (38 / 625) (17 / 200)) :
    ∃ (cL cU : ℝ) (_C : ShapeTwoSuccessorMonotoneChecker.Certificate 24 24 cL cU),
      c ∈ Icc cL cU := by
  by_cases h0 : c ≤ Cell0.costHi
  · refine ⟨Cell0.costLo, Cell0.costHi, Cell0.certificate, ?_, h0⟩
    simpa only [Cell0.costLo] using hc.1
  by_cases h1 : c ≤ Cell1.costHi
  · refine ⟨Cell1.costLo, Cell1.costHi, Cell1.certificate, ?_, h1⟩
    have hh := lt_of_not_ge h0
    change Cell0.costHi < c at hh
    simpa only [Cell1.costLo, Cell0.costHi] using hh.le
  by_cases h2 : c ≤ Cell2.costHi
  · refine ⟨Cell2.costLo, Cell2.costHi, Cell2.certificate, ?_, h2⟩
    have hh := lt_of_not_ge h1
    change Cell1.costHi < c at hh
    simpa only [Cell2.costLo, Cell1.costHi] using hh.le
  by_cases h3 : c ≤ Cell3.costHi
  · refine ⟨Cell3.costLo, Cell3.costHi, Cell3.certificate, ?_, h3⟩
    have hh := lt_of_not_ge h2
    change Cell2.costHi < c at hh
    simpa only [Cell3.costLo, Cell2.costHi] using hh.le
  refine ⟨Cell4.costLo, Cell4.costHi, Cell4.certificate, ?_, ?_⟩
  · have hh := lt_of_not_ge h3
    change Cell3.costHi < c at hh
    simpa only [Cell4.costLo, Cell3.costHi] using hh.le
  · simpa only [Cell4.costHi] using hc.2

end ItoPort.ShapeTwoSuccessorMonotoneData
