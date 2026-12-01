import ItoPort.ShapeTwoSuccessorDataProjection
import ItoPort.ShapeTwoSuccessorBoxChecker

/-!
# Kernel-checked rational shooting cells

Each row proves its pair tubes, root rectangles, coupling sign tests, and
outer-area tests by finite rational arithmetic. All proposed decimals are
rational constants; no floating-point calculation is a premise.
-/

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
namespace ItoPort.ShapeTwoSuccessorCoverData
open Switching Set ShapeTwoIntervalKernel ShapeTwoCurveBounds FourThresholdRootBoxes
open ShapeTwoPairBoxChecker ShapeTwoSuccessorDataTools ShapeTwoResidualBounds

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
def gainHi : ℝ := (743048829 / 500000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (1621716613 / 5000000000) (3258347909 / 10000000000) (8882393263 / 10000000000) (8898417221 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2571700763 / 5000000000) (41654127 / 80000000) (5023757681 / 5000000000) (10125555631 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (1617381449 / 2500000000) (825803481 / 1250000000) (1439436513 / 1000000000) (14627597521 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (520676587 / 1000000000) (41654127 / 80000000) (5023757681 / 5000000000) (10047515367 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (329355291 / 500000000) (825803481 / 1250000000) (1439436513 / 1000000000) (14426933467 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (92610293 / 62500000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (5143401497 / 10000000000)) (b0 := (10125555667 / 10000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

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
def gainHi : ℝ := (1487902467 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3214068773 / 10000000000) (40542921 / 125000000) (8898416733 / 10000000000) (8929950023 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2552865727 / 5000000000) (5233690773 / 10000000000) (2002896317 / 2000000000) (2034429879 / 2000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6418407823 / 10000000000) (3348246033 / 5000000000) (7122019383 / 5000000000) (7358094161 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (327105673 / 625000000) (5233690773 / 10000000000) (2002896317 / 2000000000) (1001448159 / 1000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6657159037 / 10000000000) (3348246033 / 5000000000) (7122019383 / 5000000000) (894336971 / 625000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (369782997 / 250000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (2552865713 / 5000000000)) (b0 := (1017214943 / 1000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell1

namespace Cell2

def costLo : ℝ := (319 / 5000)
def costHi : ℝ := (329 / 5000)

def pair12 : Data where
  gainLo := (671247623 / 500000000)
  gainHi := (1343735179 / 1000000000)
  shiftedGain := (53749407 / 40000000)
  lowerLo := (1284402161 / 2000000000)
  lowerHi := (3227336599 / 5000000000)
  upperLo := (14653252469 / 10000000000)
  upperHi := (7354958413 / 5000000000)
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
  gainLo := (1134037349 / 1000000000)
  gainHi := (227079371 / 200000000)
  shiftedGain := (1135396851 / 1000000000)
  lowerLo := (25482367 / 80000000)
  lowerHi := (401758653 / 1250000000)
  upperLo := (8929949539 / 10000000000)
  upperHi := (1120103247 / 1250000000)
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
def gainHi : ℝ := (148553577 / 100000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (25482367 / 80000000) (401758653 / 1250000000) (8929949539 / 10000000000) (1120103247 / 1250000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (5069116157 / 10000000000) (5198448883 / 10000000000) (10057734713 / 10000000000) (10217580329 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6386591073 / 10000000000) (6667678909 / 10000000000) (7145933757 / 5000000000) (461617219 / 312500000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (2599224439 / 5000000000) (5198448883 / 10000000000) (10057734713 / 10000000000) (5028867359 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (828655319 / 1250000000) (6667678909 / 10000000000) (7145933757 / 5000000000) (7178027623 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (1476532591 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (506911613 / 1000000000)) (b0 := (2554395091 / 2500000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell2

namespace Cell3

def costLo : ℝ := (329 / 5000)
def costHi : ℝ := (339 / 5000)

def pair12 : Data where
  gainLo := (670635027 / 500000000)
  gainHi := (1342495267 / 1000000000)
  shiftedGain := (1342495263 / 1000000000)
  lowerLo := (6390072507 / 10000000000)
  lowerHi := (6422011361 / 10000000000)
  upperLo := (1838739483 / 1250000000)
  upperHi := (14765655349 / 10000000000)
  trialLo := (6422011303 / 10000000000)
  trialHi := (367747899 / 250000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (226539037 / 200000000)
  gainHi := (113403737 / 100000000)
  shiftedGain := (567018683 / 500000000)
  lowerLo := (1578542127 / 5000000000)
  lowerHi := (3185296323 / 10000000000)
  upperLo := (1120103187 / 1250000000)
  upperHi := (8991077101 / 10000000000)
  trialLo := (127411851 / 400000000)
  trialHi := (4480412773 / 5000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (296639907 / 200000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (1578542127 / 5000000000) (3185296323 / 10000000000) (1120103187 / 1250000000) (8991077101 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2516744587 / 5000000000) (645523883 / 1250000000) (2524976177 / 2500000000) (10261918919 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (1588863891 / 2500000000) (1659880969 / 2500000000) (358471059 / 250000000) (7413220641 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (5164191059 / 10000000000) (645523883 / 1250000000) (2524976177 / 2500000000) (10099904713 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6601939981 / 10000000000) (1659880969 / 2500000000) (358471059 / 250000000) (2880383913 / 2000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (294793047 / 200000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (5033489147 / 10000000000)) (b0 := (10261918953 / 10000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell3

namespace Cell4

def costLo : ℝ := (339 / 5000)
def costHi : ℝ := (349 / 5000)

def pair12 : Data where
  gainLo := (335014757 / 250000000)
  gainHi := (53650803 / 40000000)
  shiftedGain := (1341270071 / 1000000000)
  lowerLo := (6358821583 / 10000000000)
  lowerHi := (199689783 / 312500000)
  upperLo := (1476565439 / 1000000000)
  upperHi := (7410256783 / 5000000000)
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
  gainLo := (28284243 / 25000000)
  gainHi := (566347603 / 500000000)
  shiftedGain := (566347601 / 500000000)
  lowerLo := (195587877 / 625000000)
  lowerHi := (3157084699 / 10000000000)
  upperLo := (71928613 / 80000000)
  upperHi := (9020732901 / 10000000000)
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
def gainHi : ℝ := (1480892507 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (195587877 / 625000000) (3157084699 / 10000000000) (71928613 / 80000000) (9020732901 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (1249697607 / 2500000000) (5130854717 / 10000000000) (2535264553 / 2500000000) (5152614493 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (395310529 / 625000000) (6611990409 / 10000000000) (7192505061 / 5000000000) (14880299639 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (641356839 / 1250000000) (5130854717 / 10000000000) (2535264553 / 2500000000) (10141058217 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (3287609131 / 5000000000) (6611990409 / 10000000000) (7192505061 / 5000000000) (3611756769 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (183928593 / 125000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (4998790401 / 10000000000)) (b0 := (515261451 / 500000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell4

namespace Cell5

def costLo : ℝ := (349 / 5000)
def costHi : ℝ := (359 / 5000)

def pair12 : Data where
  gainLo := (334715413 / 250000000)
  gainHi := (1340059049 / 1000000000)
  shiftedGain := (268011809 / 200000000)
  lowerLo := (395514043 / 625000000)
  lowerHi := (6358822127 / 10000000000)
  upperLo := (3705128153 / 2500000000)
  upperHi := (1859316579 / 1250000000)
  trialLo := (6358822071 / 10000000000)
  trialHi := (14820512707 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1130060369 / 1000000000)
  gainHi := (1131369741 / 1000000000)
  shiftedGain := (1131369737 / 1000000000)
  lowerLo := (3102235357 / 10000000000)
  lowerHi := (1564703237 / 5000000000)
  upperLo := (9020732427 / 10000000000)
  upperHi := (9049820739 / 10000000000)
  trialLo := (3129406427 / 10000000000)
  trialHi := (9020732477 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (18482669 / 12500000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3102235357 / 10000000000) (1564703237 / 5000000000) (9020732427 / 10000000000) (9049820739 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4964965377 / 10000000000) (5098383271 / 10000000000) (79541059 / 78125000) (10347568577 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (629509927 / 1000000000) (3292522563 / 5000000000) (2886082717 / 2000000000) (597334553 / 400000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (2549191633 / 5000000000) (5098383271 / 10000000000) (79541059 / 78125000) (10181255557 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (1637261747 / 2500000000) (3292522563 / 5000000000) (2886082717 / 2000000000) (14491417027 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := rect23
  pair13 := rect13
  pair12 := rect12
  gamma_a := by norm_num [rect23, rect13]
  a_u := by norm_num [rect13, rect12]
  u_zeta := by norm_num [rect12, rect23]
  zeta_b := by norm_num [rect23, rect13]
  b_beta := by norm_num [rect13, rect12]

theorem upperQ : couplingBoxUpper 24 24
    (gainHi - auxHi, gainHi - auxLo) pair23.gainBox pair23.lowerBox
    (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < costLo := by
  norm_num [couplingBoxUpper, Data.gainBox, Data.lowerBox, high13, high12,
    costLo, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (1468922017 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (99299307 / 200000000)) (b0 := (1034756861 / 1000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gU := gainHi
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  high13 := high13
  high12 := high12
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell5

end ItoPort.ShapeTwoSuccessorCoverData
