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

namespace Cell6

def costLo : ℝ := (359 / 5000)
def costHi : ℝ := (369 / 5000)

def pair12 : Data where
  gainLo := (2090121 / 1562500)
  gainHi := (1338861673 / 1000000000)
  shiftedGain := (1338861669 / 1000000000)
  lowerLo := (6298250887 / 10000000000)
  lowerHi := (6328225227 / 10000000000)
  upperLo := (7437265841 / 5000000000)
  upperHi := (7463875419 / 5000000000)
  trialLo := (6328225171 / 10000000000)
  trialHi := (14874531777 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1128766589 / 1000000000)
  gainHi := (113006039 / 100000000)
  shiftedGain := (565030193 / 500000000)
  lowerLo := (3075548381 / 10000000000)
  lowerHi := (3102235797 / 10000000000)
  upperLo := (904982027 / 1000000000)
  upperHi := (9078365877 / 10000000000)
  trialLo := (3102235751 / 10000000000)
  trialHi := (9049820319 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (369090373 / 250000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3075548381 / 10000000000) (3102235797 / 10000000000) (904982027 / 1000000000) (9078365877 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (616495549 / 1250000000) (1266681367 / 2500000000) (10220551467 / 10000000000) (2077798119 / 2000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (783227477 / 1250000000) (327932867 / 500000000) (14475092163 / 10000000000) (14985668689 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (5066725463 / 10000000000) (1266681367 / 2500000000) (10220551467 / 10000000000) (638784467 / 625000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (815424797 / 1250000000) (327932867 / 500000000) (14475092163 / 10000000000) (14535125257 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (58657761 / 40000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (986392873 / 2000000000)) (b0 := (2597247657 / 2500000000))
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

end Cell6

namespace Cell7

def costLo : ℝ := (369 / 5000)
def costHi : ℝ := (379 / 5000)

def pair12 : Data where
  gainLo := (1336505941 / 1000000000)
  gainHi := (1337677461 / 1000000000)
  shiftedGain := (1337677457 / 1000000000)
  lowerLo := (6268871613 / 10000000000)
  lowerHi := (6298251421 / 10000000000)
  upperLo := (14927749891 / 10000000000)
  upperHi := (3745050887 / 2500000000)
  trialLo := (3149125683 / 5000000000)
  trialHi := (7463874993 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (112748787 / 100000000)
  gainHi := (112876661 / 100000000)
  shiftedGain := (564383303 / 500000000)
  lowerLo := (3049322943 / 10000000000)
  lowerHi := (1537774409 / 5000000000)
  upperLo := (9078365411 / 10000000000)
  upperHi := (9106391791 / 10000000000)
  trialLo := (3075548771 / 10000000000)
  trialHi := (453918273 / 500000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (294827083 / 200000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3049322943 / 10000000000) (1537774409 / 5000000000) (9078365411 / 10000000000) (9106391791 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4899742199 / 10000000000) (2517917343 / 5000000000) (10258995821 / 10000000000) (5214771683 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (3118551949 / 5000000000) (3266399429 / 5000000000) (3629770527 / 2500000000) (15037246717 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (5035834681 / 10000000000) (2517917343 / 5000000000) (10258995821 / 10000000000) (5129497913 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (64982467 / 100000000) (3266399429 / 5000000000) (3629770527 / 2500000000) (3644546259 / 2500000000)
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
  apply outerAreas 24 24 (g0 := (1463993807 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (4899742173 / 10000000000)) (b0 := (10429543399 / 10000000000))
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

end Cell7

namespace Cell8

def costLo : ℝ := (379 / 5000)
def costHi : ℝ := (48 / 625)

def pair12 : Data where
  gainLo := (166990603 / 125000000)
  gainHi := (668252981 / 500000000)
  shiftedGain := (668252979 / 500000000)
  lowerLo := (1563599129 / 2500000000)
  lowerHi := (3134436071 / 5000000000)
  upperLo := (3745050651 / 2500000000)
  upperHi := (3751538321 / 2500000000)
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
  gainLo := (563427003 / 500000000)
  gainHi := (1127487891 / 1000000000)
  shiftedGain := (1127487887 / 1000000000)
  lowerLo := (3036376773 / 10000000000)
  lowerHi := (1524661689 / 5000000000)
  upperLo := (9106391327 / 10000000000)
  upperHi := (9120216959 / 10000000000)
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
def gainHi : ℝ := (293786869 / 200000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3036376773 / 10000000000) (1524661689 / 5000000000) (9106391327 / 10000000000) (9120216959 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4883910017 / 10000000000) (4965130577 / 10000000000) (5173680753 / 5000000000) (10449507831 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6238680037 / 10000000000) (6411158159 / 10000000000) (14728819999 / 10000000000) (3758602127 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (1241282643 / 2500000000) (4965130577 / 10000000000) (5173680753 / 5000000000) (10347361511 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (255786029 / 400000000) (6411158159 / 10000000000) (14728819999 / 10000000000) (14757645291 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (731389413 / 500000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (610488749 / 1250000000)) (b0 := (1306188483 / 1250000000))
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

end Cell8

namespace Cell9

def costLo : ℝ := (48 / 625)
def costHi : ℝ := (389 / 5000)

def pair12 : Data where
  gainLo := (1335346727 / 1000000000)
  gainHi := (267184969 / 200000000)
  shiftedGain := (1335924841 / 1000000000)
  lowerLo := (6240060209 / 10000000000)
  lowerHi := (6254397043 / 10000000000)
  upperLo := (15006152343 / 10000000000)
  upperHi := (3757980969 / 2500000000)
  trialLo := (6254396989 / 10000000000)
  trialHi := (15006152437 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1126223731 / 1000000000)
  gainHi := (1126854027 / 1000000000)
  shiftedGain := (1126854023 / 1000000000)
  lowerLo := (1511769197 / 5000000000)
  lowerHi := (1518188603 / 5000000000)
  upperLo := (570013531 / 625000000)
  upperHi := (9133920369 / 10000000000)
  trialLo := (3036377161 / 10000000000)
  trialHi := (1824043309 / 2000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (1467842911 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (1511769197 / 5000000000) (1518188603 / 5000000000) (570013531 / 625000000) (9133920369 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (973651451 / 2000000000) (123763549 / 250000000) (10365658669 / 10000000000) (2617317831 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (1556125167 / 2500000000) (6399140123 / 10000000000) (14749797211 / 10000000000) (752998607 / 500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (990108391 / 2000000000) (123763549 / 250000000) (10365658669 / 10000000000) (5182829337 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (797848623 / 1250000000) (6399140123 / 10000000000) (14749797211 / 10000000000) (2955682517 / 2000000000)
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
  apply outerAreas 24 24 (g0 := (730785227 / 500000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (486825723 / 1000000000)) (b0 := (10469271357 / 10000000000))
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

end Cell9

namespace Cell10

def costLo : ℝ := (389 / 5000)
def costHi : ℝ := (197 / 2500)

def pair12 : Data where
  gainLo := (3336929 / 2500000)
  gainHi := (333836687 / 250000000)
  shiftedGain := (166918343 / 125000000)
  lowerLo := (6225859633 / 10000000000)
  lowerHi := (6240060733 / 10000000000)
  upperLo := (1878990367 / 1250000000)
  upperHi := (470547473 / 312500000)
  trialLo := (6240060679 / 10000000000)
  trialHi := (1503192303 / 1000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1125596987 / 1000000000)
  gainHi := (140777969 / 125000000)
  shiftedGain := (281555937 / 250000000)
  lowerLo := (3010805397 / 10000000000)
  lowerHi := (1511769413 / 5000000000)
  upperLo := (2283479977 / 2500000000)
  upperHi := (4573752289 / 5000000000)
  trialLo := (3023538781 / 10000000000)
  trialHi := (9133919957 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (733378701 / 500000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (3010805397 / 10000000000) (1511769413 / 5000000000) (2283479977 / 2500000000) (4573752289 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4852779211 / 10000000000) (987222891 / 2000000000) (2595943841 / 2500000000) (2622209723 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (621045361 / 1000000000) (3193615183 / 5000000000) (14770631377 / 10000000000) (29463603 / 19531250)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (98722289 / 200000000) (987222891 / 2000000000) (2595943841 / 2500000000) (10383775369 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6371032283 / 10000000000) (3193615183 / 5000000000) (14770631377 / 10000000000) (14799040979 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (1460368583 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (2426389593 / 5000000000)) (b0 := (419553557 / 400000000))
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

end Cell10

namespace Cell11

def costLo : ℝ := (197 / 2500)
def costHi : ℝ := (399 / 5000)

def pair12 : Data where
  gainLo := (1334199397 / 1000000000)
  gainHi := (1334771621 / 1000000000)
  shiftedGain := (1334771617 / 1000000000)
  lowerLo := (3105895949 / 5000000000)
  lowerHi := (1245172031 / 2000000000)
  upperLo := (15057518197 / 10000000000)
  upperHi := (7541471317 / 5000000000)
  trialLo := (6225860101 / 10000000000)
  trialHi := (15057518291 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (562486861 / 500000000)
  gainHi := (70349813 / 62500000)
  shiftedGain := (281399251 / 250000000)
  lowerLo := (2998175539 / 10000000000)
  lowerHi := (752701457 / 2500000000)
  upperLo := (9147504119 / 10000000000)
  upperHi := (9160971963 / 10000000000)
  trialLo := (1505402891 / 5000000000)
  trialHi := (9147504167 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (1465677717 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (2998175539 / 10000000000) (752701457 / 2500000000) (9147504119 / 10000000000) (9160971963 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4837471461 / 10000000000) (4921843917 / 10000000000) (10401716063 / 10000000000) (10508215269 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (3098268097 / 5000000000) (637542639 / 1000000000) (3697831449 / 2500000000) (472205923 / 312500000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (615230489 / 1250000000) (4921843917 / 10000000000) (10401716063 / 10000000000) (2600429017 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6359378343 / 10000000000) (637542639 / 1000000000) (3697831449 / 2500000000) (7409766721 / 5000000000)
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
  apply outerAreas 24 24 (g0 := (291834623 / 200000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (967494287 / 2000000000)) (b0 := (10508215301 / 10000000000))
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

end Cell11

end ItoPort.ShapeTwoSuccessorCoverData
