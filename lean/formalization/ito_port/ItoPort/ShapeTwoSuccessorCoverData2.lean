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

namespace Cell12

def costLo : ℝ := (399 / 5000)
def costHi : ℝ := (2 / 25)

def pair12 : Data where
  gainLo := (1334085303 / 1000000000)
  gainHi := (667099709 / 500000000)
  shiftedGain := (667099707 / 500000000)
  lowerLo := (6208994037 / 10000000000)
  lowerHi := (3105896209 / 5000000000)
  upperLo := (15082941697 / 10000000000)
  upperHi := (15088007043 / 10000000000)
  trialLo := (1552948091 / 2500000000)
  trialHi := (15082941791 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (562424741 / 500000000)
  gainHi := (1124973743 / 1000000000)
  shiftedGain := (1124973739 / 1000000000)
  lowerLo := (374457719 / 1250000000)
  lowerHi := (2998175969 / 10000000000)
  upperLo := (1832194301 / 2000000000)
  upperHi := (73309213 / 80000000)
  trialLo := (749543981 / 2500000000)
  trialHi := (9160971553 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := pair12.gainLo + pair23.gainLo - 1
def gainHi : ℝ := (1463603759 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (374457719 / 1250000000) (2998175969 / 10000000000) (1832194301 / 2000000000) (73309213 / 80000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (966885993 / 2000000000) (4894649147 / 10000000000) (5217981463 / 5000000000) (1051206801 / 1000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (124118991 / 200000000) (6325495273 / 10000000000) (14879366389 / 10000000000) (7546760457 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (2447324571 / 5000000000) (4894649147 / 10000000000) (5217981463 / 5000000000) (10435962931 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (1580584883 / 2500000000) (6325495273 / 10000000000) (14879366389 / 10000000000) (14884958219 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (1458934781 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (4834429939 / 10000000000)) (b0 := (5256034021 / 5000000000))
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

end Cell12

namespace Cell13

def costLo : ℝ := (2 / 25)
def costHi : ℝ := (161 / 2000)

def pair12 : Data where
  gainLo := (166725071 / 125000000)
  gainHi := (333521331 / 250000000)
  shiftedGain := (33352133 / 25000000)
  lowerLo := (155050549 / 250000000)
  lowerHi := (6208994557 / 10000000000)
  upperLo := (7544003053 / 5000000000)
  upperHi := (15100638861 / 10000000000)
  trialLo := (6208994503 / 10000000000)
  trialHi := (75440031 / 50000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (562269739 / 500000000)
  gainHi := (1124849503 / 1000000000)
  shiftedGain := (1124849499 / 1000000000)
  lowerLo := (597878963 / 2000000000)
  lowerHi := (1497831091 / 5000000000)
  upperLo := (9163651167 / 10000000000)
  upperHi := (4585165443 / 5000000000)
  trialLo := (2995662137 / 10000000000)
  trialHi := (1832730243 / 2000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (1458934827 / 1000000000)
def gainHi : ℝ := (731694823 / 500000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (597878963 / 2000000000) (1497831091 / 5000000000) (9163651167 / 10000000000) (4585165443 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (9668861 / 20000000) (4891857573 / 10000000000) (5219741353 / 5000000000) (10512067331 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (776124319 / 1250000000) (6327932663 / 10000000000) (1487504969 / 1000000000) (15088006111 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (152870549 / 312500000) (4891857573 / 10000000000) (5219741353 / 5000000000) (10439482711 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6320059061 / 10000000000) (6327932663 / 10000000000) (1487504969 / 1000000000) (372225029 / 250000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (9668861 / 20000000) (966886101 / 2000000000) (5256033663 / 5000000000) (10512067331 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (776124319 / 1250000000) (777075333 / 1250000000) (7537120463 / 5000000000) (15088006111 / 10000000000)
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

theorem lowerQ : costHi < couplingBoxLower 24 24
    (gainLo - auxHi, gainLo - auxLo) pair23.gainBox pair23.lowerBox
    (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi) := by
  norm_num [couplingBoxLower, Data.gainBox, Data.lowerBox, low13, low12,
    costHi, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (1458934823 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (193377219 / 400000000)) (b0 := (10512067363 / 10000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gL := gainLo
  gU := gainHi
  gain_order := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, low13, low12]
  lowerQ := lowerQ
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell13

namespace Cell14

def costLo : ℝ := (161 / 2000)
def costHi : ℝ := (81 / 1000)

def pair12 : Data where
  gainLo := (266703309 / 200000000)
  gainHi := (1333800589 / 1000000000)
  shiftedGain := (266760117 / 200000000)
  lowerLo := (3097540957 / 5000000000)
  lowerHi := (3101011239 / 5000000000)
  upperLo := (604025517 / 400000000)
  upperHi := (15113229199 / 10000000000)
  trialLo := (775252803 / 1250000000)
  trialHi := (7550319009 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1124230321 / 1000000000)
  gainHi := (1124539499 / 1000000000)
  shiftedGain := (224907899 / 200000000)
  lowerLo := (1491576361 / 5000000000)
  lowerHi := (597879049 / 2000000000)
  upperLo := (2292582607 / 2500000000)
  upperHi := (9176981939 / 10000000000)
  trialLo := (2989395199 / 10000000000)
  trialHi := (9170330477 / 10000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (182292511 / 125000000)
def gainHi : ℝ := (1462855343 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (1491576361 / 5000000000) (597879049 / 2000000000) (2292582607 / 2500000000) (9176981939 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (120671389 / 250000000) (2442452127 / 5000000000) (5224126669 / 5000000000) (5260833403 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6202022473 / 10000000000) (252888511 / 400000000) (148851829 / 100000000) (1510063793 / 1000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (4884904249 / 10000000000) (2442452127 / 5000000000) (5224126669 / 5000000000) (10448253343 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6314374713 / 10000000000) (252888511 / 400000000) (148851829 / 100000000) (186238577 / 125000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (120671389 / 250000000) (965371113 / 2000000000) (10521666801 / 10000000000) (5260833403 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (6202022473 / 10000000000) (6209593759 / 10000000000) (3017384253 / 2000000000) (1510063793 / 1000000000)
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

theorem lowerQ : costHi < couplingBoxLower 24 24
    (gainLo - auxHi, gainLo - auxLo) pair23.gainBox pair23.lowerBox
    (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi) := by
  norm_num [couplingBoxLower, Data.gainBox, Data.lowerBox, low13, low12,
    costHi, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (364585021 / 250000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (965371107 / 2000000000)) (b0 := (5260833419 / 5000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gL := gainLo
  gU := gainHi
  gain_order := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, low13, low12]
  lowerQ := lowerQ
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell14

namespace Cell15

def costLo : ℝ := (81 / 1000)
def costHi : ℝ := (163 / 2000)

def pair12 : Data where
  gainLo := (1333233227 / 1000000000)
  gainHi := (666758283 / 500000000)
  shiftedGain := (666758281 / 500000000)
  lowerLo := (6188173527 / 10000000000)
  lowerHi := (6195082431 / 10000000000)
  upperLo := (1889153533 / 1250000000)
  upperHi := (945361159 / 625000000)
  trialLo := (6195082377 / 10000000000)
  trialHi := (15113228357 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (561961003 / 500000000)
  gainHi := (562115171 / 500000000)
  shiftedGain := (562115169 / 500000000)
  lowerLo := (744233809 / 2500000000)
  lowerHi := (2983153151 / 10000000000)
  upperLo := (4588490741 / 5000000000)
  upperHi := (2295901259 / 2500000000)
  trialLo := (1491576553 / 5000000000)
  trialHi := (917698153 / 1000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (364436727 / 250000000)
def gainHi : ℝ := (5712197 / 3906250)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (744233809 / 2500000000) (2983153151 / 10000000000) (4588490741 / 5000000000) (2295901259 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4819321389 / 10000000000) (609748399 / 1250000000) (5228491579 / 5000000000) (10531220419 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (3097541213 / 5000000000) (1579129267 / 2500000000) (14895284007 / 10000000000) (15113228269 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (4877987187 / 10000000000) (609748399 / 1250000000) (5228491579 / 5000000000) (10456983163 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (1261742847 / 2000000000) (1579129267 / 2500000000) (14895284007 / 10000000000) (7454569721 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (4819321389 / 10000000000) (2409660697 / 5000000000) (5265610207 / 5000000000) (10531220419 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (3097541213 / 5000000000) (3101308619 / 5000000000) (7549779853 / 5000000000) (15113228269 / 10000000000)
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

theorem lowerQ : costHi < couplingBoxLower 24 24
    (gainLo - auxHi, gainLo - auxLo) pair23.gainBox pair23.lowerBox
    (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi) := by
  norm_num [couplingBoxLower, Data.gainBox, Data.lowerBox, low13, low12,
    costHi, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (182218363 / 125000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (1204830341 / 2500000000)) (b0 := (10531220451 / 10000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gL := gainLo
  gU := gainHi
  gain_order := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, low13, low12]
  lowerQ := lowerQ
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell15

namespace Cell16

def costLo : ℝ := (163 / 2000)
def costHi : ℝ := (41 / 500)

def pair12 : Data where
  gainLo := (133295061 / 100000000)
  gainHi := (41663539 / 31250000)
  shiftedGain := (333308311 / 250000000)
  lowerLo := (772662063 / 1250000000)
  lowerHi := (1547043511 / 2500000000)
  upperLo := (15125777609 / 10000000000)
  upperHi := (7569143621 / 5000000000)
  trialLo := (618817399 / 1000000000)
  trialHi := (7562888851 / 5000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (561807263 / 500000000)
  gainHi := (1123922027 / 1000000000)
  shiftedGain := (1123922023 / 1000000000)
  lowerLo := (1485371041 / 5000000000)
  lowerHi := (186058479 / 625000000)
  upperLo := (459180229 / 500000000)
  upperHi := (9190200467 / 10000000000)
  trialLo := (2976935619 / 10000000000)
  trialHi := (2295901157 / 2500000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (58286211 / 40000000)
def gainHi : ℝ := (1461790901 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (1485371041 / 5000000000) (186058479 / 625000000) (459180229 / 500000000) (9190200467 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4811827479 / 10000000000) (2435552967 / 5000000000) (5232836329 / 5000000000) (10540728717 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6188174039 / 10000000000) (6310845287 / 10000000000) (14905353349 / 10000000000) (7562888807 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (4871105929 / 10000000000) (2435552967 / 5000000000) (5232836329 / 5000000000) (10465672663 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (3151538661 / 5000000000) (6310845287 / 10000000000) (14905353349 / 10000000000) (14919161429 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (4811827479 / 10000000000) (1202956871 / 2500000000) (1317591089 / 1250000000) (10540728717 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (6188174039 / 10000000000) (6195672773 / 10000000000) (1889019581 / 1250000000) (7562888807 / 5000000000)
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

theorem lowerQ : costHi < couplingBoxLower 24 24
    (gainLo - auxHi, gainLo - auxLo) pair23.gainBox pair23.lowerBox
    (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi) := by
  norm_num [couplingBoxLower, Data.gainBox, Data.lowerBox, low13, low12,
    costHi, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (1457155271 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (2405913727 / 5000000000)) (b0 := (10540728749 / 10000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gL := gainLo
  gU := gainHi
  gain_order := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, low13, low12]
  lowerQ := lowerQ
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell16

namespace Cell17

def costLo : ℝ := (41 / 500)
def costHi : ℝ := (33 / 400)

def pair12 : Data where
  gainLo := (666334343 / 500000000)
  gainHi := (1332950631 / 1000000000)
  shiftedGain := (1332950627 / 1000000000)
  lowerLo := (1234890091 / 2000000000)
  lowerHi := (6181297019 / 10000000000)
  upperLo := (3784571577 / 2500000000)
  upperHi := (1893844477 / 1250000000)
  trialLo := (3090648483 / 5000000000)
  trialHi := (15138286401 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (8986463 / 8000000)
  gainHi := (1123614547 / 1000000000)
  shiftedGain := (1123614543 / 1000000000)
  lowerLo := (2964573009 / 10000000000)
  lowerHi := (297074251 / 1000000000)
  upperLo := (2297550003 / 2500000000)
  upperHi := (9196768501 / 10000000000)
  trialLo := (594148493 / 2000000000)
  trialHi := (459510003 / 500000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (728282589 / 500000000)
def gainHi : ℝ := (730630369 / 500000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (2964573009 / 10000000000) (297074251 / 1000000000) (2297550003 / 2500000000) (9196768501 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (2402186671 / 5000000000) (4864260033 / 10000000000) (10474322323 / 10000000000) (10550192223 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (3090648507 / 5000000000) (197037411 / 312500000) (1864423913 / 1250000000) (15138286313 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (1216065007 / 2500000000) (4864260033 / 10000000000) (10474322323 / 10000000000) (1309290291 / 1250000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (3148731863 / 5000000000) (197037411 / 312500000) (1864423913 / 1250000000) (3732288113 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (2402186671 / 5000000000) (4804373347 / 10000000000) (5275096109 / 5000000000) (10550192223 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (3090648507 / 5000000000) (154719001 / 250000000) (15124712487 / 10000000000) (15138286313 / 10000000000)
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

theorem lowerQ : costHi < couplingBoxLower 24 24
    (gainLo - auxHi, gainLo - auxLo) pair23.gainBox pair23.lowerBox
    (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi) := by
  norm_num [couplingBoxLower, Data.gainBox, Data.lowerBox, low13, low12,
    costHi, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_areas : costHi ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
    PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * costLo := by
  apply outerAreas 24 24 (g0 := (728282587 / 500000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (4804373317 / 10000000000)) (b0 := (2110038451 / 2000000000))
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  · norm_num [high13]
  · norm_num [high13]
  · norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [costLo, costHi, high13, gainLo, gainHi, auxLo, auxHi, pair12, pair23, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def certificate : ShapeTwoSuccessorBoxChecker.Certificate 24 24 costLo costHi where
  p12 := pair12
  p23 := pair23
  p12_valid := pair12_valid
  p23_valid := pair23_valid
  gL := gainLo
  gU := gainHi
  gain_order := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  nn_le := by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23]
  rectangle := rectangle
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, low13, low12]
  lowerQ := lowerQ
  high_geometry := by norm_num [pair23, high13, high12]
  upperQ := upperQ
  outerAreas := outer_areas

end Cell17

end ItoPort.ShapeTwoSuccessorCoverData
