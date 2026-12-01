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

namespace Cell18

def costLo : ℝ := (33 / 400)
def costHi : ℝ := (167 / 2000)

def pair12 : Data where
  gainLo := (1332106903 / 1000000000)
  gainHi := (1332668707 / 1000000000)
  shiftedGain := (1332668703 / 1000000000)
  lowerLo := (6160850177 / 10000000000)
  lowerHi := (6174450969 / 10000000000)
  upperLo := (7575377441 / 5000000000)
  upperHi := (15175573867 / 10000000000)
  trialLo := (1543612729 / 2500000000)
  trialHi := (473461093 / 312500000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (280674259 / 250000000)
  gainHi := (140413487 / 125000000)
  shiftedGain := (280826973 / 250000000)
  lowerLo := (2952306107 / 10000000000)
  lowerHi := (741143359 / 2500000000)
  upperLo := (9196768047 / 10000000000)
  upperHi := (9209823433 / 10000000000)
  trialLo := (2964573391 / 10000000000)
  trialHi := (1839353619 / 2000000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (1455976603 / 1000000000)
def gainHi : ℝ := (1461731933 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (2952306107 / 10000000000) (741143359 / 2500000000) (9196768047 / 10000000000) (9209823433 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4796958459 / 10000000000) (2435171811 / 5000000000) (10466635587 / 10000000000) (10559611501 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (1543612741 / 2500000000) (6332633439 / 10000000000) (14866729989 / 10000000000) (15150754887 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (4870343617 / 10000000000) (2435171811 / 5000000000) (10466635587 / 10000000000) (1308329449 / 1250000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (1263423071 / 2000000000) (6332633439 / 10000000000) (14866729989 / 10000000000) (14894222461 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (4796958459 / 10000000000) (18738119 / 39062500) (1319951437 / 1250000000) (10559611501 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (1543612741 / 2500000000) (3094651249 / 5000000000) (15123726607 / 10000000000) (15150754887 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (1455976599 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (2398479217 / 5000000000)) (b0 := (10559611533 / 10000000000))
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

end Cell18

namespace Cell19

def costLo : ℝ := (167 / 2000)
def costHi : ℝ := (21 / 250)

def pair12 : Data where
  gainLo := (1331827031 / 1000000000)
  gainHi := (333026731 / 250000000)
  shiftedGain := (33302673 / 25000000)
  lowerLo := (6154095259 / 10000000000)
  lowerHi := (6160850689 / 10000000000)
  upperLo := (3035114587 / 2000000000)
  upperHi := (15187924241 / 10000000000)
  trialLo := (1540212659 / 2500000000)
  trialHi := (15175573029 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1122392837 / 1000000000)
  gainHi := (1122697057 / 1000000000)
  shiftedGain := (1122697053 / 1000000000)
  lowerLo := (589241561 / 2000000000)
  lowerHi := (2952306533 / 10000000000)
  upperLo := (460491149 / 500000000)
  upperHi := (9216310833 / 10000000000)
  trialLo := (369038311 / 1250000000)
  trialHi := (2302455757 / 2500000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (1455097267 / 1000000000)
def gainHi : ℝ := (91229897 / 62500000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (589241561 / 2000000000) (2952306533 / 10000000000) (460491149 / 500000000) (9216310833 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (1196479359 / 2500000000) (2421965151 / 5000000000) (5250018411 / 5000000000) (2643411873 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6167943989 / 10000000000) (6288392233 / 10000000000) (2989063997 / 2000000000) (15162620941 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (4843930297 / 10000000000) (2421965151 / 5000000000) (5250018411 / 5000000000) (10500036827 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6280760489 / 10000000000) (6288392233 / 10000000000) (2989063997 / 2000000000) (1495894281 / 1000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (1196479359 / 2500000000) (4785917441 / 10000000000) (10573647487 / 10000000000) (2643411873 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (6167943989 / 10000000000) (1235063533 / 2000000000) (1514917549 / 1000000000) (15162620941 / 10000000000)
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
  apply outerAreas 24 24 (g0 := (1455097263 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (4785917411 / 10000000000)) (b0 := (2643411881 / 2500000000))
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

end Cell19

namespace Cell20

def costLo : ℝ := (21 / 250)
def costHi : ℝ := (169 / 2000)

def pair12 : Data where
  gainLo := (665773917 / 500000000)
  gainHi := (332956763 / 250000000)
  shiftedGain := (166478381 / 125000000)
  lowerLo := (6147370133 / 10000000000)
  lowerHi := (6154095771 / 10000000000)
  upperLo := (1518792331 / 1000000000)
  upperHi := (1900029491 / 1250000000)
  trialLo := (3077047859 / 5000000000)
  trialHi := (15187923403 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (1122089443 / 1000000000)
  gainHi := (561196429 / 500000000)
  shiftedGain := (561196427 / 500000000)
  lowerLo := (14700663 / 50000000)
  lowerHi := (2946208231 / 10000000000)
  upperLo := (460815519 / 500000000)
  upperHi := (230569297 / 250000000)
  trialLo := (1473104093 / 5000000000)
  trialHi := (2304077607 / 2500000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (1454683483 / 1000000000)
def gainHi : ℝ := (291830711 / 200000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (14700663 / 50000000) (2946208231 / 10000000000) (460815519 / 500000000) (230569297 / 250000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (956147413 / 2000000000) (4837221671 / 10000000000) (10508531649 / 10000000000) (10580237347 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (6165291849 / 10000000000) (3141418137 / 5000000000) (2991047113 / 2000000000) (3791865391 / 2500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (2418610833 / 5000000000) (4837221671 / 10000000000) (10508531649 / 10000000000) (5254265827 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (6275237773 / 10000000000) (3141418137 / 5000000000) (2991047113 / 2000000000) (7484406563 / 5000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (956147413 / 2000000000) (478073707 / 1000000000) (5290118671 / 5000000000) (10580237347 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (6165291849 / 10000000000) (1543160039 / 2500000000) (1515405559 / 1000000000) (3791865391 / 2500000000)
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
  apply outerAreas 24 24 (g0 := (1454683479 / 1000000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (59759213 / 125000000)) (b0 := (5290118689 / 5000000000))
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

end Cell20

namespace Cell21

def costLo : ℝ := (169 / 2000)
def costHi : ℝ := (17 / 200)

def pair12 : Data where
  gainLo := (266253861 / 200000000)
  gainHi := (266309571 / 200000000)
  shiftedGain := (1331547851 / 1000000000)
  lowerLo := (6140674451 / 10000000000)
  lowerHi := (1536842661 / 2500000000)
  upperLo := (15200234997 / 10000000000)
  upperHi := (950781837 / 625000000)
  trialLo := (6147370591 / 10000000000)
  trialHi := (15200235091 / 10000000000)

theorem pair12_valid : pair12.Valid 24 24 1 2 costLo costHi := by
  constructor
  · norm_num [pair12, costLo, costHi, PairCost.meanReward]
  · norm_num [pair12, PairArea.peak]
  · norm_num [pair12]
  · norm_num [pair12, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair12, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def pair23 : Data where
  gainLo := (35055839 / 31250000)
  gainHi := (140261183 / 125000000)
  shiftedGain := (56104473 / 50000000)
  lowerLo := (2934080249 / 10000000000)
  lowerHi := (117605321 / 400000000)
  upperLo := (2305692857 / 2500000000)
  upperHi := (922920683 / 1000000000)
  trialLo := (147006649 / 500000000)
  trialHi := (368910859 / 400000000)

theorem pair23_valid : pair23.Valid 24 24 2 3 costLo costHi := by
  constructor
  · norm_num [pair23, costLo, costHi, PairCost.meanReward]
  · norm_num [pair23, PairArea.peak]
  · norm_num [pair23]
  · norm_num [pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [pair23, costLo, costHi, areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def gainLo : ℝ := (727135309 / 500000000)
def gainHi : ℝ := (1458630073 / 1000000000)
def auxLo : ℝ := pair23.gainLo - 1
def auxHi : ℝ := pair23.gainHi - 1

def rect23 : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
  pairBox 24 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) (2934080249 / 10000000000) (117605321 / 400000000) (2305692857 / 2500000000) (922920683 / 1000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect13 : PairBox 2 (3 / 2) 1 3 gainLo gainHi :=
  pairBox 24 1 3 gainLo gainHi (4775577773 / 10000000000) (4830546347 / 10000000000) (5258494431 / 5000000000) (10586803093 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def rect12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainHi - auxLo) (1540661141 / 2500000000) (6277302779 / 10000000000) (467660041 / 312500000) (189653697 / 125000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high13 : PairBox 2 (3 / 2) 1 3 gainHi gainHi :=
  pairBox 24 1 3 gainHi gainHi (2415273171 / 5000000000) (4830546347 / 10000000000) (5258494431 / 5000000000) (10516988867 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def high12 : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) :=
  pairBox 24 1 2 (gainHi - auxHi) (gainHi - auxLo) (1253947441 / 2000000000) (6277302779 / 10000000000) (467660041 / 312500000) (748932701 / 500000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low13 : PairBox 2 (3 / 2) 1 3 gainLo gainLo :=
  pairBox 24 1 3 gainLo gainLo (4775577773 / 10000000000) (2387788889 / 5000000000) (661675193 / 625000000) (10586803093 / 10000000000)
    (by norm_num [PairArea.peak])
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, PairCost.meanReward])
    (by norm_num)
    (by norm_num [gainLo, gainHi, auxLo, auxHi, pair12, pair23, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ])

def low12 : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainLo - auxLo) :=
  pairBox 24 1 2 (gainLo - auxHi) (gainLo - auxLo) (1540661141 / 2500000000) (3084983849 / 5000000000) (15158928959 / 10000000000) (189653697 / 125000000)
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
  apply outerAreas 24 24 (g0 := (727135307 / 500000000))
    (a := high13.lowerLo) (b := high13.upperHi)
    (a0 := (1193894437 / 2500000000)) (b0 := (2646700781 / 2500000000))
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

end Cell21

end ItoPort.ShapeTwoSuccessorCoverData
