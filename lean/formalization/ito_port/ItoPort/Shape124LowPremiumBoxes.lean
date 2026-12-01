import ItoPort.Shape124LowPremiumPair
import ItoPort.NormalizedFourThresholdChecker

/-! Finite root boxes for the explicit middle supersolution at eta=19/20.
The lower middle contact is exactly gamma=3/50; its level is the actual curve
there, rather than a computed approximate root or an optimal 2--3 value. -/

noncomputable section
namespace ItoPort.Shape124LowPremiumBoxes
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x,p.powerLo,p.powerHi,hp.1,hp.2.1,Point.power_bounds hp⟩

private def gammaPoint : Point := ⟨(3 / 50),(42966293419670584627 / 100000000000000000000000),(429662934196705846271 / 1000000000000000000000000)⟩
private theorem gammaPoint_valid : gammaPoint.Valid := by
  norm_num [gammaPoint,Point.Valid]
def gammaEndpoint : Endpoint (124/45) := endpoint gammaPoint gammaPoint_valid
def gammaBox : StateBox (124/45) := ⟨gammaEndpoint,gammaEndpoint,le_rfl⟩

def wLo : ℝ := (3202373922381 / 10000000000000000)
def wHi : ℝ := (200148370149 / 625000000000000)
def zLo : ℝ := (88683585529 / 10000000000000)
def zHi : ℝ := (886835855293 / 100000000000000)

theorem w_bounds : NormalizedPairArea.curve (124/45) (19/20) 2 3 (3/50) ∈ Icc wLo wHi := by
  have h := Point.curve_bounds gammaPoint_valid 40 (19/20) 2 3 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower,gammaPoint,Finset.sum_range_succ,Nat.factorial_succ])
    (by norm_num [gammaPoint])
    (by norm_num [coefficientLower,gammaPoint,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  exact ⟨le_trans (by norm_num [wLo,gammaPoint,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1,
    h.2.trans (by norm_num [wHi,gammaPoint,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def pair23_p0 : Point := ⟨(299999999999 / 5000000000000),(107415733548189828163 / 250000000000000000000000),(429662934192759312653 / 1000000000000000000000000)⟩
private theorem pair23_p0_valid : pair23_p0.Valid := by
  norm_num [Point.Valid,pair23_p0]

private def pair23_p1 : Point := ⟨(300000000001 / 5000000000000),(26853933387540773743 / 62500000000000000000000),(429662934200652379889 / 1000000000000000000000000)⟩
private theorem pair23_p1_valid : pair23_p1.Valid := by
  norm_num [Point.Valid,pair23_p1]

private def pair23_p2 : Point := ⟨(143046272983 / 250000000000),(107361473955879767445701 / 500000000000000000000000),(214722947911759534891403 / 1000000000000000000000000)⟩
private theorem pair23_p2_valid : pair23_p2.Valid := by
  norm_num [Point.Valid,pair23_p2]

private def pair23_p3 : Point := ⟨(5721850919323 / 10000000000000),(42944589582413951343333 / 200000000000000000000000),(107361473956034878358333 / 500000000000000000000000)⟩
private theorem pair23_p3_valid : pair23_p3.Valid := by
  norm_num [Point.Valid,pair23_p3]

def pair23 : PairBox (124/45) (19/20) 2 3 wLo wHi where
  lower := ⟨endpoint pair23_p0 pair23_p0_valid,endpoint pair23_p1 pair23_p1_valid,by norm_num [endpoint,pair23_p0,pair23_p1]⟩
  upper := ⟨endpoint pair23_p2 pair23_p2_valid,endpoint pair23_p3 pair23_p3_valid,by norm_num [endpoint,pair23_p2,pair23_p3]⟩
  lower_strict := by norm_num [endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  lower_peak := by norm_num [endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  upper_peak := by norm_num [endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  upper_strict := by norm_num [endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair23_p0_valid 40 (19/20) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p0])
      (by norm_num [coefficientLower,pair23_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair23_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair23_p1_valid 40 (19/20) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p1])
      (by norm_num [coefficientLower,pair23_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair23_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair23_p2_valid 40 (19/20) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p2])
      (by norm_num [coefficientLower,pair23_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair23_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair23_p3_valid 40 (19/20) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p3])
      (by norm_num [coefficientLower,pair23_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair23_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair13_p0 : Point := ⟨(2924976751 / 16000000000),(4627822746222088386737 / 500000000000000000000000),(370225819697767070939 / 40000000000000000000000)⟩
private theorem pair13_p0_valid : pair13_p0.Valid := by
  norm_num [Point.Valid,pair13_p0]

private def pair13_p1 : Point := ⟨(1828110469381 / 10000000000000),(1851129098505576867279 / 200000000000000000000000),(2313911373131971084099 / 250000000000000000000000)⟩
private theorem pair13_p1_valid : pair13_p1.Valid := by
  norm_num [Point.Valid,pair13_p1]

private def pair13_p2 : Point := ⟨(1410680261089 / 2000000000000),(191083816768882844713127 / 500000000000000000000000),(76433526707553137885251 / 200000000000000000000000)⟩
private theorem pair13_p2_valid : pair13_p2.Valid := by
  norm_num [Point.Valid,pair13_p2]

private def pair13_p3 : Point := ⟨(141068026109 / 200000000000),(9554190838462804936461 / 25000000000000000000000),(382167633538512197458441 / 1000000000000000000000000)⟩
private theorem pair13_p3_valid : pair13_p3.Valid := by
  norm_num [Point.Valid,pair13_p3]

def pair13 : PairBox (124/45) (19/20) 1 3 zLo zHi where
  lower := ⟨endpoint pair13_p0 pair13_p0_valid,endpoint pair13_p1 pair13_p1_valid,by norm_num [endpoint,pair13_p0,pair13_p1]⟩
  upper := ⟨endpoint pair13_p2 pair13_p2_valid,endpoint pair13_p3 pair13_p3_valid,by norm_num [endpoint,pair13_p2,pair13_p3]⟩
  lower_strict := by norm_num [endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  lower_peak := by norm_num [endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  upper_peak := by norm_num [endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  upper_strict := by norm_num [endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair13_p0_valid 40 (19/20) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p0])
      (by norm_num [coefficientLower,pair13_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair13_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair13_p1_valid 40 (19/20) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p1])
      (by norm_num [coefficientLower,pair13_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair13_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair13_p2_valid 40 (19/20) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p2])
      (by norm_num [coefficientLower,pair13_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair13_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair13_p3_valid 40 (19/20) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p3])
      (by norm_num [coefficientLower,pair13_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair13_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair12_p0 : Point := ⟨(9416523543 / 39062500000),(19834736582246902041079 / 1000000000000000000000000),(495868414556172551027 / 25000000000000000000000)⟩
private theorem pair12_p0_valid : pair12_p0.Valid := by
  norm_num [Point.Valid,pair12_p0]

private def pair12_p1 : Point := ⟨(301328753377 / 1250000000000),(1983473658242828439497 / 100000000000000000000000),(19834736582428284394971 / 1000000000000000000000000)⟩
private theorem pair12_p1_valid : pair12_p1.Valid := by
  norm_num [Point.Valid,pair12_p1]

private def pair12_p2 : Point := ⟨(2495521565729 / 2500000000000),(248767882147395779391327 / 250000000000000000000000),(995071528589583117565309 / 1000000000000000000000000)⟩
private theorem pair12_p2_valid : pair12_p2.Valid := by
  norm_num [Point.Valid,pair12_p2]

private def pair12_p3 : Point := ⟨(4991043131461 / 5000000000000),(497535764295615627461253 / 500000000000000000000000),(995071528591231254922507 / 1000000000000000000000000)⟩
private theorem pair12_p3_valid : pair12_p3.Valid := by
  norm_num [Point.Valid,pair12_p3]

def pair12 : PairBox (124/45) (19/20) 1 2 (zLo-wHi) (zHi-wLo) where
  lower := ⟨endpoint pair12_p0 pair12_p0_valid,endpoint pair12_p1 pair12_p1_valid,by norm_num [endpoint,pair12_p0,pair12_p1]⟩
  upper := ⟨endpoint pair12_p2 pair12_p2_valid,endpoint pair12_p3 pair12_p3_valid,by norm_num [endpoint,pair12_p2,pair12_p3]⟩
  lower_strict := by norm_num [endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  lower_peak := by norm_num [endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  upper_peak := by norm_num [endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  upper_strict := by norm_num [endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair12_p0_valid 40 (19/20) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p0])
      (by norm_num [coefficientLower,pair12_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair12_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair12_p1_valid 40 (19/20) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p1])
      (by norm_num [coefficientLower,pair12_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair12_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair12_p2_valid 40 (19/20) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p2])
      (by norm_num [coefficientLower,pair12_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair12_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair12_p3_valid 40 (19/20) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p3])
      (by norm_num [coefficientLower,pair12_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [zLo,zHi,wLo,wHi,endpoint,pair12_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle (124/45) (19/20) zLo zHi wLo wHi where
  pair23 := pair23
  pair13 := pair13
  pair12 := pair12
  gamma_a := by norm_num [pair23, pair13, pair12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3]
  a_u := by norm_num [pair23, pair13, pair12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3]
  u_zeta := by norm_num [pair23, pair13, pair12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3]
  zeta_b := by norm_num [pair23, pair13, pair12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3]
  b_beta := by norm_num [pair23, pair13, pair12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3]

end ItoPort.Shape124LowPremiumBoxes
