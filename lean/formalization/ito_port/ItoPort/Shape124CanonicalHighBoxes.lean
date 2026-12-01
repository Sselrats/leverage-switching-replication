import ItoPort.Shape124NominalPairs
import ItoPort.NormalizedFourThresholdChecker

/-! Finite root boxes for fixed-outer-gain canonical auxiliary shooting.
Every root sign is checked by rational finite polynomials; numerical root
approximations merely propose the endpoints and are not proof premises. -/

noncomputable section
namespace ItoPort.Shape124CanonicalHighBoxes
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x,p.powerLo,p.powerHi,hp.1,hp.2.1,Point.power_bounds hp⟩

def eta : ℝ := (3 / 2)
def zLo : ℝ := (8235342283143 / 100000000000000)
def zHi : ℝ := (4117671141573 / 50000000000000)
def wLo : ℝ := (3330538513 / 250000000000)
def wHi : ℝ := (13322154057 / 1000000000000)

private def pair13_p0 : Point := ⟨(451098501855481 / 1000000000000000),(6969564007017236942579 / 62500000000000000000000),(22302604822455158216253 / 200000000000000000000000)⟩
private theorem pair13_p0_valid : pair13_p0.Valid := by
  norm_num [Point.Valid,pair13_p0]

private def pair13_p1 : Point := ⟨(225549250927807 / 500000000000000),(111513024112366388332497 / 1000000000000000000000000),(55756512056183194166249 / 500000000000000000000000)⟩
private theorem pair13_p1_valid : pair13_p1.Valid := by
  norm_num [Point.Valid,pair13_p1]

private def pair13_p2 : Point := ⟨(1071557006029111 / 1000000000000000),(1209786605891945808301099 / 1000000000000000000000000),(12097866058919458083011 / 10000000000000000000000)⟩
private theorem pair13_p2_valid : pair13_p2.Valid := by
  norm_num [Point.Valid,pair13_p2]

private def pair13_p3 : Point := ⟨(53577850301463 / 50000000000000),(1209786605892409350131761 / 1000000000000000000000000),(604893302946204675065881 / 500000000000000000000000)⟩
private theorem pair13_p3_valid : pair13_p3.Valid := by
  norm_num [Point.Valid,pair13_p3]

def pair13 : PairBox (124/45) eta 1 3 zLo zHi where
  lower := ⟨endpoint pair13_p0 pair13_p0_valid,endpoint pair13_p1 pair13_p1_valid,by norm_num [endpoint,pair13_p0,pair13_p1]⟩
  upper := ⟨endpoint pair13_p2 pair13_p2_valid,endpoint pair13_p3 pair13_p3_valid,by norm_num [endpoint,pair13_p2,pair13_p3]⟩
  lower_strict := by norm_num [eta,endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,pair13_p0, pair13_p1, pair13_p2, pair13_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair13_p0_valid 40 eta 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p0])
      (by norm_num [eta,coefficientLower,pair13_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair13_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair13_p1_valid 40 eta 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p1])
      (by norm_num [eta,coefficientLower,pair13_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair13_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair13_p2_valid 40 eta 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p2])
      (by norm_num [eta,coefficientLower,pair13_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair13_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair13_p3_valid 40 eta 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair13_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair13_p3])
      (by norm_num [eta,coefficientLower,pair13_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair13_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair23_p0 : Point := ⟨(24201837079191 / 100000000000000),(20052099505650031586091 / 1000000000000000000000000),(5013024876412507896523 / 250000000000000000000000)⟩
private theorem pair23_p0_valid : pair23_p0.Valid := by
  norm_num [Point.Valid,pair23_p0]

private def pair23_p1 : Point := ⟨(60504592709897 / 250000000000000),(10026049758267644689409 / 500000000000000000000000),(20052099516535289378819 / 1000000000000000000000000)⟩
private theorem pair23_p1_valid : pair23_p1.Valid := by
  norm_num [Point.Valid,pair23_p1]

private def pair23_p2 : Point := ⟨(923597800120321 / 1000000000000000),(200828892805995596993309 / 250000000000000000000000),(803315571223982387973237 / 1000000000000000000000000)⟩
private theorem pair23_p2_valid : pair23_p2.Valid := by
  norm_num [Point.Valid,pair23_p2]

private def pair23_p3 : Point := ⟨(230899450038297 / 250000000000000),(50207223206422156723851 / 62500000000000000000000),(803315571302754507581617 / 1000000000000000000000000)⟩
private theorem pair23_p3_valid : pair23_p3.Valid := by
  norm_num [Point.Valid,pair23_p3]

def pair23 : PairBox (124/45) eta 2 3 wLo wHi where
  lower := ⟨endpoint pair23_p0 pair23_p0_valid,endpoint pair23_p1 pair23_p1_valid,by norm_num [endpoint,pair23_p0,pair23_p1]⟩
  upper := ⟨endpoint pair23_p2 pair23_p2_valid,endpoint pair23_p3 pair23_p3_valid,by norm_num [endpoint,pair23_p2,pair23_p3]⟩
  lower_strict := by norm_num [eta,endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,pair23_p0, pair23_p1, pair23_p2, pair23_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair23_p0_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p0])
      (by norm_num [eta,coefficientLower,pair23_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair23_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair23_p1_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p1])
      (by norm_num [eta,coefficientLower,pair23_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair23_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair23_p2_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p2])
      (by norm_num [eta,coefficientLower,pair23_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair23_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair23_p3_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair23_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair23_p3])
      (by norm_num [eta,coefficientLower,pair23_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair23_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair12_p0 : Point := ⟨(295271417506877 / 500000000000000),(46849022399651997191851 / 200000000000000000000000),(29280638999782498244907 / 125000000000000000000000)⟩
private theorem pair12_p0_valid : pair12_p0.Valid := by
  norm_num [Point.Valid,pair12_p0]

private def pair12_p1 : Point := ⟨(590542835051897 / 1000000000000000),(234245112039951066565673 / 1000000000000000000000000),(117122556019975533282837 / 500000000000000000000000)⟩
private theorem pair12_p1_valid : pair12_p1.Valid := by
  norm_num [Point.Valid,pair12_p1]

private def pair12_p2 : Point := ⟨(782696294283583 / 500000000000000),(859478961987205771142017 / 250000000000000000000000),(3437915847948823084568069 / 1000000000000000000000000)⟩
private theorem pair12_p2_valid : pair12_p2.Valid := by
  norm_num [Point.Valid,pair12_p2]

private def pair12_p3 : Point := ⟨(12229629598753 / 7812500000000),(3437915848391920280562643 / 1000000000000000000000000),(859478962097980070140661 / 250000000000000000000000)⟩
private theorem pair12_p3_valid : pair12_p3.Valid := by
  norm_num [Point.Valid,pair12_p3]

def pair12 : PairBox (124/45) eta 1 2 (zLo-wHi) (zHi-wLo) where
  lower := ⟨endpoint pair12_p0 pair12_p0_valid,endpoint pair12_p1 pair12_p1_valid,by norm_num [endpoint,pair12_p0,pair12_p1]⟩
  upper := ⟨endpoint pair12_p2 pair12_p2_valid,endpoint pair12_p3 pair12_p3_valid,by norm_num [endpoint,pair12_p2,pair12_p3]⟩
  lower_strict := by norm_num [eta,endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,pair12_p0, pair12_p1, pair12_p2, pair12_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair12_p0_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p0])
      (by norm_num [eta,coefficientLower,pair12_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair12_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair12_p1_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p1])
      (by norm_num [eta,coefficientLower,pair12_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair12_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair12_p2_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p2])
      (by norm_num [eta,coefficientLower,pair12_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair12_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair12_p3_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,pair12_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [pair12_p3])
      (by norm_num [eta,coefficientLower,pair12_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,pair12_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def low23_p0 : Point := ⟨(24201837079191 / 100000000000000),(20052099505650031586091 / 1000000000000000000000000),(5013024876412507896523 / 250000000000000000000000)⟩
private theorem low23_p0_valid : low23_p0.Valid := by
  norm_num [Point.Valid,low23_p0]

private def low23_p1 : Point := ⟨(48403674158383 / 200000000000000),(10026049752825586562467 / 500000000000000000000000),(4010419901130234624987 / 200000000000000000000000)⟩
private theorem low23_p1_valid : low23_p1.Valid := by
  norm_num [Point.Valid,low23_p1]

private def low23_p2 : Point := ⟨(923597800153183 / 1000000000000000),(25103611603210703878593 / 31250000000000000000000),(803315571302742524114977 / 1000000000000000000000000)⟩
private theorem low23_p2_valid : low23_p2.Valid := by
  norm_num [Point.Valid,low23_p2]

private def low23_p3 : Point := ⟨(230899450038297 / 250000000000000),(50207223206422156723851 / 62500000000000000000000),(803315571302754507581617 / 1000000000000000000000000)⟩
private theorem low23_p3_valid : low23_p3.Valid := by
  norm_num [Point.Valid,low23_p3]

def low23 : PairBox (124/45) eta 2 3 wLo wLo where
  lower := ⟨endpoint low23_p0 low23_p0_valid,endpoint low23_p1 low23_p1_valid,by norm_num [endpoint,low23_p0,low23_p1]⟩
  upper := ⟨endpoint low23_p2 low23_p2_valid,endpoint low23_p3 low23_p3_valid,by norm_num [endpoint,low23_p2,low23_p3]⟩
  lower_strict := by norm_num [eta,endpoint,low23_p0, low23_p1, low23_p2, low23_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,low23_p0, low23_p1, low23_p2, low23_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,low23_p0, low23_p1, low23_p2, low23_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,low23_p0, low23_p1, low23_p2, low23_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds low23_p0_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low23_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low23_p0])
      (by norm_num [eta,coefficientLower,low23_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low23_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds low23_p1_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low23_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low23_p1])
      (by norm_num [eta,coefficientLower,low23_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low23_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds low23_p2_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low23_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low23_p2])
      (by norm_num [eta,coefficientLower,low23_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low23_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds low23_p3_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low23_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low23_p3])
      (by norm_num [eta,coefficientLower,low23_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low23_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def low12_p0 : Point := ⟨(118108567010333 / 200000000000000),(58561278009924371452909 / 250000000000000000000000),(234245112039697485811637 / 1000000000000000000000000)⟩
private theorem low12_p0_valid : low12_p0.Valid := by
  norm_num [Point.Valid,low12_p0]

private def low12_p1 : Point := ⟨(590542835051897 / 1000000000000000),(234245112039951066565673 / 1000000000000000000000000),(117122556019975533282837 / 500000000000000000000000)⟩
private theorem low12_p1_valid : low12_p1.Valid := by
  norm_num [Point.Valid,low12_p1]

private def low12_p2 : Point := ⟨(782696294283583 / 500000000000000),(859478961987205771142017 / 250000000000000000000000),(3437915847948823084568069 / 1000000000000000000000000)⟩
private theorem low12_p2_valid : low12_p2.Valid := by
  norm_num [Point.Valid,low12_p2]

private def low12_p3 : Point := ⟨(195674073570951 / 125000000000000),(1718957923975748979530487 / 500000000000000000000000),(137516633918059918362439 / 40000000000000000000000)⟩
private theorem low12_p3_valid : low12_p3.Valid := by
  norm_num [Point.Valid,low12_p3]

def low12 : PairBox (124/45) eta 1 2 (zLo-wLo) (zHi-wLo) where
  lower := ⟨endpoint low12_p0 low12_p0_valid,endpoint low12_p1 low12_p1_valid,by norm_num [endpoint,low12_p0,low12_p1]⟩
  upper := ⟨endpoint low12_p2 low12_p2_valid,endpoint low12_p3 low12_p3_valid,by norm_num [endpoint,low12_p2,low12_p3]⟩
  lower_strict := by norm_num [eta,endpoint,low12_p0, low12_p1, low12_p2, low12_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,low12_p0, low12_p1, low12_p2, low12_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,low12_p0, low12_p1, low12_p2, low12_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,low12_p0, low12_p1, low12_p2, low12_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds low12_p0_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low12_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low12_p0])
      (by norm_num [eta,coefficientLower,low12_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low12_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds low12_p1_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low12_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low12_p1])
      (by norm_num [eta,coefficientLower,low12_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low12_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds low12_p2_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low12_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low12_p2])
      (by norm_num [eta,coefficientLower,low12_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low12_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds low12_p3_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,low12_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [low12_p3])
      (by norm_num [eta,coefficientLower,low12_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,low12_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def high23_p0 : Point := ⟨(242018370839583 / 1000000000000000),(802083980661365913599 / 40000000000000000000000),(2506512439566768479997 / 125000000000000000000000)⟩
private theorem high23_p0_valid : high23_p0.Valid := by
  norm_num [Point.Valid,high23_p0]

private def high23_p1 : Point := ⟨(60504592709897 / 250000000000000),(10026049758267644689409 / 500000000000000000000000),(20052099516535289378819 / 1000000000000000000000000)⟩
private theorem high23_p1_valid : high23_p1.Valid := by
  norm_num [Point.Valid,high23_p1]

private def high23_p2 : Point := ⟨(923597800120321 / 1000000000000000),(200828892805995596993309 / 250000000000000000000000),(803315571223982387973237 / 1000000000000000000000000)⟩
private theorem high23_p2_valid : high23_p2.Valid := by
  norm_num [Point.Valid,high23_p2]

private def high23_p3 : Point := ⟨(461798900060163 / 500000000000000),(6426524569791954971519 / 8000000000000000000000),(200828892805998592859969 / 250000000000000000000000)⟩
private theorem high23_p3_valid : high23_p3.Valid := by
  norm_num [Point.Valid,high23_p3]

def high23 : PairBox (124/45) eta 2 3 wHi wHi where
  lower := ⟨endpoint high23_p0 high23_p0_valid,endpoint high23_p1 high23_p1_valid,by norm_num [endpoint,high23_p0,high23_p1]⟩
  upper := ⟨endpoint high23_p2 high23_p2_valid,endpoint high23_p3 high23_p3_valid,by norm_num [endpoint,high23_p2,high23_p3]⟩
  lower_strict := by norm_num [eta,endpoint,high23_p0, high23_p1, high23_p2, high23_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,high23_p0, high23_p1, high23_p2, high23_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,high23_p0, high23_p1, high23_p2, high23_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,high23_p0, high23_p1, high23_p2, high23_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds high23_p0_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high23_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high23_p0])
      (by norm_num [eta,coefficientLower,high23_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high23_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds high23_p1_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high23_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high23_p1])
      (by norm_num [eta,coefficientLower,high23_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high23_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds high23_p2_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high23_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high23_p2])
      (by norm_num [eta,coefficientLower,high23_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high23_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds high23_p3_valid 40 eta 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high23_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high23_p3])
      (by norm_num [eta,coefficientLower,high23_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high23_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def high12_p0 : Point := ⟨(295271417506877 / 500000000000000),(46849022399651997191851 / 200000000000000000000000),(29280638999782498244907 / 125000000000000000000000)⟩
private theorem high12_p0_valid : high12_p0.Valid := by
  norm_num [Point.Valid,high12_p0]

private def high12_p1 : Point := ⟨(590542835013987 / 1000000000000000),(117122555999257329866877 / 500000000000000000000000),(46849022399702931946751 / 200000000000000000000000)⟩
private theorem high12_p1_valid : high12_p1.Valid := by
  norm_num [Point.Valid,high12_p1]

private def high12_p2 : Point := ⟨(782696294319971 / 500000000000000),(1718957924194622703034759 / 500000000000000000000000),(3437915848389245406069519 / 1000000000000000000000000)⟩
private theorem high12_p2_valid : high12_p2.Valid := by
  norm_num [Point.Valid,high12_p2]

private def high12_p3 : Point := ⟨(12229629598753 / 7812500000000),(3437915848391920280562643 / 1000000000000000000000000),(859478962097980070140661 / 250000000000000000000000)⟩
private theorem high12_p3_valid : high12_p3.Valid := by
  norm_num [Point.Valid,high12_p3]

def high12 : PairBox (124/45) eta 1 2 (zLo-wHi) (zHi-wHi) where
  lower := ⟨endpoint high12_p0 high12_p0_valid,endpoint high12_p1 high12_p1_valid,by norm_num [endpoint,high12_p0,high12_p1]⟩
  upper := ⟨endpoint high12_p2 high12_p2_valid,endpoint high12_p3 high12_p3_valid,by norm_num [endpoint,high12_p2,high12_p3]⟩
  lower_strict := by norm_num [eta,endpoint,high12_p0, high12_p1, high12_p2, high12_p3,PairArea.peak]
  lower_peak := by norm_num [eta,endpoint,high12_p0, high12_p1, high12_p2, high12_p3,PairArea.peak]
  upper_peak := by norm_num [eta,endpoint,high12_p0, high12_p1, high12_p2, high12_p3,PairArea.peak]
  upper_strict := by norm_num [eta,endpoint,high12_p0, high12_p1, high12_p2, high12_p3,PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds high12_p0_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high12_p0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high12_p0])
      (by norm_num [eta,coefficientLower,high12_p0,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high12_p0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds high12_p1_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high12_p1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high12_p1])
      (by norm_num [eta,coefficientLower,high12_p1,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high12_p1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds high12_p2_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high12_p2,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high12_p2])
      (by norm_num [eta,coefficientLower,high12_p2,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high12_p2,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds high12_p3_valid 40 eta 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,high12_p3,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [high12_p3])
      (by norm_num [eta,coefficientLower,high12_p3,RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [eta,zLo,zHi,wLo,wHi,endpoint,high12_p3,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

def rectangle : Rectangle (124/45) eta zLo zHi wLo wHi where
  pair23 := pair23
  pair13 := pair13
  pair12 := pair12
  gamma_a := by norm_num [pair13, pair23, pair12, low23, low12, high23, high12, endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low23_p0, low23_p1, low23_p2, low23_p3, low12_p0, low12_p1, low12_p2, low12_p3, high23_p0, high23_p1, high23_p2, high23_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  a_u := by norm_num [pair13, pair23, pair12, low23, low12, high23, high12, endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low23_p0, low23_p1, low23_p2, low23_p3, low12_p0, low12_p1, low12_p2, low12_p3, high23_p0, high23_p1, high23_p2, high23_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  u_zeta := by norm_num [pair13, pair23, pair12, low23, low12, high23, high12, endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low23_p0, low23_p1, low23_p2, low23_p3, low12_p0, low12_p1, low12_p2, low12_p3, high23_p0, high23_p1, high23_p2, high23_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  zeta_b := by norm_num [pair13, pair23, pair12, low23, low12, high23, high12, endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low23_p0, low23_p1, low23_p2, low23_p3, low12_p0, low12_p1, low12_p2, low12_p3, high23_p0, high23_p1, high23_p2, high23_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  b_beta := by norm_num [pair13, pair23, pair12, low23, low12, high23, high12, endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low23_p0, low23_p1, low23_p2, low23_p3, low12_p0, low12_p1, low12_p2, low12_p3, high23_p0, high23_p1, high23_p2, high23_p3, high12_p0, high12_p1, high12_p2, high12_p3]

end ItoPort.Shape124CanonicalHighBoxes
