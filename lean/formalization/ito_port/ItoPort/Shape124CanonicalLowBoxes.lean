import ItoPort.Shape124LowPremiumPair
import ItoPort.NormalizedFourThresholdChecker

/-! Finite root boxes for fixed-outer-gain canonical auxiliary shooting.
Every root sign is checked by rational finite polynomials; numerical root
approximations merely propose the endpoints and are not proof premises. -/

noncomputable section
namespace ItoPort.Shape124CanonicalLowBoxes
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x,p.powerLo,p.powerHi,hp.1,hp.2.1,Point.power_bounds hp⟩

def eta : ℝ := (19 / 20)
def zLo : ℝ := (88683585529 / 10000000000000)
def zHi : ℝ := (886835855293 / 100000000000000)
def wLo : ℝ := (63433253 / 200000000000)
def wHi : ℝ := (31716627 / 100000000000)

private def pair13_p0 : Point := ⟨(182811046937611 / 1000000000000000),(4627822746229831336307 / 500000000000000000000000),(1851129098491932534523 / 200000000000000000000000)⟩
private theorem pair13_p0_valid : pair13_p0.Valid := by
  norm_num [Point.Valid,pair13_p0]

private def pair13_p1 : Point := ⟨(571284521681 / 3125000000000),(9255645492502772067519 / 1000000000000000000000000),(28923892164071162711 / 3125000000000000000000)⟩
private theorem pair13_p1_valid : pair13_p1.Valid := by
  norm_num [Point.Valid,pair13_p1]

private def pair13_p2 : Point := ⟨(352670065272337 / 500000000000000),(76433526707605094844291 / 200000000000000000000000),(23885477096126592138841 / 62500000000000000000000)⟩
private theorem pair13_p2_valid : pair13_p2.Valid := by
  norm_num [Point.Valid,pair13_p2]

private def pair13_p3 : Point := ⟨(11020939539763 / 15625000000000),(191083816769130685379813 / 500000000000000000000000),(382167633538261370759627 / 1000000000000000000000000)⟩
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

private def pair23_p0 : Point := ⟨(59769858419137 / 1000000000000000),(17005476082351712289 / 40000000000000000000000),(212568451029396403613 / 500000000000000000000000)⟩
private theorem pair23_p0_valid : pair23_p0.Valid := by
  norm_num [Point.Valid,pair23_p0]

private def pair23_p1 : Point := ⟨(59769858794841 / 1000000000000000),(212568454711292881177 / 500000000000000000000000),(85027381884517152471 / 200000000000000000000000)⟩
private theorem pair23_p1_valid : pair23_p1.Valid := by
  norm_num [Point.Valid,pair23_p1]

private def pair23_p2 : Point := ⟨(71526875076953 / 125000000000000),(214753877085565373000009 / 1000000000000000000000000),(21475387708556537300001 / 100000000000000000000000)⟩
private theorem pair23_p2_valid : pair23_p2.Valid := by
  norm_num [Point.Valid,pair23_p2]

private def pair23_p3 : Point := ⟨(572215000664319 / 1000000000000000),(214753877135924166431083 / 1000000000000000000000000),(53688469283981041607771 / 250000000000000000000000)⟩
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

private def pair12_p0 : Point := ⟨(120553865463229 / 500000000000000),(992243968627987364913 / 50000000000000000000000),(19844879372559747298261 / 1000000000000000000000000)⟩
private theorem pair12_p0_valid : pair12_p0.Valid := by
  norm_num [Point.Valid,pair12_p0]

private def pair12_p1 : Point := ⟨(241107730999717 / 1000000000000000),(3968975877835004088141 / 200000000000000000000000),(9922439694587510220353 / 500000000000000000000000)⟩
private theorem pair12_p1_valid : pair12_p1.Valid := by
  norm_num [Point.Valid,pair12_p1]

private def pair12_p2 : Point := ⟨(12477208140879 / 12500000000000),(994983699014051351831637 / 1000000000000000000000000),(497491849507025675915819 / 500000000000000000000000)⟩
private theorem pair12_p2_valid : pair12_p2.Valid := by
  norm_num [Point.Valid,pair12_p2]

private def pair12_p3 : Point := ⟨(124772081415337 / 125000000000000),(994983699157914665077159 / 1000000000000000000000000),(24874592478947866626929 / 25000000000000000000000)⟩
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

private def low23_p0 : Point := ⟨(59769858419137 / 1000000000000000),(17005476082351712289 / 40000000000000000000000),(212568451029396403613 / 500000000000000000000000)⟩
private theorem low23_p0_valid : low23_p0.Valid := by
  norm_num [Point.Valid,low23_p0]

private def low23_p1 : Point := ⟨(29884929209571 / 500000000000000),(26571056378680675447 / 62500000000000000000000),(425136902058890807153 / 1000000000000000000000000)⟩
private theorem low23_p1_valid : low23_p1.Valid := by
  norm_num [Point.Valid,low23_p1]

private def low23_p2 : Point := ⟨(286107500332157 / 500000000000000),(107376938567959497796431 / 500000000000000000000000),(214753877135918995592863 / 1000000000000000000000000)⟩
private theorem low23_p2_valid : low23_p2.Valid := by
  norm_num [Point.Valid,low23_p2]

private def low23_p3 : Point := ⟨(572215000664319 / 1000000000000000),(214753877135924166431083 / 1000000000000000000000000),(53688469283981041607771 / 250000000000000000000000)⟩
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

private def low12_p0 : Point := ⟨(60276932749819 / 250000000000000),(992243969453750042321 / 50000000000000000000000),(19844879389075000846421 / 1000000000000000000000000)⟩
private theorem low12_p0_valid : low12_p0.Valid := by
  norm_num [Point.Valid,low12_p0]

private def low12_p1 : Point := ⟨(241107730999717 / 1000000000000000),(3968975877835004088141 / 200000000000000000000000),(9922439694587510220353 / 500000000000000000000000)⟩
private theorem low12_p1_valid : low12_p1.Valid := by
  norm_num [Point.Valid,low12_p1]

private def low12_p2 : Point := ⟨(12477208140879 / 12500000000000),(994983699014051351831637 / 1000000000000000000000000),(497491849507025675915819 / 500000000000000000000000)⟩
private theorem low12_p2_valid : low12_p2.Valid := by
  norm_num [Point.Valid,low12_p2]

private def low12_p3 : Point := ⟨(998176651270637 / 1000000000000000),(497491849507461034384361 / 500000000000000000000000),(994983699014922068768723 / 1000000000000000000000000)⟩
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

private def high23_p0 : Point := ⟨(14942464698709 / 250000000000000),(212568454711243881213 / 500000000000000000000000),(425136909422487762427 / 1000000000000000000000000)⟩
private theorem high23_p0_valid : high23_p0.Valid := by
  norm_num [Point.Valid,high23_p0]

private def high23_p1 : Point := ⟨(59769858794841 / 1000000000000000),(212568454711292881177 / 500000000000000000000000),(85027381884517152471 / 200000000000000000000000)⟩
private theorem high23_p1_valid : high23_p1.Valid := by
  norm_num [Point.Valid,high23_p1]

private def high23_p2 : Point := ⟨(71526875076953 / 125000000000000),(214753877085565373000009 / 1000000000000000000000000),(21475387708556537300001 / 100000000000000000000000)⟩
private theorem high23_p2_valid : high23_p2.Valid := by
  norm_num [Point.Valid,high23_p2]

private def high23_p3 : Point := ⟨(572215000615629 / 1000000000000000),(21475387708557054383823 / 100000000000000000000000),(214753877085570543838231 / 1000000000000000000000000)⟩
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

private def high12_p0 : Point := ⟨(120553865463229 / 500000000000000),(992243968627987364913 / 50000000000000000000000),(19844879372559747298261 / 1000000000000000000000000)⟩
private theorem high12_p0_valid : high12_p0.Valid := by
  norm_num [Point.Valid,high12_p0]

private def high12_p1 : Point := ⟨(2411077309269 / 10000000000000),(9922439686329996847147 / 500000000000000000000000),(3968975874531998738859 / 200000000000000000000000)⟩
private theorem high12_p1_valid : high12_p1.Valid := by
  norm_num [Point.Valid,high12_p1]

private def high12_p2 : Point := ⟨(998176651322379 / 1000000000000000),(198996739831408789627999 / 200000000000000000000000),(248745924789260987034999 / 250000000000000000000000)⟩
private theorem high12_p2_valid : high12_p2.Valid := by
  norm_num [Point.Valid,high12_p2]

private def high12_p3 : Point := ⟨(124772081415337 / 125000000000000),(994983699157914665077159 / 1000000000000000000000000),(24874592478947866626929 / 25000000000000000000000)⟩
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

end ItoPort.Shape124CanonicalLowBoxes
