import ItoPort.RationalPairQuadrature

/-!
# Integer-arithmetic endpoint witnesses for shape 124/45

A point stores rational bounds on x^(124/45), checked solely by 45th and
124th integer powers. The remaining curve and area bounds are finite sums.
-/
noncomputable section
namespace ItoPort.Shape124NumericKernel
open Set Switching RationalPairQuadrature

structure Point where
  x : ℝ
  powerLo : ℝ
  powerHi : ℝ

def Point.Valid (p : Point) : Prop :=
  0 < p.x ∧ 0 < p.powerLo ∧ 0 ≤ p.powerHi ∧
    p.powerLo^45 ≤ p.x^124 ∧ p.x^124 ≤ p.powerHi^45

theorem Point.power_bounds {p : Point} (hp : p.Valid) :
    p.x^((124:ℝ)/45) ∈ Icc p.powerLo p.powerHi := by
  exact RationalPowerBounds.rpow_rat_bounds hp.1.le 124 45 (by norm_num)
    hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

theorem Point.curve_bounds {p : Point} (hp : p.Valid) (N : ℕ) (eta i j : ℝ)
    (hij : i ≤ j) (hE : 0 < RationalPowerBounds.expLower N ((124/45)*p.x))
    (hR : (124/45)*p.x/((N:ℝ)+1) ≤ 1/2)
    (hC : 0 ≤ coefficientLower (124/45) eta i j N p.x) :
    NormalizedPairArea.curve (124/45) eta i j p.x ∈
      Icc (curveLower (124/45) eta i j N p.x p.powerLo)
        (curveUpper (124/45) eta i j N p.x p.powerHi) :=
  RationalPairQuadrature.curve_bounds (by norm_num) N hij hp.1 hp.2.1.le
    (Point.power_bounds hp) hE hR hC

theorem Point.bandArea_bounds {a b : Point} (ha : a.Valid) (hb : b.Valid)
    (N : ℕ) (eta i j z : ℝ) (hab : a.x ≤ b.x)
    (hR : (124/45)*b.x/((N:ℝ)+1) ≤ 1/2) :
    PairArea.bandArea (124/45) eta i j a.x b.x (NormalizedPairArea.gain (124/45) eta i z) ∈
      Icc (areaLower (124/45) eta i j z N a.x b.x a.powerLo a.powerHi b.powerLo b.powerHi)
        (areaUpper (124/45) eta i j z N a.x b.x a.powerLo a.powerHi b.powerLo b.powerHi) :=
  RationalPairQuadrature.bandArea_bounds (by norm_num) eta i j z N ha.1 hab ha.2.1 hb.2.1
    (Point.power_bounds ha) (Point.power_bounds hb) RationalScaleBounds.shape124_nonresonant hR

end ItoPort.Shape124NumericKernel
