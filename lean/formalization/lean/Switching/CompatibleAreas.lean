import Switching.ActivePairBias
import Switching.PairCurveSmooth

/-!
# Actual three-label contact curves and oriented areas

These are the quantities in v5.5's compatible full certificate. The root
order is an explicit local hypothesis of that result. No certificate,
value identity, or derivative of an area is assumed in this data.
-/

noncomputable section
namespace Switching.CompatibleAreas
open Set MeasureTheory

def middleIncrement (F eta x : ℝ) : ℝ :=
  PairArea.curve F eta 2 3 x - PairCost.meanReward eta 2

theorem curve_decomposition (F eta x : ℝ) :
    PairArea.curve F eta 1 3 x = PairArea.curve F eta 1 2 x + middleIncrement F eta x := by
  unfold middleIncrement PairArea.curve PairCost.pairCurve PairCost.meanReward
  ring

theorem middleIncrement_eq (F eta x : ℝ) :
    middleIncrement F eta x = (eta - 5 / 2) * GreenPoisson.cumulative F x +
      (5 / 2 : ℝ) * GreenPoisson.flux F x := by
  unfold middleIncrement PairArea.curve PairCost.pairCurve PairCost.meanReward
    GreenPoisson.cumulative GreenPoisson.flux
  ring

def area13 (F eta g a b : ℝ) : ℝ :=
  ∫ x in a..b, (PairArea.curve F eta 1 3 x - g) / GreenPoisson.flux F x

def area12 (F eta g k u beta : ℝ) : ℝ :=
  ∫ x in u..beta, (PairArea.curve F eta 1 2 x - g + k) / GreenPoisson.flux F x

def area23 (F eta k gamma zeta : ℝ) : ℝ :=
  ∫ x in gamma..zeta, (middleIncrement F eta x - k) / GreenPoisson.flux F x

/-- The second integral is oriented from a to gamma, as in the manuscript. -/
def coupling (F eta g k gamma a beta : ℝ) : ℝ :=
  (∫ x in a..beta, (PairArea.curve F eta 1 2 x - g + k) / GreenPoisson.flux F x) +
    ∫ x in a..gamma, (middleIncrement F eta x - k) / GreenPoisson.flux F x

structure RootOrder (F eta g k gamma a u zeta b beta : ℝ) : Prop where
  parameter : 1 < F
  premium : 0 < eta
  gamma_pos : 0 < gamma
  gamma_lt_a : gamma < a
  a_lt_u : a < u
  u_lt_zeta : u < zeta
  zeta_lt_b : zeta < b
  b_lt_beta : b < beta
  gamma_lt_peak : gamma < PairArea.peak eta 2 3
  peak_lt_beta : PairArea.peak eta 1 2 < beta
  a_root : PairArea.curve F eta 1 3 a = g
  b_root : PairArea.curve F eta 1 3 b = g
  u_root : PairArea.curve F eta 1 2 u = g - k
  beta_root : PairArea.curve F eta 1 2 beta = g - k
  gamma_root : middleIncrement F eta gamma = k
  zeta_root : middleIncrement F eta zeta = k

namespace RootOrder
variable {F eta g k gamma a u zeta b beta : ℝ}
variable (h : RootOrder F eta g k gamma a u zeta b beta)
include h

theorem a_pos : 0 < a := h.gamma_pos.trans h.gamma_lt_a
theorem u_pos : 0 < u := h.a_pos.trans h.a_lt_u
theorem zeta_pos : 0 < zeta := h.u_pos.trans h.u_lt_zeta
theorem b_pos : 0 < b := h.zeta_pos.trans h.zeta_lt_b
theorem beta_pos : 0 < beta := h.b_pos.trans h.b_lt_beta
theorem a_lt_b : a < b := h.a_lt_u.trans (h.u_lt_zeta.trans h.zeta_lt_b)
theorem a_lt_beta : a < beta := h.a_lt_b.trans h.b_lt_beta
theorem gamma_lt_zeta : gamma < zeta := h.gamma_lt_a.trans (h.a_lt_u.trans h.u_lt_zeta)
theorem gamma_lt_beta : gamma < beta := h.gamma_lt_a.trans h.a_lt_beta
theorem u_lt_beta : u < beta := h.u_lt_zeta.trans (h.zeta_lt_b.trans h.b_lt_beta)

end RootOrder

structure FourBounds (F eta cost g k gamma a u zeta b beta : ℝ) : Prop where
  coupling_nonneg : 0 ≤ coupling F eta g k gamma a beta
  coupling_le : coupling F eta g k gamma a beta ≤ cost
  outer_diff_nonneg : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta
  outer_diff_le : area13 F eta g a b - coupling F eta g k gamma a beta ≤ cost
  area12_nonneg : 0 ≤ area12 F eta g k u beta
  area12_le : area12 F eta g k u beta ≤ 2 * cost
  area23_nonneg : 0 ≤ area23 F eta k gamma zeta
  area23_le : area23 F eta k gamma zeta ≤ 2 * cost

theorem FourBounds.cost_nonneg {F eta cost g k gamma a u zeta b beta : ℝ}
    (h : FourBounds F eta cost g k gamma a u zeta b beta) : 0 ≤ cost :=
  h.coupling_nonneg.trans h.coupling_le

end Switching.CompatibleAreas
end
