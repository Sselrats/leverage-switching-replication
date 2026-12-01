import ItoPort.ExtendedPayoffScaling
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.Hom.CompleteLattice

/-! Extended-real objective changes under positive payoff and clock units. -/

noncomputable section
namespace ItoPort.ERealClockScaling
open Filter
open scoped Topology

def scaleOrderIso (a : ℝ) (ha : 0 < a) : EReal ≃o EReal where
  toFun x := (a : EReal) * x
  invFun x := (a⁻¹ : ℝ) * x
  left_inv x := by
    dsimp
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
  right_inv x := by
    dsimp
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul]
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      change (a : EReal) * x ≤ (a : EReal) * y at h
      have hh := mul_le_mul_of_nonneg_left h
        (show (0 : EReal) ≤ (a⁻¹ : ℝ) from EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul] using hh
    · intro h
      exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ha.le)

theorem iSup_scale {ι : Sort*} (a : ℝ) (ha : 0 < a) (f : ι → EReal) :
    (⨆ i, (a : EReal) * f i) = (a : EReal) * ⨆ i, f i :=
  (map_iSup (scaleOrderIso a ha) f).symm

theorem liminf_mul_clock (k : ℝ) (hk : 0 < k) (f : ℝ → EReal) :
    liminf (fun t => f (k * t)) atTop = liminf f atTop := by
  have hm : map (fun t : ℝ => k * t) atTop = atTop := (OrderIso.mulLeft₀ k hk).map_atTop
  rw [← Function.comp_def, liminf, liminf, ← map_map, hm]

theorem scaled_average (theta k t : ℝ) (z : EReal) :
    ((theta / k : ℝ) : EReal) * z / (t : EReal) =
      (theta : EReal) * (z / ((k * t : ℝ) : EReal)) := by
  rw [EReal.coe_div, EReal.coe_mul, EReal.mul_div_right,
    EReal.div_div, EReal.mul_div]

end ItoPort.ERealClockScaling
