import Switching.ContactArea

/-!
# Exact removal of the common Gamma scale from pair areas

qScale=F^(F-1)/Gamma(F) is positive. Subtracting the lower holding reward
and dividing the pair curve and gain by qScale removes this common factor
from the signed band area, positive-part area, root equations, and the
smoothing ratio. In particular the intervention cost in H=2*cost is not
rescaled. No numerical bound on Gamma(F) is assumed.
-/

noncomputable section
namespace ItoPort.NormalizedPairArea
open Switching Set MeasureTheory

def qScale (F : ℝ) : ℝ := CIRRatio.gammaNormalization F / F
def flux (F x : ℝ) : ℝ := x ^ F * Real.exp (-F * x)
def curve (F eta i j x : ℝ) : ℝ :=
  flux F x * ((j - i) * ((eta - (i + j) / 2) * ThetaKernel.theta F x + (i + j) / 2))
def gain (F eta i z : ℝ) : ℝ := PairCost.meanReward eta i + qScale F * z

theorem qScale_pos {F : ℝ} (hF : 1 < F) : 0 < qScale F :=
  div_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
    (ThetaKernel.parameter_pos hF)

theorem flux_pos {F x : ℝ} (hx : 0 < x) : 0 < flux F x :=
  mul_pos (Real.rpow_pos_of_pos hx F) (Real.exp_pos _)

theorem qScale_eq {F : ℝ} (hF : 1 < F) :
    qScale F = F ^ (F - 1) / Real.Gamma F := by
  have hpow : F ^ F = F ^ (F - 1) * F := by
    simpa using Real.rpow_add_one (ThetaKernel.parameter_pos hF).ne' (F - 1)
  unfold qScale CIRRatio.gammaNormalization
  rw [hpow]
  field_simp [(ThetaKernel.parameter_pos hF).ne']

theorem actual_flux_eq {F x : ℝ} (_hF : 1 < F) (hx : 0 < x) :
    GreenPoisson.flux F x = qScale F * flux F x := by
  have hp : x ^ F = x ^ (F - 1) * x := by
    simpa using Real.rpow_add_one hx.ne' (F - 1)
  unfold GreenPoisson.flux CIRRatio.flux CIRRatio.density qScale flux
  rw [hp]
  ring

theorem actual_curve_eq {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    PairArea.curve F eta i j x = gain F eta i (curve F eta i j x) := by
  have h := PairArea.curve_sub_anchor_div_flux hF hx eta i j
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  rw [div_eq_iff hq] at h
  rw [actual_flux_eq hF hx] at h
  unfold gain curve CycleNumerator.pairResidual EdgeCeiling.residual at *
  nlinarith [h]

theorem root_iff {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j z : ℝ) :
    PairArea.curve F eta i j x = gain F eta i z ↔ curve F eta i j x = z := by
  rw [actual_curve_eq hF hx]
  unfold gain
  constructor
  · intro h
    nlinarith [qScale_pos hF]
  · intro h
    rw [h]

theorem curve_ratio_eq {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j z : ℝ) :
    (PairArea.curve F eta i j x - gain F eta i z) / GreenPoisson.flux F x =
      (curve F eta i j x - z) / flux F x := by
  rw [actual_curve_eq hF hx, actual_flux_eq hF hx]
  unfold gain
  field_simp [(qScale_pos hF).ne', (flux_pos (F := F) hx).ne']
  ring

theorem areaDensity_eq {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j z : ℝ) :
    PairArea.areaDensity F eta i j (gain F eta i z) x =
      max (curve F eta i j x - z) 0 / flux F x := by
  unfold PairArea.areaDensity
  rw [actual_curve_eq hF hx, actual_flux_eq hF hx]
  have he : gain F eta i (curve F eta i j x) - gain F eta i z =
      qScale F * (curve F eta i j x - z) := by unfold gain; ring
  rw [he]
  have hm : max (qScale F * (curve F eta i j x - z)) 0 =
      qScale F * max (curve F eta i j x - z) 0 := by
    rw [mul_max_of_nonneg _ _ (qScale_pos hF).le, mul_zero]
  rw [hm]
  field_simp [(qScale_pos hF).ne', (flux_pos (F := F) hx).ne']

theorem bandArea_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b)
    (eta i j z : ℝ) :
    PairArea.bandArea F eta i j a b (gain F eta i z) =
      ∫ x in a..b, (curve F eta i j x - z) / flux F x := by
  apply intervalIntegral.integral_congr
  intro x hx
  exact curve_ratio_eq hF ((lt_min ha hb).trans_le hx.1) eta i j z

theorem area_eq {F : ℝ} (hF : 1 < F) (eta i j z : ℝ) :
    PairArea.area F eta i j (gain F eta i z) =
      ∫ x in Ioi 0, max (curve F eta i j x - z) 0 / flux F x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact areaDensity_eq hF hx eta i j z

/-- The equality H=2*cost keeps precisely the original cost. -/
theorem area_equation_iff {F : ℝ} (hF : 1 < F) (eta i j z cost : ℝ) :
    PairArea.area F eta i j (gain F eta i z) = 2 * cost ↔
      (∫ x in Ioi 0, max (curve F eta i j x - z) 0 / flux F x) = 2 * cost := by
  rw [area_eq hF]

/-- The peak-minus-gain to local-flux quotient used in the actual smoothing
bound is invariant under this same normalization. -/
theorem deficit_div_flux_eq {F x p : ℝ} (hF : 1 < F) (hx : 0 < x) (hp : 0 < p)
    (eta i j z : ℝ) :
    (PairArea.curve F eta i j p - gain F eta i z) / GreenPoisson.flux F x =
      (curve F eta i j p - z) / flux F x := by
  rw [actual_curve_eq hF hp, actual_flux_eq hF hx]
  unfold gain
  field_simp [(qScale_pos hF).ne', (flux_pos (F := F) hx).ne']
  ring

end ItoPort.NormalizedPairArea
