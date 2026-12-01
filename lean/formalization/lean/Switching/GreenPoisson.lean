import Switching.GeneratorIdentity
import Switching.GammaMeasure

/-!
# Explicit positive Green candidates and their Poisson equations

Using the manuscript's Gamma-normalized density, cumulative integral `P`,
and flux `q`, define `upward y x = integral x..y (P/q)` and
`downward a x = integral a..x ((1-P)/q)`. Both are genuine integrable,
positive functions in their corresponding positive interior intervals,
vanish at the target boundary, and satisfy the explicit differential
equation `generator u = -1` throughout the positive state space.

These are deterministic analytic Poisson candidates. No diffusion,
stopping time, or identification with an expected hitting time is asserted.
-/

noncomputable section

namespace Switching.GreenPoisson

open MeasureTheory Set Filter
open scoped Topology

def cumulative (F x : ℝ) : ℝ := CIRRatio.cumulative (CIRRatio.gammaNormalization F) F x

def flux (F x : ℝ) : ℝ := CIRRatio.flux (CIRRatio.gammaNormalization F) F x

def upwardDensity (F x : ℝ) : ℝ := cumulative F x / flux F x

def downwardDensity (F x : ℝ) : ℝ := (1 - cumulative F x) / flux F x

def upward (F y x : ℝ) : ℝ := ∫ u in x..y, upwardDensity F u

def downward (F a x : ℝ) : ℝ := ∫ u in a..x, downwardDensity F u

theorem cumulative_hasDerivAt {F : ℝ} (hF : 1 < F) (x : ℝ) :
    HasDerivAt (cumulative F) (GammaMeasure.density F x) x :=
  GeneratorIdentity.cumulative_hasDerivAt _ hF x

theorem cumulative_continuous {F : ℝ} (hF : 1 < F) : Continuous (cumulative F) :=
  continuous_iff_continuousAt.mpr fun x => (cumulative_hasDerivAt hF x).continuousAt

theorem flux_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : 0 < flux F x :=
  PairCost.flux_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
    (ThetaKernel.parameter_pos hF) hx

theorem flux_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (flux F) ((1 - x) * GammaMeasure.density F x) x :=
  GeneratorIdentity.flux_hasDerivAt _ (ThetaKernel.parameter_pos hF).ne' hx

theorem cumulative_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : 0 < cumulative F x := by
  apply intervalIntegral.integral_pos hx (GammaMeasure.density_continuous hF).continuousOn
  · intro y hy
    exact GammaMeasure.density_nonneg hF hy.1.le
  · exact ⟨x, ⟨hx.le, le_rfl⟩, GammaMeasure.density_pos hF hx⟩

theorem cumulative_le_one {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) : cumulative F x ≤ 1 := by
  change (∫ y in 0..x, GammaMeasure.density F y) ≤ 1
  rw [intervalIntegral.integral_of_le hx, ← GammaMeasure.integral_density hF]
  apply setIntegral_mono_set (GammaMeasure.integrableOn_density hF)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact GammaMeasure.density_nonneg hF hy.le
  · exact Eventually.of_forall fun y hy => hy.1

/-- Strictly positive tail mass gives `P(x)<1` at every finite positive x. -/
theorem cumulative_lt_one {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : cumulative F x < 1 := by
  have hpos : 0 < ∫ y in x..(x + 1), GammaMeasure.density F y := by
    apply intervalIntegral.integral_pos (by linarith) (GammaMeasure.density_continuous hF).continuousOn
    · intro y hy
      exact (GammaMeasure.density_pos hF (hx.trans hy.1)).le
    · exact ⟨x, ⟨le_rfl, by linarith⟩, GammaMeasure.density_pos hF hx⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((GammaMeasure.density_continuous hF).intervalIntegrable 0 x)
    ((GammaMeasure.density_continuous hF).intervalIntegrable x (x + 1))
  have hupper := cumulative_le_one hF (show 0 ≤ x + 1 by linarith)
  change cumulative F x + _ = cumulative F (x + 1) at hadd
  linarith

theorem cumulative_mem_Ioo {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    cumulative F x ∈ Ioo 0 1 := ⟨cumulative_pos hF hx, cumulative_lt_one hF hx⟩

theorem upwardDensity_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    0 < upwardDensity F x := div_pos (cumulative_pos hF hx) (flux_pos hF hx)

theorem downwardDensity_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    0 < downwardDensity F x := div_pos (sub_pos.mpr (cumulative_lt_one hF hx)) (flux_pos hF hx)

theorem upwardDensity_continuousOn {F : ℝ} (hF : 1 < F) :
    ContinuousOn (upwardDensity F) (Ioi 0) := by
  intro x hx
  exact ((cumulative_hasDerivAt hF x).continuousAt.div
    (flux_hasDerivAt hF hx).continuousAt (flux_pos hF hx).ne').continuousWithinAt

theorem downwardDensity_continuousOn {F : ℝ} (hF : 1 < F) :
    ContinuousOn (downwardDensity F) (Ioi 0) := by
  intro x hx
  exact ((continuousAt_const.sub (cumulative_hasDerivAt hF x).continuousAt).div
    (flux_hasDerivAt hF hx).continuousAt (flux_pos hF hx).ne').continuousWithinAt

theorem upwardDensity_intervalIntegrable {F x y : ℝ}
    (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (upwardDensity F) volume x y :=
  ((upwardDensity_continuousOn hF).mono
    (fun _ hu => (lt_min hx hy).trans_le hu.1)).intervalIntegrable

theorem downwardDensity_intervalIntegrable {F x y : ℝ}
    (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (downwardDensity F) volume x y :=
  ((downwardDensity_continuousOn hF).mono
    (fun _ hu => (lt_min hx hy).trans_le hu.1)).intervalIntegrable

@[simp] theorem upward_boundary (F y : ℝ) : upward F y y = 0 := by simp [upward]

@[simp] theorem downward_boundary (F a : ℝ) : downward F a a = 0 := by simp [downward]

theorem upward_pos {F x y : ℝ} (hF : 1 < F) (hx : 0 < x) (hxy : x < y) :
    0 < upward F y x := by
  apply intervalIntegral.integral_pos hxy
    ((upwardDensity_continuousOn hF).mono (fun _ hu => hx.trans_le hu.1))
  · intro u hu
    exact (upwardDensity_pos hF (hx.trans hu.1)).le
  · exact ⟨x, ⟨le_rfl, hxy.le⟩, upwardDensity_pos hF hx⟩

theorem downward_pos {F a x : ℝ} (hF : 1 < F) (ha : 0 < a) (hax : a < x) :
    0 < downward F a x := by
  apply intervalIntegral.integral_pos hax
    ((downwardDensity_continuousOn hF).mono (fun _ hu => ha.trans_le hu.1))
  · intro u hu
    exact (downwardDensity_pos hF (ha.trans hu.1)).le
  · exact ⟨a, ⟨le_rfl, hax.le⟩, downwardDensity_pos hF ha⟩

theorem upward_hasDerivAt {F x y : ℝ} (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (upward F y) (-upwardDensity F x) x := by
  have hc := upwardDensity_continuousOn hF
  exact intervalIntegral.integral_hasDerivAt_left (upwardDensity_intervalIntegrable hF hx hy)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))

theorem downward_hasDerivAt {F a x : ℝ} (hF : 1 < F) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (downward F a) (downwardDensity F x) x := by
  have hc := downwardDensity_continuousOn hF
  exact intervalIntegral.integral_hasDerivAt_right (downwardDensity_intervalIntegrable hF ha hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))

private def upwardSlope (F x : ℝ) : ℝ :=
  (GammaMeasure.density F x * flux F x - cumulative F x * ((1 - x) * GammaMeasure.density F x)) /
    (flux F x) ^ 2

private def downwardSlope (F x : ℝ) : ℝ :=
  (-GammaMeasure.density F x * flux F x -
    (1 - cumulative F x) * ((1 - x) * GammaMeasure.density F x)) / (flux F x) ^ 2

private theorem upwardDensity_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (upwardDensity F) (upwardSlope F x) x :=
  (cumulative_hasDerivAt hF x).div (flux_hasDerivAt hF hx) (flux_pos hF hx).ne'

private theorem downwardDensity_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (downwardDensity F) (downwardSlope F x) x := by
  have hnum : HasDerivAt (fun y => 1 - cumulative F y) (-GammaMeasure.density F x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (cumulative_hasDerivAt hF x) using 1
    simp
  exact hnum.fun_div (flux_hasDerivAt hF hx) (flux_pos hF hx).ne'

private theorem upward_second_hasDerivAt {F x y : ℝ}
    (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (deriv (upward F y)) (-upwardSlope F x) x := by
  apply (upwardDensity_hasDerivAt hF hx).neg.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  exact (upward_hasDerivAt hF hz hy).deriv

private theorem downward_second_hasDerivAt {F a x : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (deriv (downward F a)) (downwardSlope F x) x := by
  apply (downwardDensity_hasDerivAt hF hx).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  exact (downward_hasDerivAt hF ha hz).deriv

/-- The upward integral solves the actual Poisson equation throughout `x>0`. -/
theorem generator_upward {F x y : ℝ} (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    GeneratorIdentity.generator F (upward F y) x = -1 := by
  unfold GeneratorIdentity.generator
  rw [(upward_hasDerivAt hF hx hy).deriv, (upward_second_hasDerivAt hF hx hy).deriv]
  have hF0 := (ThetaKernel.parameter_pos hF).ne'
  have hf0 := (GammaMeasure.density_pos hF hx).ne'
  have hflux : flux F x = x * GammaMeasure.density F x / F := rfl
  unfold upwardDensity upwardSlope
  rw [hflux]
  field_simp
  ring

/-- The downward integral solves the same Poisson equation throughout `x>0`. -/
theorem generator_downward {F a x : ℝ} (hF : 1 < F) (ha : 0 < a) (hx : 0 < x) :
    GeneratorIdentity.generator F (downward F a) x = -1 := by
  unfold GeneratorIdentity.generator
  rw [(downward_hasDerivAt hF ha hx).deriv, (downward_second_hasDerivAt hF ha hx).deriv]
  have hF0 := (ThetaKernel.parameter_pos hF).ne'
  have hf0 := (GammaMeasure.density_pos hF hx).ne'
  have hflux : flux F x = x * GammaMeasure.density F x / F := rfl
  unfold downwardDensity downwardSlope
  rw [hflux]
  field_simp
  ring

end Switching.GreenPoisson
