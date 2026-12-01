import ItoPort.CIRStoppedCoefficients

/-!
# Comparing different CIR clippings on a common localization interval

Two clipping intervals containing `[a,b]` have the same original CIR coefficients
at states in `[a,b]`. Their coefficient differences obey the Lipschitz constants
of this inner interval, even when the two states and the two clippings differ.

The minimum of the two actual exit times keeps both continuous paths inside the
closed interval, including at the exit time. The resulting masked estimates are
pointwise deterministic statements. No stochastic equation or equality of the
two paths is assumed or proved here.
-/

noncomputable section

namespace ItoPort.ClippedCoefficientComparison

open MeasureTheory Set
open CIRLocalCoefficients CIRExitTimes
open scoped NNReal

theorem mem_outer_Icc {a b l u x : ℝ} (hla : l ≤ a) (hbu : b ≤ u)
    (hx : x ∈ Icc a b) : x ∈ Icc l u :=
  ⟨hla.trans hx.1, hx.2.trans hbu⟩

theorem clippedDrift_eq_on_inner {a b l u x : ℝ} (hla : l ≤ a) (hbu : b ≤ u)
    (hx : x ∈ Icc a b) : clippedDrift l u x = drift x :=
  clippedDrift_eq (mem_outer_Icc hla hbu hx)

theorem clippedDiffusion_eq_on_inner {F a b l u x : ℝ}
    (hla : l ≤ a) (hbu : b ≤ u) (hx : x ∈ Icc a b) :
    clippedDiffusion F l u x = diffusion F x :=
  clippedDiffusion_eq (mem_outer_Icc hla hbu hx)

/-- Different clippings agree at every state in the common inner interval. -/
theorem clippedDrift_eq_clippedDrift {a b l₁ u₁ l₂ u₂ x : ℝ}
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hx : x ∈ Icc a b) : clippedDrift l₁ u₁ x = clippedDrift l₂ u₂ x := by
  rw [clippedDrift_eq_on_inner hl₁a hbu₁ hx,
    clippedDrift_eq_on_inner hl₂a hbu₂ hx]

theorem clippedDiffusion_eq_clippedDiffusion {F a b l₁ u₁ l₂ u₂ x : ℝ}
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hx : x ∈ Icc a b) :
    clippedDiffusion F l₁ u₁ x = clippedDiffusion F l₂ u₂ x := by
  rw [clippedDiffusion_eq_on_inner hl₁a hbu₁ hx,
    clippedDiffusion_eq_on_inner hl₂a hbu₂ hx]

/-- The drift comparison has constant one, independently of either outer clipping. -/
theorem cross_clippedDrift_sub_le {a b l₁ u₁ l₂ u₂ x y : ℝ}
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |clippedDrift l₁ u₁ x - clippedDrift l₂ u₂ y| ≤ |x - y| := by
  rw [clippedDrift_eq_on_inner hl₁a hbu₁ hx,
    clippedDrift_eq_on_inner hl₂a hbu₂ hy]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    drift_lipschitz.dist_le_mul x y

/-- The diffusion comparison uses the positive lower endpoint of the inner interval. -/
theorem cross_clippedDiffusion_sub_le {F a b l₁ u₁ l₂ u₂ x y : ℝ}
    (hF : 0 < F) (ha : 0 < a)
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |clippedDiffusion F l₁ u₁ x - clippedDiffusion F l₂ u₂ y| ≤
      (diffusionConstant F a : ℝ) * |x - y| := by
  rw [clippedDiffusion_eq_on_inner hl₁a hbu₁ hx,
    clippedDiffusion_eq_on_inner hl₂a hbu₂ hy]
  simpa only [Real.dist_eq] using (diffusion_lipschitzOn hF ha).dist_le_mul x hx y hy

variable {Ω : Type*} {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ}

/-- The first of the two actual exits from the same open interval. -/
def commonExit (a b : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (exitTime a b X ω) (exitTime a b Y ω)

theorem commonExit_le_left (a b : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    commonExit a b X Y ω ≤ exitTime a b X ω := min_le_left _ _

theorem commonExit_le_right (a b : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    commonExit a b X Y ω ≤ exitTime a b Y ω := min_le_right _ _

theorem commonExit_isStoppingTime {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (a b : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hY : StronglyAdapted 𝓕 Y)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω)) :
    IsStoppingTime 𝓕 (commonExit a b X Y) :=
  (exitTime_isStoppingTime a b hX hXcont).min
    (exitTime_isStoppingTime a b hY hYcont)

/-- Both states remain in the closed localization interval, including at the common exit. -/
theorem state_mem_Icc_until_commonExit
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {t : ℝ≥0} {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (ht : (t : WithTop ℝ≥0) ≤ commonExit a b X Y ω) :
    X t ω ∈ Icc a b ∧ Y t ω ∈ Icc a b :=
  ⟨state_mem_Icc_until_exit hXcont hXinit (ht.trans (commonExit_le_left a b X Y ω)),
    state_mem_Icc_until_exit hYcont hYinit (ht.trans (commonExit_le_right a b X Y ω))⟩

theorem stoppedProcess_eq_before {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess X τ t ω = X t ω := by
  simp only [stoppedProcess, min_eq_left ht, WithTop.untopA, WithTop.untopD_coe]

/-- A stopping time bounded by the actual exit inherits the endpoint-inclusive range bound.
The pointwise statement does not need a stopping-time measurability assumption. -/
theorem stoppedProcess_mem_Icc_of_le_exit {τ : Ω → WithTop ℝ≥0}
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hτ : τ ω ≤ exitTime a b X ω)
    (t : ℝ≥0) : stoppedProcess X τ t ω ∈ Icc a b := by
  have heq : stoppedProcess X τ t ω = X (StoppingApproximation.cap t τ ω) ω := by
    simp only [stoppedProcess, StoppingApproximation.cap, min_comm]
  rw [heq]
  apply state_mem_Icc_until_exit hXcont hXinit
  rw [StoppingApproximation.coe_cap]
  exact (min_le_left _ _).trans hτ

theorem stopped_commonExit_mem_Icc
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (t : ℝ≥0) :
    stoppedProcess X (commonExit a b X Y) t ω ∈ Icc a b ∧
      stoppedProcess Y (commonExit a b X Y) t ω ∈ Icc a b :=
  ⟨stoppedProcess_mem_Icc_of_le_exit hXcont hXinit (commonExit_le_left a b X Y ω) t,
    stoppedProcess_mem_Icc_of_le_exit hYcont hYinit (commonExit_le_right a b X Y ω) t⟩

/-- A generic common stopping time permits replacing clipped coefficients by the original
coefficients at the actual stopped state, including the boundary time. -/
theorem masked_clippedDrift_eq_stopped {l u : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hla : l ≤ a) (hbu : b ≤ u)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hτ : τ ω ≤ exitTime a b X ω)
    (t : ℝ≥0) :
    CIRPredictable.stoppingMask τ t ω * clippedDrift l u (X t ω) =
      CIRPredictable.stoppingMask τ t ω * drift (stoppedProcess X τ t ω) := by
  unfold CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, one_mul, stoppedProcess_eq_before ht,
      clippedDrift_eq_on_inner hla hbu
        (state_mem_Icc_until_exit hXcont hXinit (ht.trans hτ))]
  · simp

theorem masked_clippedDiffusion_eq_stopped {F l u : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hla : l ≤ a) (hbu : b ≤ u)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hτ : τ ω ≤ exitTime a b X ω)
    (t : ℝ≥0) :
    CIRPredictable.stoppingMask τ t ω * clippedDiffusion F l u (X t ω) =
      CIRPredictable.stoppingMask τ t ω * diffusion F (stoppedProcess X τ t ω) := by
  unfold CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, one_mul, stoppedProcess_eq_before ht,
      clippedDiffusion_eq_on_inner hla hbu
        (state_mem_Icc_until_exit hXcont hXinit (ht.trans hτ))]
  · simp

/-- Difference estimate for two different clippings, stopped at any common pre-exit time. -/
theorem masked_cross_drift_sub_le {l₁ u₁ l₂ u₂ : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (hτX : τ ω ≤ exitTime a b X ω) (hτY : τ ω ≤ exitTime a b Y ω)
    (t : ℝ≥0) :
    |CIRPredictable.stoppingMask τ t ω *
      (clippedDrift l₁ u₁ (X t ω) - clippedDrift l₂ u₂ (Y t ω))| ≤
      |stoppedProcess X τ t ω - stoppedProcess Y τ t ω| := by
  unfold CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, stoppedProcess_eq_before ht, stoppedProcess_eq_before ht]
    exact cross_clippedDrift_sub_le hl₁a hbu₁ hl₂a hbu₂
      (state_mem_Icc_until_exit hXcont hXinit (ht.trans hτX))
      (state_mem_Icc_until_exit hYcont hYinit (ht.trans hτY))
  · simpa only [zero_mul, abs_zero] using abs_nonneg
      (stoppedProcess X τ t ω - stoppedProcess Y τ t ω)

theorem masked_cross_diffusion_sub_le {F l₁ u₁ l₂ u₂ : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hF : 0 < F) (ha : 0 < a)
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (hτX : τ ω ≤ exitTime a b X ω) (hτY : τ ω ≤ exitTime a b Y ω)
    (t : ℝ≥0) :
    |CIRPredictable.stoppingMask τ t ω *
      (clippedDiffusion F l₁ u₁ (X t ω) - clippedDiffusion F l₂ u₂ (Y t ω))| ≤
      (diffusionConstant F a : ℝ) * |stoppedProcess X τ t ω - stoppedProcess Y τ t ω| := by
  unfold CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, stoppedProcess_eq_before ht, stoppedProcess_eq_before ht]
    exact cross_clippedDiffusion_sub_le hF ha hl₁a hbu₁ hl₂a hbu₂
      (state_mem_Icc_until_exit hXcont hXinit (ht.trans hτX))
      (state_mem_Icc_until_exit hYcont hYinit (ht.trans hτY))
  · simpa only [zero_mul, abs_zero] using
      mul_nonneg (NNReal.coe_nonneg (diffusionConstant F a))
        (abs_nonneg (stoppedProcess X τ t ω - stoppedProcess Y τ t ω))

/-- Squared form for the drift-energy estimate in stopped uniqueness arguments. -/
theorem masked_cross_drift_sub_sq_le {l₁ u₁ l₂ u₂ : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (hτX : τ ω ≤ exitTime a b X ω) (hτY : τ ω ≤ exitTime a b Y ω)
    (t : ℝ≥0) :
    (CIRPredictable.stoppingMask τ t ω *
      (clippedDrift l₁ u₁ (X t ω) - clippedDrift l₂ u₂ (Y t ω))) ^ 2 ≤
      (stoppedProcess X τ t ω - stoppedProcess Y τ t ω) ^ 2 := by
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
      (masked_cross_drift_sub_le hl₁a hbu₁ hl₂a hbu₂ hXcont hYcont
        hXinit hYinit hτX hτY t)

/-- Squared form for the actual Itô-isometry estimate in stopped uniqueness arguments. -/
theorem masked_cross_diffusion_sub_sq_le {F l₁ u₁ l₂ u₂ : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hF : 0 < F) (ha : 0 < a)
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    {ω : Ω} (hXinit : X 0 ω ∈ Icc a b) (hYinit : Y 0 ω ∈ Icc a b)
    (hτX : τ ω ≤ exitTime a b X ω) (hτY : τ ω ≤ exitTime a b Y ω)
    (t : ℝ≥0) :
    (CIRPredictable.stoppingMask τ t ω *
      (clippedDiffusion F l₁ u₁ (X t ω) - clippedDiffusion F l₂ u₂ (Y t ω))) ^ 2 ≤
      (diffusionConstant F a : ℝ) ^ 2 *
        (stoppedProcess X τ t ω - stoppedProcess Y τ t ω) ^ 2 := by
  simpa only [sq_abs, mul_pow] using
    (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg (diffusionConstant F a)) (abs_nonneg _))).mpr
      (masked_cross_diffusion_sub_le hF ha hl₁a hbu₁ hl₂a hbu₂ hXcont hYcont
        hXinit hYinit hτX hτY t)

end ItoPort.ClippedCoefficientComparison
