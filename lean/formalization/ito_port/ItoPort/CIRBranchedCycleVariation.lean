import ItoPort.CIRBranchedCycleRewards

/-! Pathwise absolute-reward bounds for genuine branched CIR cycle marks.
These bounds are used with the separately proved Gamma-L1 occupation means;
no boundedness of an affine running reward is required. -/
noncomputable section
namespace ItoPort.CIRBranchedCycleVariation
open MeasureTheory Set
open MathFin.ItoIntegralCLM
open CIRBranchedCycleTimes CIRBranchedCycleRewards CIRIntegrableRegenerativeMarks
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

theorem increment_abs_le (hX : ∀ ω, Continuous (fun t => X t ω))
    (f : ℝ → ℝ) (hf : Continuous f) (τ σ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hle : τ ω ≤ σ ω) (hσ : σ ω ≠ ⊤) :
    |increment X f τ σ ω| ≤ increment X (fun y => |f y|) τ σ ω := by
  have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top hσ hle
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hτ
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hσ
  have hst : s ≤ t := WithTop.coe_le_coe.mp (by simpa only [← hs, ← ht] using hle)
  dsimp only [increment, mark]
  simp only [CIRCycleOccupation.atStop_eq_integral, ← hs, ← ht, WithTop.untopD_coe]
  have he : s + (t-s) = t := add_tsub_cancel_of_le hst
  have h1 := CIRCycleOccupation.primitive_add (rate_continuous hX f hf) s (t-s) ω
  have h2 := CIRCycleOccupation.primitive_add (rate_continuous hX (fun y => |f y|) hf.abs) s (t-s) ω
  rw [he] at h1 h2
  change |CIRCycleOccupation.primitive (rate X f) t ω - CIRCycleOccupation.primitive (rate X f) s ω| ≤
    CIRCycleOccupation.primitive (rate X (fun y => |f y|)) t ω -
      CIRCycleOccupation.primitive (rate X (fun y => |f y|)) s ω
  rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, rate] using
    (norm_integral_le_integral_norm (fun r => f (X (s+r) ω)) (μ := timeMeasure_T (t-s)))

theorem selected_abs_le (hX : ∀ ω, Continuous (fun t => X t ω))
    (A : Set Ω) (fL fU : ℝ → ℝ) (hfL : Continuous fL) (hfU : Continuous fU)
    (τ σ : Ω → WithTop ℝ≥0) (ω : Ω) (hle : τ ω ≤ σ ω) (hσ : σ ω ≠ ⊤) :
    |selectedIncrement X A fL fU τ σ ω| ≤
      selectedIncrement X A (fun y => |fL y|) (fun y => |fU y|) τ σ ω := by
  classical
  by_cases h : ω ∈ A
  · simp only [selectedIncrement, indicator_of_mem h,
      indicator_of_notMem (show ω ∉ Aᶜ from fun hn => hn h), add_zero]
    exact increment_abs_le hX fL hfL τ σ ω hle hσ
  · simp only [selectedIncrement, indicator_of_notMem h,
      indicator_of_mem (show ω ∈ Aᶜ from h), zero_add]
    exact increment_abs_le hX fU hfU τ σ ω hle hσ

theorem reward_abs_le (hX : ∀ ω, Continuous (fun t => X t ω))
    (gamma z beta dL dU : ℝ) (fM fL fU fLL fLU : ℝ → ℝ)
    (hfL : Continuous fL) (hfU : Continuous fU)
    (hfLL : Continuous fLL) (hfLU : Continuous fLU)
    (ω : Ω) (hR : returnTime X gamma z beta dL dU ω ≠ ⊤) :
    |reward X gamma z beta dL dU fM fL fU fLL fLU ω| ≤
      reward X gamma z beta dL dU (fun y => |fM y|) (fun y => |fL y|)
        (fun y => |fU y|) (fun y => |fLL y|) (fun y => |fLU y|) ω := by
  let τ := exitTime X gamma beta
  let σ := waypointTime X gamma beta dL dU
  let ρ := returnTime X gamma z beta dL dU
  let A := lowerEvent X gamma beta
  have hτσ : τ ω ≤ σ ω := exit_le_waypoint X gamma beta dL dU ω
  have hσρ : σ ω ≤ ρ ω := waypoint_le_return X gamma z beta dL dU ω
  have hσ : σ ω ≠ ⊤ := ne_top_of_le_ne_top hR hσρ
  have hM : |CIRCycleOccupation.atStop (rate X fM) τ ω| ≤
      CIRCycleOccupation.atStop (rate X (fun y => |fM y|)) τ ω := by
    simp only [CIRCycleOccupation.atStop_eq_integral]
    simpa only [Real.norm_eq_abs, rate] using
      (norm_integral_le_integral_norm (fun r => fM (X r ω)) (μ := timeMeasure_T ((τ ω).untopD 0)))
  have hW := selected_abs_le hX A fL fU hfL hfU τ σ ω hτσ hσ
  have hV := selected_abs_le hX A fLL fLU hfLL hfLU σ ρ ω hσρ hR
  have hMW : |CIRCycleOccupation.atStop (rate X fM) τ ω +
      selectedIncrement X A fL fU τ σ ω| ≤
      CIRCycleOccupation.atStop (rate X (fun y => |fM y|)) τ ω +
      selectedIncrement X A (fun y => |fL y|) (fun y => |fU y|) τ σ ω :=
    (abs_add_le _ _).trans (add_le_add hM hW)
  exact (abs_add_le _ _).trans (add_le_add hMW hV)

/-- The absolute-source cycle reward is nonnegative on every finite return. -/
theorem variation_nonneg (hX : ∀ ω, Continuous (fun t => X t ω))
    (gamma z beta dL dU : ℝ) (fM fL fU fLL fLU : ℝ → ℝ)
    (hfL : Continuous fL) (hfU : Continuous fU)
    (hfLL : Continuous fLL) (hfLU : Continuous fLU)
    (ω : Ω) (hR : returnTime X gamma z beta dL dU ω ≠ ⊤) :
    0 ≤ reward X gamma z beta dL dU (fun y => |fM y|) (fun y => |fL y|)
        (fun y => |fU y|) (fun y => |fLL y|) (fun y => |fLU y|) ω :=
  (abs_nonneg _).trans (reward_abs_le hX gamma z beta dL dU fM fL fU fLL fLU
    hfL hfU hfLL hfLU ω hR)

end ItoPort.CIRBranchedCycleVariation
