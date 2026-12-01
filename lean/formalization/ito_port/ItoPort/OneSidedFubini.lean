import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product integrability from one-sided control

Pathwise integrability and an integrable signed time integral, together
with a product-integrable positive part, force full product integrability.
This recovers the negative part without assuming a global absolute bound.
-/

noncomputable section
namespace ItoPort.OneSidedFubini
open MeasureTheory

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  {ν : Measure T} {μ : Measure Ω} [SFinite ν] [SFinite μ]

/-- A real product-measurable function is product integrable when its
paths are integrable, its positive part is product integrable, and its
signed path integral is integrable. Both measures may be s-finite. -/
theorem integrable_prod_of_positive_part {f : T × Ω → ℝ}
    (hf : AEStronglyMeasurable f (ν.prod μ))
    (hpath : ∀ᵐ ω ∂μ, Integrable (fun t => f (t, ω)) ν)
    (hpositive : Integrable (fun z => max (f z) 0) (ν.prod μ))
    (hsigned : Integrable (fun ω => ∫ t, f (t, ω) ∂ν) μ) :
    Integrable f (ν.prod μ) := by
  apply (integrable_prod_iff' hf).mpr
  refine ⟨hpath, ?_⟩
  have hint : Integrable (fun ω => 2 * (∫ t, max (f (t, ω)) 0 ∂ν) -
      ∫ t, f (t, ω) ∂ν) μ :=
    (hpositive.integral_prod_right.const_mul 2).sub hsigned
  apply hint.congr
  filter_upwards [hpath, hpositive.prod_left_ae] with ω hp hpos
  have he t : ‖f (t, ω)‖ = 2 * max (f (t, ω)) 0 - f (t, ω) := by
    by_cases h : 0 ≤ f (t, ω)
    · rw [Real.norm_eq_abs, abs_of_nonneg h, max_eq_left h]
      ring
    · rw [Real.norm_eq_abs, abs_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]
      ring
  simp_rw [he]
  rw [integral_sub (hpos.const_mul 2) hp, integral_const_mul]

/-- An arbitrary integrable product-space upper bound supplies the
positive-part assumption. No absolute lower bound on the function is needed. -/
theorem integrable_prod_of_integrable_upper_bound {f g : T × Ω → ℝ}
    (hf : AEStronglyMeasurable f (ν.prod μ))
    (hpath : ∀ᵐ ω ∂μ, Integrable (fun t => f (t, ω)) ν)
    (hg : Integrable g (ν.prod μ)) (hfg : ∀ᵐ z ∂ν.prod μ, f z ≤ g z)
    (hsigned : Integrable (fun ω => ∫ t, f (t, ω) ∂ν) μ) :
    Integrable f (ν.prod μ) := by
  apply integrable_prod_of_positive_part hf hpath _ hsigned
  apply hg.norm.mono' (hf.sup aestronglyMeasurable_const)
  filter_upwards [hfg] with z hz
  change ‖max (f z) 0‖ ≤ ‖g z‖
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (f z) 0)]
  exact max_le (hz.trans (le_abs_self _)) (abs_nonneg _)

end ItoPort.OneSidedFubini
