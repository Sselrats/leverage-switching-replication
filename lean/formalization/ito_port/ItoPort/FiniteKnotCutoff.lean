import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.Lattice

/-!
# Continuous cutoffs near finitely many knots

The cutoffs equal one within radius `ρ` of each knot and vanish outside
radius `2ρ`. Their finite sum is continuous and uniformly bounded by the
number of knots. Genuine time integrability and zero singleton occupation
on the support of a density imply that the cutoff integrals tend to zero.
This permits stopped paths to remain at a knot where their variance is zero.
-/

noncomputable section

namespace ItoPort.FiniteKnotCutoff

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- A continuous plateau cutoff for one knot. -/
def single (c ρ x : ℝ) : ℝ :=
  max 0 (min 1 (2 - |x - c| / ρ))

/-- A continuous cutoff covering a finite set of knots. -/
def cutoff (S : Finset ℝ) (ρ x : ℝ) : ℝ :=
  ∑ c ∈ S, single c ρ x

theorem single_nonneg (c ρ x : ℝ) : 0 ≤ single c ρ x :=
  le_max_left _ _

theorem single_le_one (c ρ x : ℝ) : single c ρ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem continuous_single (c ρ : ℝ) : Continuous (single c ρ) := by
  unfold single
  fun_prop

theorem single_eq_one {c ρ x : ℝ} (hρ : 0 < ρ) (hx : |x - c| ≤ ρ) :
    single c ρ x = 1 := by
  have hd : |x - c| / ρ ≤ 1 := (div_le_one hρ).2 hx
  unfold single
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem single_eq_zero {c ρ x : ℝ} (hρ : 0 < ρ) (hx : 2 * ρ ≤ |x - c|) :
    single c ρ x = 0 := by
  have hd : 2 ≤ |x - c| / ρ := (le_div_iff₀ hρ).2 hx
  unfold single
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem cutoff_nonneg (S : Finset ℝ) (ρ x : ℝ) : 0 ≤ cutoff S ρ x :=
  Finset.sum_nonneg fun c _ => single_nonneg c ρ x

theorem cutoff_le_card (S : Finset ℝ) (ρ x : ℝ) : cutoff S ρ x ≤ S.card := by
  calc
    _ ≤ ∑ _c ∈ S, (1 : ℝ) := Finset.sum_le_sum fun c _ => single_le_one c ρ x
    _ = _ := by simp

theorem continuous_cutoff (S : Finset ℝ) (ρ : ℝ) : Continuous (cutoff S ρ) := by
  unfold cutoff
  exact continuous_finsetSum _ fun c _ => continuous_single c ρ

/-- At least one near knot forces the finite cutoff to dominate one. -/
theorem one_le_cutoff_of_near (S : Finset ℝ) {ρ x c : ℝ}
    (hρ : 0 < ρ) (hc : c ∈ S) (hx : |x - c| ≤ ρ) :
    1 ≤ cutoff S ρ x := by
  rw [← single_eq_one hρ hx]
  exact Finset.single_le_sum (fun d _ => single_nonneg d ρ x) hc

theorem single_tendsto_zero {c x : ℝ} (hx : x ≠ c)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => single c (ρ n) x) atTop (𝓝 0) := by
  have hd : 0 < |x - c| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
  have heq : (fun n => single c (ρ n) x) =ᶠ[atTop] 0 := by
    filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hn
    exact single_eq_zero (hρ n) (by linarith)
  exact (tendsto_congr' heq).2 tendsto_const_nhds

theorem cutoff_tendsto_zero (S : Finset ℝ) {x : ℝ} (hx : x ∉ S)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => cutoff S (ρ n) x) atTop (𝓝 0) := by
  simpa only [cutoff, Finset.sum_const_zero] using
    tendsto_finsetSum S (fun c hc => single_tendsto_zero (c := c) (x := x)
      (fun heq => hx (heq.symm ▸ hc)) hρ hlim)

section TimeIntegral

variable {Time : Type*} [MeasurableSpace Time] {τ : Measure Time}

/-- The cutoff-weighted density is genuinely integrable. -/
theorem integrable_cutoff_mul (S : Finset ℝ) (ρ : ℝ)
    {X v : Time → ℝ} (hX : AEStronglyMeasurable X τ) (hv : Integrable v τ) :
    Integrable (fun t => cutoff S ρ (X t) * v t) τ := by
  apply (hv.norm.const_mul (S.card : ℝ)).mono'
    (((continuous_cutoff S ρ).comp_aestronglyMeasurable hX).mul hv.aestronglyMeasurable)
  exact ae_of_all τ fun t => by
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (cutoff_nonneg S ρ (X t))]
    exact mul_le_mul_of_nonneg_right (cutoff_le_card S ρ (X t)) (abs_nonneg _)

/-- Actual singleton occupation zero, on the support of the density,
forces the actual cutoff-weighted time integrals to vanish. -/
theorem integral_cutoff_tendsto_zero (S : Finset ℝ)
    {X v : Time → ℝ} (hX : AEStronglyMeasurable X τ) (hv : Integrable v τ)
    (hoccupation : ∀ c ∈ S, τ {t | X t = c ∧ v t ≠ 0} = 0)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, cutoff S (ρ n) (X t) * v t ∂τ) atTop (𝓝 0) := by
  have havoid : ∀ᵐ t ∂τ, ∀ c ∈ S, ¬(X t = c ∧ v t ≠ 0) := by
    apply S.eventually_all.2
    intro c hc
    simpa only [ae_iff, not_not] using hoccupation c hc
  have hpoint : ∀ᵐ t ∂τ,
      Tendsto (fun n => cutoff S (ρ n) (X t) * v t) atTop (𝓝 0) := by
    filter_upwards [havoid] with t ht
    by_cases hv0 : v t = 0
    · simp only [hv0, mul_zero]
      exact tendsto_const_nhds
    · have hx : X t ∉ S := fun hc => ht (X t) hc ⟨rfl, hv0⟩
      simpa only [zero_mul] using (cutoff_tendsto_zero S hx hρ hlim).mul_const (v t)
  have hdom (n : ℕ) : ∀ᵐ t ∂τ,
      ‖cutoff S (ρ n) (X t) * v t‖ ≤ (S.card : ℝ) * ‖v t‖ := by
    exact ae_of_all τ fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (cutoff_nonneg S (ρ n) (X t))]
      exact mul_le_mul_of_nonneg_right (cutoff_le_card S (ρ n) (X t)) (abs_nonneg _)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun t => (S.card : ℝ) * ‖v t‖)
    (fun n => (integrable_cutoff_mul S (ρ n) hX hv).aestronglyMeasurable)
    (hv.norm.const_mul (S.card : ℝ)) hdom hpoint

end TimeIntegral

section RandomTimeIntegral

variable {Time Ω : Type*} [MeasurableSpace Time] [MeasurableSpace Ω]
    {τ : Measure Time} [SFinite τ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The cutoff integral is a measurable random variable, obtained from
the actual jointly measurable state and density. -/
theorem measurable_integral_cutoff (S : Finset ℝ) (ρ : ℝ)
    {X v : Time × Ω → ℝ} (hX : Measurable X) (hv : Measurable v) :
    Measurable (fun ω => ∫ t, cutoff S ρ (X (t, ω)) * v (t, ω) ∂τ) :=
  (((continuous_cutoff S ρ).measurable.comp hX).mul hv).stronglyMeasurable
    |>.integral_prod_left' |>.measurable

/-- The near-knot limiting integrals vanish in measure as the cutoff
radius shrinks. The result derives from singleton occupation and genuine
pathwise integrability, not an assumed near-knot quadratic-variation limit. -/
theorem integral_cutoff_tendstoInMeasure (S : Finset ℝ)
    {X v : Time × Ω → ℝ} (hX : Measurable X) (hv : Measurable v)
    (hvi : ∀ᵐ ω ∂μ, Integrable (fun t => v (t, ω)) τ)
    (hoccupation : ∀ᵐ ω ∂μ, ∀ c ∈ S, τ {t | X (t, ω) = c ∧ v (t, ω) ≠ 0} = 0)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    TendstoInMeasure μ
      (fun n ω => ∫ t, cutoff S (ρ n) (X (t, ω)) * v (t, ω) ∂τ) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_integral_cutoff S (ρ n) hX hv).aestronglyMeasurable)
  filter_upwards [hvi, hoccupation] with ω hω ho
  exact integral_cutoff_tendsto_zero S
    (hX.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hω ho hρ hlim

end RandomTimeIntegral

end ItoPort.FiniteKnotCutoff
