import ItoPort.CIRMomentBootstrap
import ItoPort.SwitchingLabel
import Switching.GeneratorIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing a finite switch-index truncation in expectation

The actual first-`m`-index count and label process are used throughout. Their
identification with a minimum-count prefix uses almost-sure ordering and local
finiteness, including simultaneous and time-zero switches. No assertion is
made about the exceptional infinite-hit-set representative.

A uniform bound on expected capped counts implies genuine count L¹
integrability; monotone convergence then gives convergence of their ordinary
expectations. Selected terminal and time-integrated functions pass to the
full label process by dominated convergence with explicit linear-growth
domination and actual state L¹ assumptions.

The final calibration adapter retains a finite-index expected Itô identity
as an explicit input. It proves the limiting identity and count integrability
from that input; it does not prove a piecewise Itô formula or close the
manuscript's stochastic-control verification argument.
-/

noncomputable section
namespace ItoPort.CalibratedSwitchingLimit

open MeasureTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Counts

variable [IsFiniteMeasure μ]

theorem integrable_capped_count {N : Ω → ℕ} (hN : Measurable N) (m : ℕ) :
    Integrable (fun ω => ((min (N ω) m : ℕ) : ℝ)) μ := by
  apply (integrable_const (m : ℝ)).mono'
    ((measurable_of_countable ((↑) : ℕ → ℝ)).comp
      (hN.min measurable_const)).aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_right (N ω) m))

omit [MeasurableSpace Ω] in
theorem capped_count_tendsto (N : Ω → ℕ) (ω : Ω) :
    Tendsto (fun m : ℕ => ((min (N ω) m : ℕ) : ℝ)) atTop (𝓝 (N ω : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (N ω)] with m hm
  rw [min_eq_left hm]

/-- Fatou supplies actual L¹ integrability before any totalized real integral
is interpreted as the expected full count. -/
theorem count_integrable_of_capped_bound {N : Ω → ℕ} (hN : Measurable N)
    {C : ℝ} (hbound : ∀ m : ℕ, (∫ ω, ((min (N ω) m : ℕ) : ℝ) ∂μ) ≤ C) :
    Integrable (fun ω => (N ω : ℝ)) μ ∧ (∫ ω, (N ω : ℝ) ∂μ) ≤ C :=
  CIRMomentBootstrap.integrable_and_mean_le_of_nonneg_limit
    (integrable_capped_count hN)
    (fun _ => ae_of_all _ (fun _ => Nat.cast_nonneg _)) hbound
    (ae_of_all _ (fun _ => Nat.cast_nonneg _))
    (ae_of_all _ (capped_count_tendsto N))

/-- Monotone convergence for the literal minimum-count truncations. -/
theorem capped_integral_tendsto {N : Ω → ℕ} (hN : Measurable N)
    (hNI : Integrable (fun ω => (N ω : ℝ)) μ) :
    Tendsto (fun m : ℕ => ∫ ω, ((min (N ω) m : ℕ) : ℝ) ∂μ)
      atTop (𝓝 (∫ ω, (N ω : ℝ) ∂μ)) := by
  apply integral_tendsto_of_tendsto_of_monotone (integrable_capped_count hN) hNI
  · exact ae_of_all _ (fun ω m n hmn => Nat.cast_le.mpr (min_le_min_left (N ω) hmn))
  · exact ae_of_all _ (capped_count_tendsto N)

end Counts

variable (τ : ℕ → Ω → WithTop ℝ≥0)
  (hpath : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω) ∧
    SwitchingCount.NoAccumulation τ ω)

include hpath in
theorem truncatedCount_ae_eq_min (m : ℕ) (T : ℝ≥0) :
    (fun ω => (SwitchingCount.truncatedCount τ m T ω : ℝ)) =ᵐ[μ]
      fun ω => ((min (SwitchingCount.count τ T ω) m : ℕ) : ℝ) := by
  filter_upwards [hpath] with ω hω
  rw [SwitchingCount.truncatedCount_eq_min hω.1 hω.2]

include hpath in
theorem truncatedCount_integrable [IsFiniteMeasure μ]
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (m : ℕ) (T : ℝ≥0) :
    Integrable (fun ω => (SwitchingCount.truncatedCount τ m T ω : ℝ)) μ :=
  (integrable_capped_count (SwitchingCount.measurable_count τ hτ T) m).congr
    (truncatedCount_ae_eq_min τ hpath m T).symm

include hpath in
/-- Uniform finite-index expected-count bounds imply full count L¹, a full
expectation bound, and convergence of the actual truncated expectations. -/
theorem count_integrable_and_truncated_integral_tendsto [IsFiniteMeasure μ]
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (T : ℝ≥0) {C : ℝ}
    (hbound : ∀ m : ℕ, (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ) ≤ C) :
    Integrable (fun ω => (SwitchingCount.count τ T ω : ℝ)) μ ∧
      (∫ ω, (SwitchingCount.count τ T ω : ℝ) ∂μ) ≤ C ∧
      Tendsto (fun m => ∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ)
        atTop (𝓝 (∫ ω, (SwitchingCount.count τ T ω : ℝ) ∂μ)) := by
  have hm := SwitchingCount.measurable_count τ hτ T
  have he (m : ℕ) := integral_congr_ae (truncatedCount_ae_eq_min τ hpath m T)
  have hb : ∀ m : ℕ, (∫ ω, ((min (SwitchingCount.count τ T ω) m : ℕ) : ℝ) ∂μ) ≤ C := by
    intro m
    rw [← he m]
    exact hbound m
  obtain ⟨hi, hb⟩ := count_integrable_of_capped_bound hm hb
  refine ⟨hi, hb, ?_⟩
  simpa only [he] using capped_integral_tendsto hm hi

section Labels

variable {Label : Type*} [MeasurableSpace Label]
  (ι : ℕ → Ω → Label)

/-- A globally measurable representative of the first-index label on the
common ordered locally finite event. -/
def prefixProcess (m : ℕ) (t : ℝ≥0) (ω : Ω) : Label :=
  ι (min (SwitchingCount.count τ t ω) m) ω

theorem measurable_prefixProcess
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n)) (m : ℕ) :
    Measurable (Function.uncurry (prefixProcess τ ι m)) := by
  have hf : Measurable (fun z : ℕ × Ω => ι z.1 z.2) :=
    measurable_from_prod_countable_right hι
  exact hf.comp (((SwitchingLabel.measurable_uncurry_count τ hτ).min measurable_const).prodMk
    measurable_snd)

omit [MeasurableSpace Label] in
include hpath in
theorem truncatedProcess_ae_eq_prefix (m : ℕ) (t : ℝ≥0) :
    SwitchingLabel.truncatedProcess τ ι m t =ᵐ[μ] prefixProcess τ ι m t := by
  filter_upwards [hpath] with ω hω
  exact SwitchingLabel.truncatedProcess_eq_min ι hω.1 hω.2 m t

omit [MeasurableSpace Label] in
include hpath in
theorem truncatedProcess_ae_eq_prefix_prod [SFinite μ] (m : ℕ) (T : ℝ≥0) :
    Function.uncurry (SwitchingLabel.truncatedProcess τ ι m) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (prefixProcess τ ι m) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpath] with z hz
  exact SwitchingLabel.truncatedProcess_eq_min ι hz.1 hz.2 m z.1

omit [MeasurableSpace Ω] [MeasurableSpace Label] in
theorem prefixProcess_eventually_eq (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ m in atTop, prefixProcess τ ι m t ω = SwitchingLabel.process τ ι t ω := by
  filter_upwards [eventually_ge_atTop (SwitchingCount.count τ t ω)] with m hm
  simp only [prefixProcess, min_eq_left hm, SwitchingLabel.process]

omit [MeasurableSpace Label] in
include hpath in
theorem truncatedProcess_eventually_eq (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      SwitchingLabel.truncatedProcess τ ι m t ω = SwitchingLabel.process τ ι t ω := by
  filter_upwards [hpath] with ω hω
  filter_upwards [prefixProcess_eventually_eq τ ι t ω] with m hm
  exact (SwitchingLabel.truncatedProcess_eq_min ι hω.1 hω.2 m t).trans hm

end Labels

section SelectedFunctions

variable {A Label : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]

theorem selected_measurable (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {α : A → Label} {X : A → ℝ} (hα : Measurable α) (hX : Measurable X) :
    Measurable (fun z => f (α z) (X z)) :=
  (measurable_from_prod_countable_right (f := fun z : Label × ℝ => f z.1 z.2) hf).comp
    (hα.prodMk hX)

theorem selected_integrable (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {α : A → Label} {X : A → ℝ} (hα : Measurable α) (hX : Measurable X)
    (hXI : Integrable X ν) {C : ℝ}
    (hgrowth : ∀ i z, |f i (X z)| ≤ C * (1 + |X z|)) :
    Integrable (fun z => f (α z) (X z)) ν := by
  apply (((integrable_const 1).add hXI.abs).const_mul C).mono'
    (selected_measurable f hf hα hX).aestronglyMeasurable
  exact ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hgrowth (α z) z)

theorem selected_integral_abs_le (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {α : A → Label} {X : A → ℝ} (hα : Measurable α) (hX : Measurable X)
    (hXI : Integrable X ν) {C : ℝ}
    (hgrowth : ∀ i z, |f i (X z)| ≤ C * (1 + |X z|)) :
    |∫ z, f (α z) (X z) ∂ν| ≤ ∫ z, C * (1 + |X z|) ∂ν := by
  apply (abs_integral_le_integral_abs (f := fun z => f (α z) (X z))).trans
  exact integral_mono (selected_integrable f hf hα hX hXI hgrowth).abs
    (((integrable_const 1).add hXI.abs).const_mul C) (fun z => hgrowth (α z) z)

/-- Actual eventual label agreement gives convergence for every measurable
finite-family function of linear growth, with no continuity in the label. -/
theorem selected_integral_tendsto (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {α : ℕ → A → Label} {β : A → Label} {X : A → ℝ}
    (hα : ∀ m, Measurable (α m)) (hX : Measurable X) (hXI : Integrable X ν)
    {C : ℝ} (hgrowth : ∀ i z, |f i (X z)| ≤ C * (1 + |X z|))
    (heq : ∀ᵐ z ∂ν, ∀ᶠ m in atTop, α m z = β z) :
    Tendsto (fun m => ∫ z, f (α m z) (X z) ∂ν)
      atTop (𝓝 (∫ z, f (β z) (X z) ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => C * (1 + |X z|))
    (fun m => (selected_measurable f hf (hα m) hX).aestronglyMeasurable)
    (((integrable_const 1).add hXI.abs).const_mul C)
  · exact fun m => ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs] using hgrowth (α m z) z)
  · filter_upwards [heq] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with m hm
    rw [hm]

end SelectedFunctions

section ActualLimits

variable [IsProbabilityMeasure μ]
  {Label : Type*} [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  (ι : ℕ → Ω → Label)
  (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n))
  (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (Function.uncurry X))
  (hXpos : ∀ t ω, 0 < X t ω) (T : ℝ≥0)

/-- The literal time integral of the function selected by the label process.
The function can in particular be the actual scalar generator of a bias. -/
def timeIntegral (f : Label → ℝ → ℝ) (α : ℝ≥0 → Ω → Label)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, f (α t ω) (X t ω) ∂timeMeasure_T T

include hpath hτ hι hX hXpos

theorem truncated_terminal_integrable
    (hXT : Integrable (X T) μ) (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {K : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ K * (1 + |y|)) (m : ℕ) :
    Integrable (fun ω => f (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω)) μ := by
  have hi := selected_integrable f hf
    ((measurable_prefixProcess τ ι hτ hι m).comp (measurable_prodMk_left (x := T)))
    (hX.comp (measurable_prodMk_left (x := T))) hXT (fun i ω => hgrowth i (X T ω) (hXpos T ω))
  apply hi.congr
  filter_upwards [truncatedProcess_ae_eq_prefix τ hpath ι m T] with ω hω
  simp only [Function.uncurry, Function.comp_apply, hω]

theorem truncated_terminal_integral_abs_le
    (hXT : Integrable (X T) μ) (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {K : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ K * (1 + |y|)) (m : ℕ) :
    |∫ ω, f (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ| ≤
      ∫ ω, K * (1 + |X T ω|) ∂μ := by
  apply abs_integral_le_integral_abs.trans
  exact integral_mono
    (truncated_terminal_integrable τ hpath ι hτ hι X hX hXpos T hXT f hf hgrowth m).abs
    (((integrable_const 1).add hXT.abs).const_mul K)
    (fun ω => hgrowth _ _ (hXpos T ω))

theorem terminal_integral_tendsto
    (hXT : Integrable (X T) μ) (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {K : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ K * (1 + |y|)) :
    Tendsto (fun m =>
      ∫ ω, f (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ)
      atTop (𝓝 (∫ ω, f (SwitchingLabel.process τ ι T ω) (X T ω) ∂μ)) := by
  have he (m : ℕ) :
      (∫ ω, f (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) =
        ∫ ω, f (prefixProcess τ ι m T ω) (X T ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [truncatedProcess_ae_eq_prefix τ hpath ι m T] with ω hω
    rw [hω]
  simpa only [he, Function.uncurry, Function.comp_apply] using selected_integral_tendsto f hf
    (fun m => (measurable_prefixProcess τ ι hτ hι m).comp (measurable_prodMk_left (x := T)))
    (hX.comp (measurable_prodMk_left (x := T))) hXT (fun i ω => hgrowth i (X T ω) (hXpos T ω))
    (ae_of_all _ (prefixProcess_eventually_eq τ ι T))

theorem truncated_rate_integrable
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) (m : ℕ) :
    Integrable (fun z : ℝ≥0 × Ω =>
      f (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2))
      ((timeMeasure_T T).prod μ) := by
  have hi := selected_integrable f hf (measurable_prefixProcess τ ι hτ hι m) hX hXP (fun i z => hgrowth i (X z.1 z.2) (hXpos z.1 z.2))
  apply hi.congr
  filter_upwards [truncatedProcess_ae_eq_prefix_prod τ hpath ι m T] with z hz
  change SwitchingLabel.truncatedProcess τ ι m z.1 z.2 = prefixProcess τ ι m z.1 z.2 at hz
  simp only [Function.uncurry, hz]

theorem truncated_timeIntegral_integrable
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) (m : ℕ) :
    Integrable (timeIntegral f (SwitchingLabel.truncatedProcess τ ι m) X T) μ :=
  (truncated_rate_integrable τ hpath ι hτ hι X hX hXpos T hXP f hf hgrowth m).integral_prod_right

theorem integral_truncated_timeIntegral
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) (m : ℕ) :
    (∫ ω, timeIntegral f (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) =
      ∫ z : ℝ≥0 × Ω, f (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2)
        ∂(timeMeasure_T T).prod μ :=
  (integral_prod_symm _
    (truncated_rate_integrable τ hpath ι hτ hι X hX hXpos T hXP f hf hgrowth m)).symm

omit hpath in
theorem full_timeIntegral_integrable
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) :
    Integrable (timeIntegral f (SwitchingLabel.process τ ι) X T) μ :=
  (selected_integrable f hf (SwitchingLabel.measurable_uncurry_process τ ι hτ hι)
    hX hXP (fun i z => hgrowth i (X z.1 z.2) (hXpos z.1 z.2))).integral_prod_right

theorem truncated_timeIntegral_abs_le
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) (m : ℕ) :
    |∫ ω, timeIntegral f (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ| ≤
      ∫ z : ℝ≥0 × Ω, C * (1 + |X z.1 z.2|) ∂(timeMeasure_T T).prod μ := by
  rw [integral_truncated_timeIntegral τ hpath ι hτ hι X hX hXpos T hXP f hf hgrowth m]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono
    (truncated_rate_integrable τ hpath ι hτ hι X hX hXpos T hXP f hf hgrowth m).abs
    (((integrable_const 1).add hXP.abs).const_mul C)
    (fun z => hgrowth _ _ (hXpos z.1 z.2))

/-- Product-measure DCT and genuine Fubini transfer the expected actual time
integral; pointwise convergence of a totalized iterated integral is not assumed. -/
theorem timeIntegral_expectation_tendsto
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    {C : ℝ} (hgrowth : ∀ i y, 0 < y → |f i y| ≤ C * (1 + |y|)) :
    Tendsto (fun m => ∫ ω, timeIntegral f (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ)
      atTop (𝓝 (∫ ω, timeIntegral f (SwitchingLabel.process τ ι) X T ω ∂μ)) := by
  have hp := selected_integral_tendsto f hf
    (measurable_prefixProcess τ ι hτ hι) hX hXP (fun i z => hgrowth i (X z.1 z.2) (hXpos z.1 z.2))
    (ae_of_all _ (fun z : ℝ≥0 × Ω => prefixProcess_eventually_eq τ ι z.1 z.2))
  have he (m : ℕ) :
      (∫ ω, timeIntegral f (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) =
        ∫ z : ℝ≥0 × Ω, f (prefixProcess τ ι m z.1 z.2) (X z.1 z.2)
          ∂(timeMeasure_T T).prod μ := by
    rw [integral_truncated_timeIntegral τ hpath ι hτ hι X hX hXpos T hXP f hf hgrowth m]
    apply integral_congr_ae
    filter_upwards [truncatedProcess_ae_eq_prefix_prod τ hpath ι m T] with z hz
    change SwitchingLabel.truncatedProcess τ ι m z.1 z.2 = prefixProcess τ ι m z.1 z.2 at hz
    rw [hz]
  have hfull :
      (∫ ω, timeIntegral f (SwitchingLabel.process τ ι) X T ω ∂μ) =
        ∫ z : ℝ≥0 × Ω, f (SwitchingLabel.process τ ι z.1 z.2) (X z.1 z.2)
          ∂(timeMeasure_T T).prod μ :=
    (integral_prod_symm _ (selected_integrable f hf
      (SwitchingLabel.measurable_uncurry_process τ ι hτ hι) hX hXP (fun i z => hgrowth i (X z.1 z.2) (hXpos z.1 z.2)))).symm
  simpa only [he, hfull, Function.uncurry] using hp

/-- A finite-index expected calibration identity supplies its own uniform
count bound. No integrability of the full count is an input. The generator
function is supplied explicitly; identification with a bias generator and
the finite-index Itô identity remain for the subsequent verification layer. -/
theorem count_integrable_and_identity_of_calibration
    (hXT : Integrable (X T) μ)
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i)) (hL : ∀ i, Measurable (L i))
    {K C cost : ℝ} (hcost : 0 < cost)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (initial defect : ℝ)
    (hid : ∀ m : ℕ,
      cost * (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ) =
        (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
          initial -
          (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) -
          defect) :
    Integrable (fun ω => (SwitchingCount.count τ T ω : ℝ)) μ ∧
      cost * (∫ ω, (SwitchingCount.count τ T ω : ℝ) ∂μ) =
        (∫ ω, u (SwitchingLabel.process τ ι T ω) (X T ω) ∂μ) -
          initial - (∫ ω, timeIntegral L (SwitchingLabel.process τ ι) X T ω ∂μ) -
          defect := by
  let D : ℝ :=
    ((∫ ω, K * (1 + |X T ω|) ∂μ) + |initial| +
      (∫ z : ℝ≥0 × Ω, C * (1 + |X z.1 z.2|) ∂(timeMeasure_T T).prod μ) +
      |defect|) / cost
  have hb (m : ℕ) : (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ) ≤ D := by
    have ht := truncated_terminal_integral_abs_le τ hpath ι hτ hι X hX hXpos T hXT u hu huBound m
    have hg := truncated_timeIntegral_abs_le τ hpath ι hτ hι X hX hXpos T hXP L hL hLBound m
    apply (le_div_iff₀ hcost).mpr
    have hu_le := (le_abs_self
      (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ)).trans ht
    have hg_le := (neg_le_abs
      (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ)).trans hg
    nlinarith [hid m, neg_le_abs initial, neg_le_abs defect]
  obtain ⟨hNI, _, hcount⟩ :=
    count_integrable_and_truncated_integral_tendsto τ hpath hτ T hb
  refine ⟨hNI, ?_⟩
  have hleft := hcount.const_mul cost
  have hright :=
    (((terminal_integral_tendsto τ hpath ι hτ hι X hX hXpos T hXT u hu huBound).sub
      (tendsto_const_nhds (x := initial))).sub
      (timeIntegral_expectation_tendsto τ hpath ι hτ hι X hX hXpos T hXP L hL hLBound)).sub
      (tendsto_const_nhds (x := defect))
  have he :
      (fun m => cost * (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ)) =
        (fun m => (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
          initial -
          (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) -
          defect) := funext hid
  rw [he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- The calibration limit with the literal normalized CIR differential
operator applied to each supplied bias. The finite-index expected Itô
identity is still explicit; no generator identification is hidden in `L`. -/
theorem count_integrable_and_generator_identity
    (hXT : Integrable (X T) μ)
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (F : ℝ) (u : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hgen : ∀ i, Measurable (Switching.GeneratorIdentity.generator F (u i)))
    {K C cost : ℝ} (hcost : 0 < cost)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hgenBound : ∀ i y, 0 < y →
      |Switching.GeneratorIdentity.generator F (u i) y| ≤ C * (1 + |y|))
    (initial defect : ℝ)
    (hid : ∀ m : ℕ,
      cost * (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ) =
        (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
          initial -
          (∫ ω, timeIntegral (fun i => Switching.GeneratorIdentity.generator F (u i))
            (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) - defect) :
    Integrable (fun ω => (SwitchingCount.count τ T ω : ℝ)) μ ∧
      cost * (∫ ω, (SwitchingCount.count τ T ω : ℝ) ∂μ) =
        (∫ ω, u (SwitchingLabel.process τ ι T ω) (X T ω) ∂μ) -
          initial -
          (∫ ω, timeIntegral (fun i => Switching.GeneratorIdentity.generator F (u i))
            (SwitchingLabel.process τ ι) X T ω ∂μ) - defect :=
  count_integrable_and_identity_of_calibration τ hpath ι hτ hι X hX hXpos T hXT hXP
    u (fun i => Switching.GeneratorIdentity.generator F (u i)) hu hgen hcost
    huBound hgenBound initial defect hid

end ActualLimits

end ItoPort.CalibratedSwitchingLimit
