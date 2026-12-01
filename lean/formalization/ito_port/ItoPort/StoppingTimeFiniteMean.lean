import ItoPort.StoppingApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Finite random-time means from bounded cap expectations

A measurable possibly infinite nonnegative random time has finite mean as soon
as its integer-cap expectations are uniformly bounded. The proof first bounds
the extended integral by monotone convergence, then derives almost-sure
finiteness and real integrability. No stopping-time, finiteness, or limiting
expectation assumption is required.
-/

noncomputable section
namespace ItoPort.StoppingTimeFiniteMean

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Ω → ℝ≥0∞}

/-- A total real representative; its value on infinite times is zero. The main
result proves those exceptional times null before interpreting its mean. -/
def realTime (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ := ((τ ω).untopD 0 : ℝ≥0)

omit [MeasurableSpace Ω] in
@[simp] theorem realTime_nonneg (τ : Ω → ℝ≥0∞) (ω : Ω) :
    0 ≤ realTime τ ω := NNReal.coe_nonneg _

theorem measurable_realTime (hτ : Measurable τ) : Measurable (realTime τ) :=
  (hτ.untopD 0).coe_nnreal_real

theorem measurable_cap (hτ : Measurable τ) (T : ℝ≥0) :
    Measurable (StoppingApproximation.cap T τ) :=
  (hτ.min measurable_const).untopA

theorem integrable_cap [IsFiniteMeasure μ] (hτ : Measurable τ) (T : ℝ≥0) :
    Integrable (fun ω => (StoppingApproximation.cap T τ ω : ℝ)) μ := by
  apply (integrable_const (T : ℝ)).mono'
    (measurable_cap hτ T).coe_nnreal_real.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (StoppingApproximation.cap_le T τ ω)

omit [MeasurableSpace Ω] in
theorem cap_monotone (τ : Ω → ℝ≥0∞) (ω : Ω) :
    Monotone (fun T : ℝ≥0 => StoppingApproximation.cap T τ ω) := by
  intro S T hST
  exact WithTop.coe_le_coe.mp ((StoppingApproximation.coe_cap S τ ω).trans_le
    ((min_le_min_left _ (WithTop.coe_le_coe.mpr hST)).trans_eq
      (StoppingApproximation.coe_cap T τ ω).symm))

omit [MeasurableSpace Ω] in
/-- Every finite path is eventually exactly equal to its integer caps. -/
theorem cap_eventually_eq {ω : Ω} (hfinite : τ ω ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop,
      StoppingApproximation.cap (n : ℝ≥0) τ ω = (τ ω).untopD 0 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
  obtain ⟨n, hn⟩ := exists_nat_ge s
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [StoppingApproximation.cap_of_coe _ _ hs.symm, ← hs, WithTop.untopD_coe]
  exact min_eq_left (hn.trans (Nat.cast_le.mpr hm))

omit [MeasurableSpace Ω] in
theorem cap_real_tendsto {ω : Ω} (hfinite : τ ω ≠ ⊤) :
    Tendsto (fun n : ℕ => (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ))
      atTop (𝓝 (realTime τ ω)) := by
  apply tendsto_const_nhds.congr'
  exact (cap_eventually_eq hfinite).mono fun _ hn => congrArg NNReal.toReal hn.symm

omit [MeasurableSpace Ω] in
theorem iSup_coe_cap (τ : Ω → ℝ≥0∞) (ω : Ω) :
    (⨆ n : ℕ, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ≥0∞)) = τ ω := by
  have he (n : ℕ) : (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ≥0∞) =
      τ ω ⊓ (n : ℝ≥0∞) := StoppingApproximation.coe_cap n τ ω
  simp_rw [he]
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

theorem lintegral_le_of_cap_bound [IsFiniteMeasure μ] (hτ : Measurable τ)
    {C : ℝ}
    (hbound : ∀ n : ℕ, (∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ) ≤ C) :
    (∫⁻ ω, τ ω ∂μ) ≤ ENNReal.ofReal C := by
  have he : (∫⁻ ω, τ ω ∂μ) =
      ⨆ n : ℕ, ∫⁻ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ≥0∞) ∂μ := by
    conv_lhs => arg 2; ext ω; rw [← iSup_coe_cap τ ω]
    apply lintegral_iSup (fun n => (measurable_cap hτ n).coe_nnreal_ennreal)
    intro n m hnm ω
    exact ENNReal.coe_le_coe.mpr (cap_monotone τ ω (Nat.cast_le.mpr hnm))
  rw [he]
  apply iSup_le
  intro n
  rw [lintegral_coe_eq_integral _ (integrable_cap hτ n)]
  exact ENNReal.ofReal_le_ofReal (hbound n)

/-- Finite expectation, almost-sure finiteness, and convergence of cap means
are all conclusions of the single uniform cap bound. -/
theorem finite_mean_of_cap_bound [IsFiniteMeasure μ] (hτ : Measurable τ)
    {C : ℝ}
    (hbound : ∀ n : ℕ, (∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ) ≤ C) :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧ Integrable (realTime τ) μ ∧
      (∫ ω, realTime τ ω ∂μ) ≤ C ∧
      Tendsto (fun n : ℕ => ∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ)
        atTop (𝓝 (∫ ω, realTime τ ω ∂μ)) := by
  have hbound' := lintegral_le_of_cap_bound hτ hbound
  have hfinite : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ := (hbound'.trans_lt ENNReal.ofReal_lt_top).ne
  have hAE : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := (ae_lt_top hτ hfinite).mono fun _ h => h.ne
  have hi : Integrable (realTime τ) μ :=
    integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hfinite
  have hconv : Tendsto (fun n : ℕ => ∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ)
      atTop (𝓝 (∫ ω, realTime τ ω ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone (fun n => integrable_cap hτ n) hi
    · exact ae_of_all _ fun ω n m hnm =>
        NNReal.coe_le_coe.mpr (cap_monotone τ ω (Nat.cast_le.mpr hnm))
    · exact hAE.mono fun _ h => cap_real_tendsto h
  exact ⟨hAE, hi, le_of_tendsto hconv (Eventually.of_forall hbound), hconv⟩

end ItoPort.StoppingTimeFiniteMean
