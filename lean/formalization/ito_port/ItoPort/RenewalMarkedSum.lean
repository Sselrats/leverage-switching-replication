import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Expected rewards of started independent marked cycles

The inclusion event is determined by the cycle start, before the current
mark is observed. The reward and length within a mark may be dependent.
These are expectation identities, not renewal-limit assumptions.
-/

noncomputable section
namespace ItoPort.RenewalMarkedSum
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def started (S Y : Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  if S ω ≤ T then Y ω else 0

def startWeight (S : Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  if S ω ≤ T then 1 else 0

theorem started_integrable {S Y : Ω → ℝ} (hS : Measurable S)
    (hY : Integrable Y μ) (T : ℝ) : Integrable (started S Y T) μ := by
  exact hY.indicator (hS measurableSet_Iic)

theorem startWeight_integrable [IsFiniteMeasure μ] {S : Ω → ℝ}
    (hS : Measurable S) (T : ℝ) : Integrable (startWeight S T) μ :=
  started_integrable hS (integrable_const 1) T

theorem startWeight_measurable {S : Ω → ℝ} (hS : Measurable S) (T : ℝ) :
    Measurable (startWeight S T) :=
  measurable_const.indicator (hS measurableSet_Iic)

theorem integral_startWeight {S : Ω → ℝ} (hS : Measurable S) (T : ℝ) :
    (∫ ω, startWeight S T ω ∂μ) = μ.real {ω | S ω ≤ T} := by
  exact integral_indicator_one (hS measurableSet_Iic)

/-- The basic predictable-mark factorization, with genuine integrability
of the selected reward supplied separately by `started_integrable`. -/
theorem integral_started {S Y : Ω → ℝ} (hS : Measurable S)
    (hY : Integrable Y μ) (hind : IndepFun S Y μ) (T : ℝ) :
    (∫ ω, started S Y T ω ∂μ) =
      (∫ ω, startWeight S T ω ∂μ) * ∫ ω, Y ω ∂μ := by
  have hi : IndepFun (startWeight S T) Y μ :=
    hind.comp (measurable_const.indicator measurableSet_Iic) measurable_id
  have he := hi.integral_fun_mul_eq_mul_integral
    (startWeight_measurable hS T).aestronglyMeasurable hY.aestronglyMeasurable
  convert he using 1
  congr 1
  funext ω
  simp [started, startWeight]

def prefixReward (S Y : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range m, started (S n) (Y n) T ω

def prefixCount (S : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range m, startWeight (S n) T ω

theorem prefixReward_integrable {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : ∀ n, Integrable (Y n) μ) (T : ℝ) (m : ℕ) :
    Integrable (prefixReward S Y T m) μ :=
  integrable_finsetSum _ fun n _ => started_integrable (hS n) (hY n) T

/-- Finite Wald identity: only the current mark and its start must be
independent. No stopping-time expectation identity is assumed. -/
theorem integral_prefixReward [IsFiniteMeasure μ] {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : ∀ n, Integrable (Y n) μ)
    (hind : ∀ n, IndepFun (S n) (Y n) μ) {mean : ℝ}
    (hmean : ∀ n, (∫ ω, Y n ω ∂μ) = mean) (T : ℝ) (m : ℕ) :
    (∫ ω, prefixReward S Y T m ω ∂μ) = mean * ∫ ω, prefixCount S T m ω ∂μ := by
  simp only [prefixReward, prefixCount]
  rw [integral_finsetSum _ (fun n _ => started_integrable (hS n) (hY n) T)]
  simp_rw [integral_started (hS _) (hY _) (hind _) T, hmean]
  rw [integral_finsetSum _ (fun n _ => startWeight_integrable (hS n) T),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem iid_integral_prefixReward [IsFiniteMeasure μ] {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
    (hind : ∀ n, IndepFun (S n) (Y n) μ)
    (hid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ) (T : ℝ) (m : ℕ) :
    (∫ ω, prefixReward S Y T m ω ∂μ) =
      (∫ ω, Y 0 ω ∂μ) * ∫ ω, prefixCount S T m ω ∂μ :=
  integral_prefixReward hS (fun n => (hid n).integrable_iff.mpr hY) hind
    (fun n => (hid n).integral_eq) T m

/-- Absolute summability of the expected norms gives a genuinely
integrable pointwise series, including its totalized values on null sets. -/
theorem integrable_series {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hs : Summable fun n => ∫ ω, ‖f n ω‖ ∂μ) :
    Integrable (fun ω => ∑' n, f n ω) μ := by
  refine ⟨(AEMeasurable.tsum (fun n => (hf n).aemeasurable)).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun n => (hf n).aestronglyMeasurable.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
  exact hs.tsum_ofReal_lt_top

/-- The actual count's a.e. series identity implies summability of the
start probabilities and their sum equals the expected count. -/
theorem hasSum_start_probabilities [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (T : ℝ) {N : Ω → ℝ} (hN : Integrable N μ)
    (hcount : ∀ᵐ ω ∂μ, HasSum (fun n => startWeight (S n) T ω) (N ω)) :
    HasSum (fun n => ∫ ω, startWeight (S n) T ω ∂μ) (∫ ω, N ω ∂μ) := by
  apply hasSum_integral_of_dominated_convergence (fun n => startWeight (S n) T)
    (fun n => (startWeight_measurable (hS n) T).aestronglyMeasurable)
  · intro n
    exact ae_of_all _ fun ω => by
      by_cases h : S n ω ≤ T <;> simp [startWeight, h]
  · exact hcount.mono fun _ h => h.summable
  · exact hN.congr (hcount.mono fun _ h => h.tsum_eq.symm)
  · exact hcount

theorem iid_summable_integral_norm [IsFiniteMeasure μ] {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
    (hind : ∀ n, IndepFun (S n) (Y n) μ)
    (hid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (T : ℝ) {N : Ω → ℝ} (hN : Integrable N μ)
    (hcount : ∀ᵐ ω ∂μ, HasSum (fun n => startWeight (S n) T ω) (N ω)) :
    Summable fun n => ∫ ω, ‖started (S n) (Y n) T ω‖ ∂μ := by
  have hYn n : Integrable (Y n) μ := (hid n).integrable_iff.mpr hY
  have hp := hasSum_start_probabilities hS T hN hcount
  have hnorm n : (∫ ω, ‖started (S n) (Y n) T ω‖ ∂μ) =
      (∫ ω, startWeight (S n) T ω ∂μ) * ∫ ω, ‖Y 0 ω‖ ∂μ := by
    have hi := integral_started (hS n) (hYn n).norm
      ((hind n).comp measurable_id measurable_norm) T
    have he : (∫ ω, ‖Y n ω‖ ∂μ) = ∫ ω, ‖Y 0 ω‖ ∂μ :=
      ((hid n).comp measurable_norm).integral_eq
    simpa only [started, apply_ite, norm_zero, he] using hi
  simp_rw [hnorm]
  exact hp.summable.mul_right _

theorem ae_summable_series {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hs : Summable fun n => ∫ ω, ‖f n ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, Summable (fun n => f n ω) := by
  have he : (∫⁻ ω, ∑' n, ‖f n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aestronglyMeasurable.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun n => (hf n).aestronglyMeasurable.enorm)) he] with ω hω
  exact (tsum_enorm_ne_top_iff_summable_norm.mp hω.ne).of_norm

theorem iid_summable_started_sum [IsFiniteMeasure μ] {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
    (hind : ∀ n, IndepFun (S n) (Y n) μ)
    (hid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (T : ℝ) {N : Ω → ℝ} (hN : Integrable N μ)
    (hcount : ∀ᵐ ω ∂μ, HasSum (fun n => startWeight (S n) T ω) (N ω)) :
    ∀ᵐ ω ∂μ, Summable (fun n => started (S n) (Y n) T ω) :=
  ae_summable_series (fun n => started_integrable (hS n) ((hid n).integrable_iff.mpr hY) T)
    (iid_summable_integral_norm hS hY hind hid T hN hcount)

/-- Infinite Wald identity for actual started marks. The count hypothesis
is a pointwise series identity with genuine integrability, not a limiting
expectation or a renewal-reward conclusion. -/
theorem iid_integral_started_sum [IsFiniteMeasure μ] {S Y : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
    (hind : ∀ n, IndepFun (S n) (Y n) μ)
    (hid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (T : ℝ) {N : Ω → ℝ} (hN : Integrable N μ)
    (hcount : ∀ᵐ ω ∂μ, HasSum (fun n => startWeight (S n) T ω) (N ω)) :
    Integrable (fun ω => ∑' n, started (S n) (Y n) T ω) μ ∧
      (∫ ω, ∑' n, started (S n) (Y n) T ω ∂μ) =
        (∫ ω, Y 0 ω ∂μ) * ∫ ω, N ω ∂μ := by
  have hYn n : Integrable (Y n) μ := (hid n).integrable_iff.mpr hY
  have hterm n := started_integrable (hS n) (hYn n) T
  have hp := hasSum_start_probabilities hS T hN hcount
  have hsum := iid_summable_integral_norm hS hY hind hid T hN hcount
  refine ⟨integrable_series hterm hsum, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hterm hsum]
  simp_rw [integral_started (hS _) (hYn _) (hind _) T, (hid _).integral_eq]
  rw [tsum_mul_right, hp.tsum_eq, mul_comm]

end ItoPort.RenewalMarkedSum
