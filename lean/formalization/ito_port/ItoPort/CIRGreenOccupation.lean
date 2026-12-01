import ItoPort.StoppedOccupationMeasure
import ItoPort.ActualCIRHittingMean
import ItoPort.CIRStoppedDynkin
import Switching.GreenOccupationIdentities
import Switching.GammaMarginalUniqueness

/-!
# The actual CIR first-hit occupation measure is the Green measure

Compact-test stopped Dynkin identities identify the occupation measure, by
adding the complementary explicit Green measure and using uniqueness of the
positive-state stationary Gamma law. Consequently the signed Green formula
holds for every Gamma-integrable reward. No strong Markov or renewal premise
is used, and no independence of successive excursions is asserted.
-/

noncomputable section
namespace ItoPort.CIRGreenOccupation
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

/-- Finite-mass version of the existing probability uniqueness theorem. -/
theorem finite_stationary_eq {F : ℝ} (hF : 1 < F) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hpos : ∀ᵐ y ∂ν, 0 < y)
    (hstat : ∀ φ : CompactBalance.TestFunction,
      ∫ y, GeneratorIdentity.generator F φ y ∂ν = 0) :
    ν = ν univ • GammaMeasure.law F := by
  by_cases hzero : ν = 0
  · simp [hzero]
  let : NeZero ν := ⟨hzero⟩
  have he := GammaMarginalUniqueness.probability_eq_law hF
    ((ν univ)⁻¹ • ν) (Measure.ae_smul_measure hpos _) (fun φ => by
      rw [integral_smul_measure, hstat φ, smul_zero])
  have hh := congrArg (fun ρ : Measure ℝ => ν univ • ρ) he
  simpa only [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne (ν univ))
    (measure_ne_top ν univ), one_smul] using hh

/-- An explicit intermediate measure-identification principle; the actual
first-hit construction below supplies both mass and endpoint balance. -/
theorem eq_upward_of_balance {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ y ∂ν, 0 < y)
    (hmass : ν univ = (GreenOccupationKernel.upwardMeasure F a b) univ)
    (hbalance : ∀ φ : CompactBalance.TestFunction,
      ∫ y, GeneratorIdentity.generator F φ y ∂ν = φ b - φ a) :
    ν = GreenOccupationKernel.upwardMeasure F a b := by
  let D := GreenOccupationKernel.downwardMeasure F a b
  let U := GreenOccupationKernel.upwardMeasure F a b
  let := GreenOccupationKernel.downwardMeasure_finite hF ha hab
  let := GreenOccupationKernel.upwardMeasure_finite hF ha hab
  let := GammaMeasure.law_isProbabilityMeasure hF
  have htotal := finite_stationary_eq hF (ν + D)
    (ae_add_measure_iff.mpr ⟨hpos, GreenOccupationKernel.downwardMeasure_positive F a b⟩)
    (fun φ => by
      rw [integral_add_measure (φ.generator_integrable F ν) (φ.generator_integrable F D),
        hbalance φ, GreenOccupationIdentities.integral_generator_downward hF ha hab φ]
      ring)
  have hm : (ν + D) univ = ENNReal.ofReal (CycleNumerator.duration F a b) := by
    rw [Measure.add_apply, hmass, ← Measure.add_apply,
      GreenOccupationKernel.upward_add_downward hF ha hab]
    simp
  rw [hm, ← GreenOccupationKernel.upward_add_downward hF ha hab] at htotal
  exact (Measure.add_left_inj D ν U).mp htotal

theorem eq_downward_of_balance {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ y ∂ν, 0 < y)
    (hmass : ν univ = (GreenOccupationKernel.downwardMeasure F a b) univ)
    (hbalance : ∀ φ : CompactBalance.TestFunction,
      ∫ y, GeneratorIdentity.generator F φ y ∂ν = φ a - φ b) :
    ν = GreenOccupationKernel.downwardMeasure F a b := by
  let D := GreenOccupationKernel.downwardMeasure F a b
  let U := GreenOccupationKernel.upwardMeasure F a b
  let := GreenOccupationKernel.downwardMeasure_finite hF ha hab
  let := GreenOccupationKernel.upwardMeasure_finite hF ha hab
  let := GammaMeasure.law_isProbabilityMeasure hF
  have htotal := finite_stationary_eq hF (U + ν)
    (ae_add_measure_iff.mpr ⟨GreenOccupationKernel.upwardMeasure_positive F a b, hpos⟩)
    (fun φ => by
      rw [integral_add_measure (φ.generator_integrable F U) (φ.generator_integrable F ν),
        hbalance φ, GreenOccupationIdentities.integral_generator_upward hF ha hab φ]
      ring)
  have hm : (U + ν) univ = ENNReal.ofReal (CycleNumerator.duration F a b) := by
    rw [Measure.add_apply, hmass, ← Measure.add_apply,
      GreenOccupationKernel.upward_add_downward hF ha hab]
    simp
  rw [hm, ← GreenOccupationKernel.upward_add_downward hF ha hab] at htotal
  exact (Measure.add_right_inj U ν D).mp htotal

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hB hcont hnull F x hF hx
local notation "τ" => ActualCIRHittingMean.firstHit hB hcont hnull F x hF hx

/-- Expected occupation before the actual singleton first hit, with the
exceptional infinite-time paths removed by `untopD 0` (an a.e. null change). -/
def occupation (b : ℝ) : Measure ℝ :=
  StoppedOccupationMeasure.measure (S).process (fun ω => (τ b ω).untopD 0) μ

/-- The literal random-horizon signed reward on the same actual CIR path. -/
def rewardIntegral (b : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ t, f ((S).process t ω) ∂timeMeasure_T ((τ b ω).untopD 0)

theorem hit_measurable (b : ℝ) : Measurable (τ b) :=
  (ActualCIRHittingMean.firstHit_isStoppingTime hB hcont hnull F x hF hx b).measurable.mono
    (ActualCIRHittingMean.firstHit_isStoppingTime hB hcont hnull F x hF hx b).measurableSpace_le
    le_rfl

theorem occupation_mass (b : ℝ) (hb : 0 < b) :
    occupation hB hcont hnull F x hF hx b univ =
      ENNReal.ofReal (ActualCIRHittingMean.greenMean F x b) := by
  rw [occupation, StoppedOccupationMeasure.mass ((S).measurable.comp measurable_swap)
    ((hit_measurable hB hcont hnull F x hF hx b).untopD 0)]
  rw [← ActualCIRHittingMean.firstHit_lintegral_eq hB hcont hnull F x hF hx b hb]
  apply lintegral_congr_ae
  filter_upwards [(ActualCIRHittingMean.firstHit_finite_mean hB hcont hnull F x hF hx b hb).1]
    with ω hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
  rw [← ht, WithTop.untopD_coe]
  rfl

theorem occupation_finite (b : ℝ) (hb : 0 < b) :
    IsFiniteMeasure (occupation hB hcont hnull F x hF hx b) :=
  ⟨by rw [occupation_mass hB hcont hnull F x hF hx b hb]; exact ENNReal.ofReal_lt_top⟩

theorem occupation_positive (b : ℝ) :
    ∀ᵐ y ∂occupation hB hcont hnull F x hF hx b, 0 < y :=
  StoppedOccupationMeasure.positive ((S).measurable.comp measurable_swap) (S).positive

theorem terminal_eq (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, (S).process ((τ b ω).untopD 0) ω = b := by
  filter_upwards [(ActualCIRHittingMean.firstHit_finite_mean hB hcont hnull F x hF hx b hb).1]
    with ω hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
  rw [← ht, WithTop.untopD_coe]
  exact ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton (S).continuous ht.symm

theorem hit_natural_stopping (b : ℝ) :
    IsStoppingTime (augFiltration (μ := μ) (ActualCIRControl.driver_measurable hB)) (τ b) := by
  have h := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {b}) isClosed_singleton
    (S).adapted (S).continuous (isStoppingTime_const
      (augFiltration (μ := μ) (ActualCIRControl.driver_measurable hB)) (0 : ℝ≥0))
  convert h using 1
  funext ω
  symm
  change ThresholdHittingPolicy.hitAfterStopping (S).process {b}
    (fun _ : Ω => (0 : WithTop ℝ≥0)) ω = hittingAfter (S).process {b} 0 ω
  apply ThresholdHittingPolicy.hitAfterStopping_of_coe {b}
  rfl

/-- Actual compact-test endpoint balance, from stopped Ito and the actual
finite hitting-time theorem, before any Green occupation identity is used. -/
theorem generator_balance (b : ℝ) (hb : 0 < b) (φ : CompactBalance.TestFunction) :
    (∫ y, GeneratorIdentity.generator F φ y
      ∂occupation hB hcont hnull F x hF hx b) = φ b - φ x := by
  let := occupation_finite hB hcont hnull F x hF hx b hb
  have hc : ContDiff ℝ 1 (deriv φ) := φ.smooth.deriv'
  obtain ⟨C, hC⟩ := φ.compact.deriv.exists_bound_of_continuous hc.continuous
  have hbound : ∀ y, 0 < y → |deriv φ y| ≤ max 0 C :=
    fun y _ => (hC y).trans (le_max_right _ _)
  have hm : (∫⁻ ω, τ b ω ∂μ) ≠ ⊤ := by
    rw [ActualCIRHittingMean.firstHit_lintegral_eq hB hcont hnull F x hF hx b hb]
    exact ENNReal.ofReal_ne_top
  have he := CIRStoppedDynkin.expected_identity
    (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    hnull F x hF hx (φ.smooth.of_le (by norm_num)).contDiffOn
    (hc.contDiffOn.locallyLipschitzOn (convex_Ioi 0))
    (le_max_left 0 C) hbound (τ b) (hit_natural_stopping hB hcont hnull F x hF hx b) hm
  have ht : (∫ ω, φ ((S).process ((τ b ω).untopD 0) ω) ∂μ) = φ b := by
    have hae : (fun ω => φ ((S).process ((τ b ω).untopD 0) ω)) =ᵐ[μ]
        fun _ => φ b := by
      filter_upwards [terminal_eq hB hcont hnull F x hF hx b hb] with ω hω
      rw [hω]
    rw [integral_congr_ae hae]
    simp
  have hfub := StoppedOccupationMeasure.integral_eq ((S).measurable.comp measurable_swap)
    ((hit_measurable hB hcont hnull F x hF hx b).untopD 0)
    (φ.generator_integrable F (occupation hB hcont hnull F x hF hx b))
  rw [occupation, hfub.2.2]
  have he' := he.2.2
  change (∫ ω, φ ((S).process ((τ b ω).untopD 0) ω) ∂μ) = φ x + _ at he'
  rw [ht] at he'
  exact (eq_sub_iff_add_eq').mpr he'.symm

/-- Upward Green occupation for the actual constructed diffusion, including
the zero-duration case when the initial state is already the target. -/
theorem occupation_eq_upward (b : ℝ) (hxb : x ≤ b) :
    occupation hB hcont hnull F x hF hx b =
      GreenOccupationKernel.upwardMeasure F x b := by
  have hb := hx.trans_le hxb
  let := occupation_finite hB hcont hnull F x hF hx b hb
  let := GreenOccupationKernel.upwardMeasure_finite hF hx hxb
  apply eq_upward_of_balance hF hx hxb _
    (occupation_positive hB hcont hnull F x hF hx b)
  · rw [occupation_mass hB hcont hnull F x hF hx b hb,
      ← ofReal_measureReal (μ := GreenOccupationKernel.upwardMeasure F x b),
      GreenOccupationIdentities.upward_mass hF hx hxb,
      ActualCIRHittingMean.greenMean, ite_eq_left hxb]
  · exact generator_balance hB hcont hnull F x hF hx b hb

/-- Downward Green occupation, with no restriction on the integrable reward
to bounded, smooth, or compactly supported functions. -/
theorem occupation_eq_downward (b : ℝ) (hb : 0 < b) (hbx : b ≤ x) :
    occupation hB hcont hnull F x hF hx b =
      GreenOccupationKernel.downwardMeasure F b x := by
  let := occupation_finite hB hcont hnull F x hF hx b hb
  let := GreenOccupationKernel.downwardMeasure_finite hF hb hbx
  apply eq_downward_of_balance hF hb hbx _
    (occupation_positive hB hcont hnull F x hF hx b)
  · rw [occupation_mass hB hcont hnull F x hF hx b hb,
      ← ofReal_measureReal (μ := GreenOccupationKernel.downwardMeasure F b x),
      GreenOccupationIdentities.downward_mass hF hb hbx]
    by_cases he : x ≤ b
    · have hxb : x = b := le_antisymm he hbx
      subst b
      simp [ActualCIRHittingMean.greenMean, GreenPoisson.upward, GreenPoisson.downward]
    · rw [ActualCIRHittingMean.greenMean, ite_eq_right he]
  · exact generator_balance hB hcont hnull F x hF hx b hb

/-- Deterministic first-hit expectation for every signed Gamma-integrable
reward, together with genuine sample-path and probability integrability. -/
theorem expected_reward_upward (b : ℝ) (hxb : x ≤ b)
    {f : ℝ → ℝ} (hf : Integrable f (GammaMeasure.law F)) :
    (∀ᵐ ω ∂μ, Integrable (fun t => f ((S).process t ω))
      (timeMeasure_T ((τ b ω).untopD 0))) ∧
    Integrable (rewardIntegral hB hcont hnull F x hF hx b f) μ ∧
    (∫ ω, rewardIntegral hB hcont hnull F x hF hx b f ω ∂μ) =
      ∫ t in x..b, (∫ y in Iic t, f y ∂GammaMeasure.law F) / GreenPoisson.flux F t := by
  have hi := GreenOccupationKernel.integrable_upward hF hx hxb hf
  rw [← occupation_eq_upward hB hcont hnull F x hF hx b hxb] at hi
  have hh := StoppedOccupationMeasure.integral_eq ((S).measurable.comp measurable_swap)
    ((hit_measurable hB hcont hnull F x hF hx b).untopD 0) hi
  refine ⟨hh.1, hh.2.1, ?_⟩
  change (∫ ω, ∫ t, f ((S).process t ω) ∂timeMeasure_T ((τ b ω).untopD 0) ∂μ) = _
  rw [← hh.2.2]
  change (∫ y, f y ∂occupation hB hcont hnull F x hF hx b) = _
  rw [occupation_eq_upward hB hcont hnull F x hF hx b hxb]
  exact GreenOccupationKernel.integral_upward hF hx hxb hf

theorem expected_reward_downward (b : ℝ) (hb : 0 < b) (hbx : b ≤ x)
    {f : ℝ → ℝ} (hf : Integrable f (GammaMeasure.law F)) :
    (∀ᵐ ω ∂μ, Integrable (fun t => f ((S).process t ω))
      (timeMeasure_T ((τ b ω).untopD 0))) ∧
    Integrable (rewardIntegral hB hcont hnull F x hF hx b f) μ ∧
    (∫ ω, rewardIntegral hB hcont hnull F x hF hx b f ω ∂μ) =
      ∫ t in b..x, (∫ y in Ioi t, f y ∂GammaMeasure.law F) / GreenPoisson.flux F t := by
  have hi := GreenOccupationKernel.integrable_downward hF hb hbx hf
  rw [← occupation_eq_downward hB hcont hnull F x hF hx b hb hbx] at hi
  have hh := StoppedOccupationMeasure.integral_eq ((S).measurable.comp measurable_swap)
    ((hit_measurable hB hcont hnull F x hF hx b).untopD 0) hi
  refine ⟨hh.1, hh.2.1, ?_⟩
  change (∫ ω, ∫ t, f ((S).process t ω) ∂timeMeasure_T ((τ b ω).untopD 0) ∂μ) = _
  rw [← hh.2.2]
  change (∫ y, f y ∂occupation hB hcont hnull F x hF hx b) = _
  rw [occupation_eq_downward hB hcont hnull F x hF hx b hb hbx]
  exact GreenOccupationKernel.integral_downward hF hb hbx hf

end Actual
end ItoPort.CIRGreenOccupation
