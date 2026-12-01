import ItoPort.FourThresholdCycleMarksPath
import ItoPort.CIRFourThresholdCycleMeans
import ItoPort.CIRFourThresholdCycleCount
import ItoPort.CIRIntegrableIndependentLegs

/-!
# Genuine first-cycle marks of the actual four-threshold policy

The original policy runs from `a` to its first `beta` hit and back to `a`.
Its held reward may change mode many times along that single cycle. We bound
its literal absolute reward by the occupation of the continuous state-space
envelope `sum |f_i|`. The latter is the sum of two actual Gamma-L1 Green leg
marks. Thus no cycle reward integrability, renewal law, or expected gain is
assumed. The duration and indexed count use their separately proved actual
cycle moments. In particular all affine held rewards satisfy the hypotheses.
-/

noncomputable section
namespace ItoPort.CIRFourThresholdMarkIntegrability
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology BigOperators

def envelope (f : Fin 3 → ℝ → ℝ) (x : ℝ) : ℝ := ∑ i, |f i x|

theorem envelope_continuous {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (envelope f) := continuous_finsetSum _ (fun i _ => (hf i).abs)

theorem abs_le_envelope (f : Fin 3 → ℝ → ℝ) (i : Fin 3) (x : ℝ) :
    |f i x| ≤ envelope f x :=
  Finset.single_le_sum (fun j _ => abs_nonneg (f j x)) (Finset.mem_univ i)

theorem envelope_integrable {F : ℝ} {f : Fin 3 → ℝ → ℝ}
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    Integrable (envelope f) (GammaMeasure.law F) :=
  integrable_finsetSum _ (fun i _ => (hi i).abs)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (beta : ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F a hF ha
local notation "X" => CIRConstructedProcess.Solution.process S
local notation "hX" => ActualCIRControl.solution_adapted hBF hcont hnull F a hF ha
local notation "R" => FourThresholdCycleRotation.returnTime X a beta
local notation "z" => CIRTwoPointCycles.target a beta

/-- Any continuous Gamma-L1 source has an integrable literal occupation on
the whole a-to-beta-to-a cycle, by actual adjacent-leg telescoping. -/
theorem whole_occupation_integrable (hab : a < beta) (f : ℝ → ℝ)
    (hf : Continuous f) (hi : Integrable f (GammaMeasure.law F)) :
    Integrable (CIRCycleOccupation.atStop (CIRIntegrableRegenerativeMarks.rate X f) R) μ := by
  let L := CIRIntegrableIndependentLegs.leg hBF hcont hnull F a hF ha z (fun _ => f)
  have hL (n : ℕ) : Integrable (L n) μ :=
    CIRIntegrableIndependentLegs.leg_integrable hBF hcont hnull F a hF ha z
      (CIRTwoPointCycles.target_pos ha hab) (fun _ => f) (fun _ => hf) (fun _ => hi) n
  apply ((hL 1).snd.fst.add (hL 2).snd.fst).congr
  apply ae_of_all
  intro ω
  change (CIRCycleOccupation.atStop _ (ThresholdHittingPolicy.times X z 2) ω -
      CIRCycleOccupation.atStop _ (ThresholdHittingPolicy.times X z 1) ω) +
    (CIRCycleOccupation.atStop _ (ThresholdHittingPolicy.times X z 3) ω -
      CIRCycleOccupation.atStop _ (ThresholdHittingPolicy.times X z 2) ω) = _
  rw [CIRFourThresholdCycleMeans.entry_zero hBF hcont hnull F a hF ha beta,
    ← CIRFourThresholdCycleMeans.return_eq_times hBF hcont hnull F a hF ha beta]
  have hz : CIRCycleOccupation.atStop (CIRIntegrableRegenerativeMarks.rate X f)
      (fun _ : Ω => (0 : WithTop ℝ≥0)) ω = 0 := by
    rw [CIRCycleOccupation.atStop_eq_integral]
    exact CIRCycleOccupation.primitive_zero _ ω
  rw [hz]
  ring

section HeldReward
variable (gamma zeta : ℝ)
local notation "M" => FourThresholdCycleMarksPath.firstMark X gamma a zeta beta
local notation "P" => FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2)

theorem firstMark_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Measurable (M f) := by
  have hR : IsStoppingTime 𝓕 R :=
    ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX (S).continuous
      (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX (S).continuous
        (isStoppingTime_const 𝓕 (0 : ℝ≥0)))
  exact (FourThresholdCycleMarksPath.prefix_measurable gamma a zeta beta hX (S).continuous f hf hR).mono
    hR.measurableSpace_le le_rfl

theorem primitive_abs_le_variation (f : Fin 3 → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    |P f t ω| ≤ P (fun i y => |f i y|) t ω := by
  rw [FourThresholdRewardPath.primitive_eq_timeIntegral,
    FourThresholdRewardPath.primitive_eq_timeIntegral]
  simpa only [FourThresholdRewardPath.rate, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm
      (fun s => FourThresholdRewardPath.rate X gamma a zeta beta (fun _ => 2) f s ω)
      (μ := timeMeasure_T t))

theorem primitive_variation_nonneg (f : Fin 3 → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ P (fun i y => |f i y|) t ω := by
  rw [FourThresholdRewardPath.primitive_eq_timeIntegral]
  exact integral_nonneg (fun _ => abs_nonneg _)

theorem primitive_variation_le_envelope (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (t : ℝ≥0) (ω : Ω) :
    P (fun i y => |f i y|) t ω ≤
      CIRCycleOccupation.primitive (CIRIntegrableRegenerativeMarks.rate X (envelope f)) t ω := by
  rw [CIRCycleOccupation.primitive,
    CIRLampertiFunctional.timeIntegral_eq_interval]
  apply intervalIntegral.integral_mono_on t.coe_nonneg
    (FourThresholdRewardPath.rate_intervalIntegrable gamma a zeta beta (fun _ => 2)
      (fun i y => |f i y|) (S).continuous (fun i => (hf i).abs) ω 0 t)
    ((((envelope_continuous hf).comp ((S).continuous ω)).comp
      (by fun_prop : Continuous Real.toNNReal)).intervalIntegrable 0 t)
  intro s _
  exact abs_le_envelope f _ _

variable (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)

include hga haz hzb

/-- Signed reward, absolute reward, and count are the literal original-policy
coordinates at the finite raw return, on the proved probability-one event. -/
theorem firstMark_eq_literal (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    M f =ᵐ[μ] fun ω =>
      ((((R ω).untopD 0 : ℝ≥0) : ℝ), P f ((R ω).untopD 0) ω,
        P (fun i y => |f i y|) ((R ω).untopD 0) ω,
        (SwitchingCount.count (FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2))
          ((R ω).untopD 0) ω : ℝ)) := by
  filter_upwards [CIRFourThresholdCycleMeans.return_finite hBF hcont hnull F a hF ha beta
    (haz.trans hzb)] with ω hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
  simpa only [← ht, WithTop.untopD_coe] using
    FourThresholdCycleMarksPath.firstMark_eq gamma a zeta beta f hga haz hzb
      (S).continuous hf ((S).initial ω) ht.symm

theorem variation_integrable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    Integrable (fun ω => (M f ω).2.2.1) μ := by
  have hE := whole_occupation_integrable hBF hcont hnull F a hF ha beta (haz.trans hzb)
    (envelope f) (envelope_continuous hf) (envelope_integrable hi)
  apply hE.mono' (firstMark_measurable hBF hcont hnull F a hF ha beta gamma zeta f hf).snd.snd.fst.aestronglyMeasurable
  filter_upwards [firstMark_eq_literal hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf]
    with ω hω
  rw [hω, Real.norm_eq_abs, abs_of_nonneg
    (primitive_variation_nonneg hBF hcont hnull F a hF ha beta gamma zeta f _ ω)]
  rw [CIRCycleOccupation.atStop_eq_integral]
  exact primitive_variation_le_envelope hBF hcont hnull F a hF ha beta gamma zeta f hf _ ω

theorem reward_integrable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    Integrable (fun ω => (M f ω).2.1) μ := by
  apply (variation_integrable hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf hi).mono'
    (firstMark_measurable hBF hcont hnull F a hF ha beta gamma zeta f hf).snd.fst.aestronglyMeasurable
  filter_upwards [firstMark_eq_literal hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf]
    with ω hω
  rw [hω, Real.norm_eq_abs]
  exact primitive_abs_le_variation hBF hcont hnull F a hF ha beta gamma zeta f _ ω

theorem firstMark_integrable (hg : 0 < gamma)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) : Integrable (M f) μ := by
  have hL : Integrable (fun ω => (M f ω).1) μ :=
    CIRFourThresholdCycleMeans.duration_integrable hBF hcont hnull F a hF ha beta (haz.trans hzb)
  have hN := (CIRFourThresholdCycleCount.cycleCount_integrable_and_integral
    hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb).1
  have hNeq : (fun ω => (M f ω).2.2.2) =ᵐ[μ]
      CIRFourThresholdCycleCount.cycleCount hBF hcont hnull F gamma a zeta beta hF hg hga := by
    filter_upwards [firstMark_eq_literal hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf]
      with ω hω
    rw [hω]
    rfl
  exact hL.prodMk ((reward_integrable hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf hi).prodMk
    ((variation_integrable hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf hi).prodMk
      (hN.congr hNeq.symm)))

/-- For affine held rewards, Gamma integrability follows from the actual
probability normalization and first moment. -/
theorem firstMark_affine_integrable (hg : 0 < gamma) (A D : Fin 3 → ℝ) :
    Integrable (M (fun i y => A i + D i * y)) μ := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  apply firstMark_integrable hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb hg
  · intro i
    fun_prop
  · intro i
    exact (integrable_const (A i)).add ((GammaMeasure.integrable_id_law hF).const_mul (D i))

/-- The paper's literal held reward, including an arbitrary per-mode fee. -/
theorem firstMark_running_reward_integrable (hg : 0 < gamma)
    (eta : ℝ) (level fee : Fin 3 → ℝ) :
    Integrable (M (fun i y => eta * level i - (level i) ^ 2 * y / 2 - fee i)) μ := by
  convert firstMark_affine_integrable hBF hcont hnull F a hF ha beta gamma zeta
    hga haz hzb hg (fun i => eta * level i - fee i) (fun i => -(level i) ^ 2 / 2) using 1
  congr 1
  funext i y
  ring

/-- Genuine variation and count bounds of the actual whole-cycle mark. -/
theorem firstMark_properties (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∀ᵐ ω ∂μ, 0 ≤ (M f ω).1 ∧ 0 ≤ (M f ω).2.2.1 ∧
      |(M f ω).2.1| ≤ (M f ω).2.2.1 ∧ 0 ≤ (M f ω).2.2.2 := by
  filter_upwards [firstMark_eq_literal hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf]
    with ω hω
  rw [hω]
  exact ⟨NNReal.coe_nonneg _,
    primitive_variation_nonneg hBF hcont hnull F a hF ha beta gamma zeta f _ ω,
    primitive_abs_le_variation hBF hcont hnull F a hF ha beta gamma zeta f _ ω,
    Nat.cast_nonneg _⟩

omit hga in
theorem firstMark_mean_duration (f : Fin 3 → ℝ → ℝ) :
    (∫ ω, (M f ω).1 ∂μ) = ContactArea.E F beta - ContactArea.E F a :=
  CIRFourThresholdCycleMeans.mean_duration hBF hcont hnull F a hF ha beta (haz.trans hzb)

omit hga in
theorem firstMark_mean_duration_pos (f : Fin 3 → ℝ → ℝ) :
    0 < ∫ ω, (M f ω).1 ∂μ := by
  rw [firstMark_mean_duration hBF hcont hnull F a hF ha beta gamma zeta haz hzb f,
    ContactArea.E_sub_eq_duration hF ha (ha.trans (haz.trans hzb))]
  exact CycleNumerator.duration_pos hF ha (haz.trans hzb)

theorem firstMark_mean_count (hg : 0 < gamma)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ ω, (M f ω).2.2.2 ∂μ) =
      3 + 2 * ((ContactArea.E F beta - ContactArea.E F zeta) /
        (ContactArea.E F zeta - ContactArea.E F gamma)) := by
  have he : (fun ω => (M f ω).2.2.2) =ᵐ[μ]
      CIRFourThresholdCycleCount.cycleCount hBF hcont hnull F gamma a zeta beta hF hg hga := by
    filter_upwards [firstMark_eq_literal hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb f hf]
      with ω hω
    rw [hω]
    rfl
  rw [integral_congr_ae he]
  exact (CIRFourThresholdCycleCount.cycleCount_integrable_and_integral
    hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb).2

end HeldReward
end ItoPort.CIRFourThresholdMarkIntegrability
