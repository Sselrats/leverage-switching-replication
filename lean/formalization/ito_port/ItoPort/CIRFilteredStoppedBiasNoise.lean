import ItoPort.FilteredStoppedSquare
import ItoPort.CIRContinuousBiasNoise

/-!
# Actual CIR bias noise at stopping times of a supplied Brownian filtration

Both the state and the continuous bias noise are stopped on growing compact
intervals in the augmented natural filtration. The proved compact square
formula is then evaluated at the supplied-filtration stopping time. Thus the
external stopping time need not be a natural-filtration stopping time.
-/

noncomputable section
namespace ItoPort.CIRFilteredStoppedBiasNoise
open MeasureTheory ProbabilityTheory Filter Set
open CIRExitTimes CIRPredictable
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand ItoPartitionApproximation
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "M" => CIRContinuousBiasNoise.process hB hBm hBc F x hF hx hf hK hfbound
local notation "φ" => CIRBiasIto.rawClass hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound
local notation "MC" => CIRContinuousBiasNoise.process_continuous hB hBm hBc F x hF hx hf hK hfbound
local notation "MA" => CIRContinuousBiasNoise.process_adapted hB hBm hBc F x hF hx hf hK hfbound
local notation "M0" => CIRContinuousBiasNoise.process_initial hB hBm hBc F x hF hx hf hK hfbound

/-- The two bounds grow without needing a lower positive exit barrier. The
actual constructed CIR path is already positive on every repaired path. -/
def radius (x : ℝ) (n : ℕ) : ℝ := x + n + 1

def localTime (n : ℕ) : Ω → WithTop ℝ≥0 :=
  fun ω => min (exitTime (-(radius x n)) (radius x n) M ω)
    (exitTime 0 (radius x n) (S).process ω)

theorem localTime_stopping (n : ℕ) :
    IsStoppingTime (augFiltration (μ := μ) hBm)
      (localTime hB hBm hBc F x hF hx hf hK hfbound n) :=
  (exitTime_isStoppingTime _ _ MA MC).min (exitTime_isStoppingTime _ _ (S).adapted (S).continuous)

private theorem stopped_continuous {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ ω, Continuous (fun t => Z t ω)) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => stoppedProcess Z ρ t ω) := by
  by_cases hρ : ρ ω = ⊤
  · simpa only [stoppedProcess, hρ, min_eq_left le_top, WithTop.untopA,
      WithTop.untopD_coe] using hZ ω
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hρ
    simpa only [stoppedProcess, ← hr, ← WithTop.coe_min, WithTop.untopA,
      WithTop.untopD_coe, Function.comp_def, id_eq] using (hZ ω).comp (continuous_id.min continuous_const)

local notation "ρ" => localTime hB hBm hBc F x hF hx hf hK hfbound

def localState (n : ℕ) : ℝ≥0 → Ω → ℝ := stoppedProcess (S).process (ρ n)
def localNoise (n : ℕ) : ℝ≥0 → Ω → ℝ := stoppedProcess M (ρ n)

local notation "Y" => localState hB hBm hBc F x hF hx hf hK hfbound
local notation "N" => localNoise hB hBm hBc F x hF hx hf hK hfbound

theorem localState_continuous (n : ℕ) (ω : Ω) : Continuous (fun t => Y n t ω) :=
  stopped_continuous (S).continuous (ρ n) ω

theorem localNoise_continuous (n : ℕ) (ω : Ω) : Continuous (fun t => N n t ω) :=
  stopped_continuous MC (ρ n) ω

theorem localState_adapted (n : ℕ) : StronglyAdapted (augFiltration (μ := μ) hBm) (Y n) :=
  (S).adapted.stoppedProcess (S).continuous (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n)

theorem localNoise_adapted (n : ℕ) : StronglyAdapted (augFiltration (μ := μ) hBm) (N n) :=
  (MA).stoppedProcess MC (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n)

theorem localState_at_cap (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Y n t ω = (S).process (StoppingApproximation.cap t (ρ n) ω) ω := by
  simp only [localState, stoppedProcess, StoppingApproximation.cap, min_comm]

theorem localNoise_at_cap (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    N n t ω = M (StoppingApproximation.cap t (ρ n) ω) ω := by
  simp only [localNoise, stoppedProcess, StoppingApproximation.cap, min_comm]

theorem localState_positive (n : ℕ) (t : ℝ≥0) (ω : Ω) : 0 < Y n t ω := by
  rw [localState_at_cap]
  exact (S).positive _ ω

theorem localState_le (n : ℕ) (t : ℝ≥0) (ω : Ω) : Y n t ω ≤ radius x n := by
  rw [localState_at_cap]
  apply (state_mem_Icc_until_exit (S).continuous (a := 0) (b := radius x n) ?_ ?_).2
  · rw [(S).initial ω]
    exact ⟨hx.le, by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  · rw [StoppingApproximation.coe_cap]
    exact (min_le_left _ _).trans (min_le_right _ _)

theorem localNoise_bound (n : ℕ) (t : ℝ≥0) (ω : Ω) : |N n t ω| ≤ radius x n := by
  rw [localNoise_at_cap]
  apply abs_le.mpr
  apply state_mem_Icc_until_exit MC (a := -(radius x n)) (b := radius x n) ?_ ?_
  · rw [M0 ω]
    have hr : 0 ≤ radius x n := by unfold radius; positivity
    exact ⟨neg_nonpos.mpr hr, hr⟩
  · rw [StoppingApproximation.coe_cap]
    exact (min_le_left _ _).trans (min_le_left _ _)

def localCoefficient (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppingMask (ρ n) t ω * deriv f (Y n t ω) * Real.sqrt (2 * Y n t ω / F)

local notation "σ" => localCoefficient hB hBm hBc F x hF hx hf hK hfbound

theorem localCoefficient_adapted (n : ℕ) :
    StronglyAdapted (augFiltration (μ := μ) hBm) (σ n) := by
  have hd := hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hy := localState_adapted hB hBm hBc F x hF hx hf hK hfbound n
  intro t
  have hder : StronglyMeasurable[augFiltration (μ := μ) hBm t] (fun ω => deriv f (Y n t ω)) :=
    ((continuousOn_iff_continuous_domRestrict.1 hd).measurable.comp
      ((hy t).measurable.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0)
        (h := fun ω => localState_positive hB hBm hBc F x hF hx hf hK hfbound n t ω))).stronglyMeasurable
  exact ((stoppingMask_stronglyAdapted
    (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n) t).mul hder).mul
      (Real.continuous_sqrt.comp_stronglyMeasurable ((stronglyMeasurable_const.mul (hy t)).div stronglyMeasurable_const))

theorem localCoefficient_left (n : ℕ) (ω : Ω) : IsLeftContinuous (fun t => σ n t ω) := by
  have hy := localState_continuous hB hBm hBc F x hF hx hf hK hfbound n ω
  have hd := hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hc : Continuous (fun t => deriv f (Y n t ω)) :=
    (continuousOn_iff_continuous_domRestrict.1 hd).comp
      (hy.subtype_mk (fun t => localState_positive hB hBm hBc F x hF hx hf hK hfbound n t ω))
  have hsq : Continuous (fun t => Real.sqrt (2 * Y n t ω / F)) := by fun_prop
  intro t
  exact ((stoppingMask_leftContinuous (ρ n) ω t).mul hc.continuousWithinAt).mul hsq.continuousWithinAt

theorem localCoefficient_bound (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |σ n t ω| ≤ K * Real.sqrt (2 * radius x n / F) := by
  have hsq : Real.sqrt (2 * Y n t ω / F) ≤ Real.sqrt (2 * radius x n / F) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (localState_le hB hBm hBc F x hF hx hf hK hfbound n t ω)
        (by norm_num)) (zero_lt_one.trans hF).le)
  unfold localCoefficient stoppingMask
  split_ifs
  · simp only [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hfbound _ (localState_positive hB hBm hBc F x hF hx hf hK hfbound n t ω))
      hsq (Real.sqrt_nonneg _) hK
  · simp only [zero_mul, abs_zero]
    exact mul_nonneg hK (Real.sqrt_nonneg _)

theorem localCoefficient_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    σ n t ω = stoppingMask (ρ n) t ω *
      deriv f ((S).process t ω) * Real.sqrt (2 * (S).process t ω / F) := by
  by_cases ht : (t : WithTop ℝ≥0) ≤ ρ n ω
  · have hy : Y n t ω = (S).process t ω := stoppedProcess_eq_of_le ht
    simp only [localCoefficient, hy]
  · simp only [localCoefficient, stoppingMask, ite_eq_right ht, zero_mul]

def localClass (n : ℕ) (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBm) :=
  coefficientClass T hBm (σ n)
    (localCoefficient_adapted hB hBm hBc F x hF hx hf hK hfbound n)
    (localCoefficient_left hB hBm hBc F x hF hx hf hK hfbound n)
    (fun t _ ω => localCoefficient_bound hB hBm hBc F x hF hx hf hK hfbound n t ω)

theorem localClass_eq_stop (n : ℕ) (T : ℝ≥0) :
    localClass hB hBm hBc F x hF hx hf hK hfbound n T =
      augStopLp T hBm (StoppingApproximation.cap T (ρ n))
        (StoppingApproximation.cap_isStoppingTime _ T
          (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n)) (φ T) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBm).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2)
  filter_upwards [coefficientClass_ae_eq T hBm (σ n)
      (localCoefficient_adapted hB hBm hBc F x hF hx hf hK hfbound n)
      (localCoefficient_left hB hBm hBc F x hF hx hf hK hfbound n)
      (fun t _ ω => localCoefficient_bound hB hBm hBc F x hF hx hf hK hfbound n t ω),
    coeFn_augStopLp T hBm (StoppingApproximation.cap T (ρ n))
      (StoppingApproximation.cap_isStoppingTime _ T
        (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n)) (φ T),
    CIRBiasIto.rawClass_coe hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound T, ht]
    with z hl hs hφ hz
  dsimp only [localClass]
  rw [hl, hs]
  change σ n z.1 z.2 = _
  rw [localCoefficient_eq, hφ]
  have hm := StoppedDrift.stoppingMask_eq_capMask T (ρ n) z.2 hz
  have hmask : StoppedIntegrandLimit.mask (StoppingApproximation.cap T (ρ n)) z =
      stoppingMask (ρ n) z.1 z.2 := by
    simpa only [StoppedIntegrandLimit.mask, stoppingMask, WithTop.coe_le_coe] using hm.symm
  rw [hmask]
  simp only [CIRLocalCoefficients.diffusion, CIRConstructedProcess.construct, mul_assoc]

theorem localNoise_equation (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → N n t ω =
      itoContinuousMod T hBm (localClass hB hBm hBc F x hF hx hf hK hfbound n T) t ω := by
  rw [localClass_eq_stop]
  filter_upwards [CIRContinuousBiasNoise.process_agrees hB hBm hBc F x hF hx hf hK hfbound T,
    AugmentedStoppedProcess.continuousMod_augStopLp_cap hB.toIsPreBrownianReal T hBm hBc
      (localTime_stopping hB hBm hBc F x hF hx hf hK hfbound n) (φ T)] with ω hm hs t ht
  rw [localNoise_at_cap, hs t ht]
  exact hm _ ((StoppingApproximation.cap_le t (ρ n) ω).trans ht)

/-- Every compact pure-Itô datum is constructed from the actual repaired noise
and the actual state; the square identity is not assumed. -/
def localData (n : ℕ) : FilteredStoppedSquare.Data (μ := μ) hBm where
  state := N n
  coefficient := σ n
  adapted := localNoise_adapted hB hBm hBc F x hF hx hf hK hfbound n
  continuous := localNoise_continuous hB hBm hBc F x hF hx hf hK hfbound n
  initial := fun ω => (stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω from bot_le)).trans (M0 ω)
  coefficient_adapted := localCoefficient_adapted hB hBm hBc F x hF hx hf hK hfbound n
  coefficient_left := localCoefficient_left hB hBm hBc F x hF hx hf hK hfbound n
  stateBound := radius x n
  coefficientBound := K * Real.sqrt (2 * radius x n / F)
  stateBound_nonneg := by unfold radius; positivity
  coefficientBound_nonneg := mul_nonneg hK (Real.sqrt_nonneg _)
  state_bound := localNoise_bound hB hBm hBc F x hF hx hf hK hfbound n
  coefficient_bound := localCoefficient_bound hB hBm hBc F x hF hx hf hK hfbound n
  equation := localNoise_equation hB hBm hBc F x hF hx hf hK hfbound n

/-- These auxiliary localization times escape every deterministic window on
every path by ordinary compactness and continuity. -/
theorem localTime_eventually_gt (T : ℝ≥0) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, (T : WithTop ℝ≥0) < ρ n ω := by
  have hc : Continuous (fun t => max |M t ω| ((S).process t ω)) :=
    ((MC ω).abs).max ((S).continuous ω)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (C - x)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hR : C < radius x m := by
    unfold radius
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb (t : ℝ≥0) (ht : t ≤ T) : |M t ω| < radius x m ∧ (S).process t ω < radius x m := by
    have hh := hC (mem_image_of_mem _ (show t ∈ Icc 0 T from ⟨bot_le, ht⟩))
    exact ⟨(le_max_left _ _).trans_lt (hh.trans_lt hR),
      (le_max_right _ _).trans_lt (hh.trans_lt hR)⟩
  apply lt_min
  · apply lt_of_not_ge
    intro he
    obtain ⟨t, ht, hbdy⟩ := (exitTime_le_iff MC T ω).mp he
    rcases hbdy with hlo | hhi
    have hab := abs_lt.mp (hb t ht).1
    · exact (not_le_of_gt hab.1) hlo
    · exact (not_le_of_gt (abs_lt.mp (hb t ht).1).2) hhi
  · apply lt_of_not_ge
    intro he
    obtain ⟨t, ht, hbdy⟩ := (exitTime_le_iff (S).continuous T ω).mp he
    rcases hbdy with hlo | hhi
    · exact (not_le_of_gt ((S).positive t ω)) hlo
    · exact (not_le_of_gt (hb t ht).2) hhi

theorem localCoefficient_sq_le (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    σ n t ω ^ 2 ≤ (2 * K ^ 2 / F) * (S).process t ω := by
  rw [localCoefficient_eq]
  by_cases ht : (t : WithTop ℝ≥0) ≤ ρ n ω
  · simp only [stoppingMask, ite_eq_left ht, one_mul]
    exact CIRIntegrandL2.integrand_sq_le (F := F) (K := K)
      (H := fun _ : Unit => deriv f ((S).process t ω)) («X» := fun _ : Unit => (S).process t ω)
      (z := ()) (zero_lt_one.trans hF) hK ((S).positive t ω).le (hfbound _ ((S).positive t ω))
  · simp only [stoppingMask, ite_eq_right ht, zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (div_nonneg (by positivity) (zero_lt_one.trans hF).le) ((S).positive t ω).le

variable (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ)
    (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤)
include hnull hτ hmean

/-- Uniform square bounds come from the actual stopped square formula and
actual CIR occupation bound, not a presumed stopped isometry. -/
theorem local_capped_square_bound (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω => N n (StoppingApproximation.cap T τ ω) ω ^ 2) μ ∧
    (∫ ω, N n (StoppingApproximation.cap T τ ω) ω ^ 2 ∂μ) ≤
      (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  let D := localData hB hBm hBc F x hF hx hf hK hfbound n
  obtain ⟨hi, hbi, he⟩ := FilteredStoppedSquare.capped_square_identity D hB hBc hnull hτ T
  have hocc := CIRStoppingOccupation.cappedOccupation_integrable (S) τ hτ T
  have hc0 : 0 ≤ 2 * K ^ 2 / F := div_nonneg (by positivity) (zero_lt_one.trans hF).le
  have hpoint (ω : Ω) : FilteredStoppedSquare.bracket D (StoppingApproximation.cap T τ ω) ω ≤
      (2 * K ^ 2 / F) * CIRStoppingOccupation.cappedOccupation (S) τ T ω := by
    rw [CIRStoppingOccupation.cappedOccupation, ← integral_const_mul]
    exact integral_mono_ae (FilteredStoppedSquare.coefficient_sq_path_integrable D _ ω)
      ((CIRStoppingOccupation.path_integrable (S) _ ω).const_mul _)
      (ae_of_all _ fun t => localCoefficient_sq_le hB hBm hBc F x hF hx hf hK hfbound n t ω)
  have htm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := (ae_lt_top htm hmean).mono fun _ h => h.ne
  have htime : Integrable (StoppingTimeFiniteMean.realTime τ) μ :=
    integrable_toReal_of_lintegral_ne_top htm.aemeasurable hmean
  have hcap : (∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ) ≤
      ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ := by
    apply integral_mono_ae (StoppingTimeFiniteMean.integrable_cap htm T) htime
    filter_upwards [hfinite] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
    simp only [StoppingTimeFiniteMean.realTime, ← hs, WithTop.untopD_coe,
      StoppingApproximation.cap_of_coe T τ hs.symm]
    exact NNReal.coe_le_coe.mpr (min_le_left _ _)
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ ω, FilteredStoppedSquare.bracket D (StoppingApproximation.cap T τ ω) ω ∂μ := he
    _ ≤ ∫ ω, (2 * K ^ 2 / F) * CIRStoppingOccupation.cappedOccupation (S) τ T ω ∂μ :=
      integral_mono_ae hbi (hocc.const_mul _) (ae_of_all _ hpoint)
    _ = (2 * K ^ 2 / F) * ∫ ω, CIRStoppingOccupation.cappedOccupation (S) τ T ω ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((CIRStoppingOccupation.capped_occupation_mean_le (S) τ hB hBc hnull hτ T).trans
        (add_le_add le_rfl hcap)) hc0

/-- Removing only the auxiliary natural compact exits leaves the external
supplied-filtration stopping time untouched. -/
theorem capped_noise_memLp_bound (T : ℝ≥0) :
    MemLp (fun ω => itoContinuousMod T hBm (φ T) (StoppingApproximation.cap T τ ω) ω) 2 μ ∧
    (∫ ω, itoContinuousMod T hBm (φ T) (StoppingApproximation.cap T τ ω) ω ^ 2 ∂μ) ≤
      (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  have he : (fun ω => M (StoppingApproximation.cap T τ ω) ω) =ᵐ[μ]
      fun ω => itoContinuousMod T hBm (φ T) (StoppingApproximation.cap T τ ω) ω := by
    filter_upwards [CIRContinuousBiasNoise.process_agrees hB hBm hBc F x hF hx hf hK hfbound T] with ω hω
    exact hω _ (StoppingApproximation.cap_le T τ ω)
  have hb := CIRMomentBootstrap.integrable_and_mean_le_of_nonneg_limit
    (C := (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ))
    (fun n => (local_capped_square_bound hB hBm hBc F x hF hx hf hK hfbound hnull τ hτ hmean n T).1)
    (fun n => ae_of_all _ fun ω => sq_nonneg _)
    (fun n => (local_capped_square_bound hB hBm hBc F x hF hx hf hK hfbound hnull τ hτ hmean n T).2)
    (ae_of_all _ fun ω => sq_nonneg (M (StoppingApproximation.cap T τ ω) ω)) (by
      exact ae_of_all _ fun ω => tendsto_const_nhds.congr'
        ((localTime_eventually_gt hB hBm hBc F x hF hx hf hK hfbound T ω).mono fun n hn => by
          have ht : ((StoppingApproximation.cap T τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω :=
            (WithTop.coe_le_coe.mpr (StoppingApproximation.cap_le T τ ω)).trans hn.le
          change M (StoppingApproximation.cap T τ ω) ω ^ 2 = N n (StoppingApproximation.cap T τ ω) ω ^ 2
          exact congrArg (fun y : ℝ => y ^ 2) (stoppedProcess_eq_of_le ht).symm))
  have hm := (CIRPredictable.stronglyMeasurable_uncurry
    (CIRPredictable.state_stronglyPredictable MA MC)).measurable.comp
      ((StoppingTimeFiniteMean.measurable_cap
        (hτ.measurable.mono hτ.measurableSpace_le le_rfl) T).prodMk measurable_id)
  refine ⟨((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hb.1).ae_eq he, ?_⟩
  rw [← integral_congr_ae (he.mono fun ω h => congrArg (fun y : ℝ => y ^ 2) h)]
  exact hb.2

/-- The actual unbounded-time noise is L² and centered for a stopping time
in any supplied Brownian filtration. The genuine finite extended mean is explicit. -/
theorem terminalNoise_memLp_centered :
    MemLp (CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ) 2 μ ∧
      (∫ ω, CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω ^ 2 ∂μ) ≤
        (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) ∧
      Tendsto (fun n : ℕ => ∫ ω, |itoContinuousMod n hBm (φ n)
        (StoppingApproximation.cap n τ ω) ω -
          CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω| ∂μ) atTop (𝓝 0) ∧
      (∫ ω, CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω ∂μ) = 0 := by
  have htm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  apply StoppedL2Limit.memLp_and_centered htm ((ae_lt_top htm hmean).mono fun _ h => h.ne)
  · exact fun n => (capped_noise_memLp_bound hB hBm hBc F x hF hx hf hK hfbound hnull τ hτ hmean n).1
  · exact fun n => (capped_noise_memLp_bound hB hBm hBc F x hF hx hf hK hfbound hnull τ hτ hmean n).2
  · exact fun n => (CIRStoppingOccupation.capped_noise_integrable_centered hB hBm hBc hnull hτ n (φ n)).2
  · exact CIRStoppedBiasNoise.terminalNoise_eq_at_cap hB hBm hBc F x hF hx hf hK hfbound τ

end ItoPort.CIRFilteredStoppedBiasNoise
