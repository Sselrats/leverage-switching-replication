import ItoPort.CIRFiniteContactStoppedDynkin
import ItoPort.ActualCIRHittingMean

/-!
Actual two-sided exit probabilities for the constructed CIR process on the
original supplied Brownian filtration. The bounded-slope harmonic extension is
the difference of the two previously constructed Poisson clocks.
-/

noncomputable section
namespace ItoPort.CIRTwoSidedExit
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

def harmonic (F a b y : ℝ) : ℝ :=
  1 * CanonicalEntryClock.down F a y + (-1) * CanonicalEntryClock.up F b y

theorem harmonic_C1 {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ 1 (harmonic F a b) :=
  (contDiff_const.mul (CanonicalEntryClock.down_C1 hF ha)).add
    (contDiff_const.mul (CanonicalEntryClock.up_C1 hF b))

theorem harmonic_C2 {F a b y : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hy : 0 < y) (hya : y ≠ a) (hyb : y ≠ b) :
    ContDiffAt ℝ 2 (harmonic F a b) y :=
  (contDiffAt_const.mul (CanonicalEntryClock.down_C2 hF ha hya)).add
    (contDiffAt_const.mul (CanonicalEntryClock.up_C2 hF hy hyb))

theorem harmonic_bounds {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |deriv (harmonic F a b) y| ≤ K ∧
      |harmonic F a b y| ≤ K * |y| :=
  CanonicalEntryClock.linear_combination_bounds 1 (-1)
    (CanonicalEntryClock.down_C1 hF ha) (CanonicalEntryClock.up_C1 hF b)
    (CanonicalEntryClock.down_bounds hF ha) (CanonicalEntryClock.up_bounds hF hb)

theorem harmonic_generator {F a b y : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hay : a < y) (hyb : y < b) :
    GeneratorIdentity.generator F (harmonic F a b) y = 0 := by
  change GeneratorIdentity.generator F (fun z => 1 * CanonicalEntryClock.down F a z +
    (-1) * CanonicalEntryClock.up F b z) y = _
  rw [CanonicalEntryClock.generator_linear_combination F 1 (-1) y
    (CanonicalEntryClock.down_C1 hF ha) (CanonicalEntryClock.up_C1 hF b)
    (CanonicalEntryClock.down_C2 hF ha hay.ne')
    (CanonicalEntryClock.up_C2 hF (ha.trans hay) hyb.ne),
    CanonicalEntryClock.down_generator hF ha hay,
    CanonicalEntryClock.up_generator hF (ha.trans hay) hyb]
  norm_num

theorem harmonic_generator_bound {F a b : ℝ} (hF : 1 < F)
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → y ≠ a → y ≠ b →
      |GeneratorIdentity.generator F (harmonic F a b) y| ≤ C * (1+y) := by
  obtain ⟨Ca, hCa, hga⟩ := CanonicalEntryClock.down_generator_bound hF ha
  obtain ⟨Cb, hCb, hgb⟩ := CanonicalEntryClock.up_generator_bound hF hb
  refine ⟨Ca+Cb, add_nonneg hCa hCb, fun y hy hya hyb => ?_⟩
  change |GeneratorIdentity.generator F (fun z => 1 * CanonicalEntryClock.down F a z +
    (-1) * CanonicalEntryClock.up F b z) y| ≤ _
  rw [CanonicalEntryClock.generator_linear_combination F 1 (-1) y
    (CanonicalEntryClock.down_C1 hF ha) (CanonicalEntryClock.up_C1 hF b)
    (CanonicalEntryClock.down_C2 hF ha hya) (CanonicalEntryClock.up_C2 hF hy hyb)]
  simp only [one_mul, neg_one_mul]
  have h := abs_add_le (GeneratorIdentity.generator F (CanonicalEntryClock.down F a) y)
    (-GeneratorIdentity.generator F (CanonicalEntryClock.up F b) y)
  rw [abs_neg] at h
  have ha' := hga y hy hya
  have hb' := hgb y hy hyb
  nlinarith

theorem harmonic_increment {F a b u v : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    harmonic F a b v - harmonic F a b u = ContactArea.E F v - ContactArea.E F u := by
  have hd := CanonicalEntryClock.down_increment hF ha hu.1 hv.1
  have hu' := CanonicalEntryClock.up_increment hF (ha.trans_le hu.1)
    (ha.trans_le hv.1) hu.2 hv.2
  unfold harmonic
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

def time (a b : ℝ) : Ω → WithTop ℝ≥0 := CIRExitTimes.exitTime a b (S).process

def terminal (a b : ℝ) (ω : Ω) : ℝ :=
  (S).process ((time hBF hcont hnull F x hF hx a b ω).untopD 0) ω

theorem time_stopping (a b : ℝ) : IsStoppingTime 𝓕 (time hBF hcont hnull F x hF hx a b) :=
  CIRExitTimes.exitTime_isStoppingTime a b
    (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous

theorem time_le_firstHit (a b : ℝ) (ω : Ω) :
    time hBF hcont hnull F x hF hx a b ω ≤
      ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b ω := by
  apply hittingAfter_apply_anti (S).process 0 ω
  intro y hy
  exact Or.inr (le_of_eq hy.symm)

theorem time_finite_mean (a b : ℝ) (hb : 0 < b) :
    (∫⁻ ω, time hBF hcont hnull F x hF hx a b ω ∂μ) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top)
  rw [← ActualCIRHittingMean.firstHit_lintegral_eq hBF hcont hnull F x hF hx b hb]
  exact lintegral_mono (time_le_firstHit hBF hcont hnull F x hF hx a b)

theorem terminal_measurable (a b : ℝ) :
    Measurable (terminal hBF hcont hnull F x hF hx a b) := by
  have hτ := time_stopping hBF hcont hnull F x hF hx a b
  exact (S).measurable.comp
    (((hτ.measurable.mono hτ.measurableSpace_le le_rfl).untopD 0).prodMk measurable_id)

theorem terminal_boundary {a b : ℝ} (hax : a < x) (hxb : x < b) :
    ∀ᵐ ω ∂μ, terminal hBF hcont hnull F x hF hx a b ω = a ∨
      terminal hBF hcont hnull F x hF hx a b ω = b := by
  have hτ := time_stopping hBF hcont hnull F x hF hx a b
  have hfin := ae_lt_top (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
    (time_finite_mean hBF hcont hnull F x hF hx a b (hx.trans hxb))
  filter_upwards [hfin] with ω hω
  apply CIRExitTimes.finite_exit_boundary (S).continuous
  · rw [(S).initial]
    exact ⟨hax, hxb⟩
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    change time hBF hcont hnull F x hF hx a b ω = _
    rw [← ht, WithTop.untopD_coe]

theorem harmonic_generator_integral {a b : ℝ} (ha : 0 < a) (ω : Ω) :
    (∫ s, GeneratorIdentity.generator F (harmonic F a b) ((S).process s ω)
      ∂timeMeasure_T ((time hBF hcont hnull F x hF hx a b ω).untopD 0)) = 0 := by
  let c := (time hBF hcont hnull F x hF hx a b ω).untopD 0
  have hcτ : (c : WithTop ℝ≥0) ≤ time hBF hcont hnull F x hF hx a b ω :=
    WithTop.coe_untopD_le _ _
  have hn : ∀ᵐ s ∂timeMeasure, s ≠ c := by
    rw [ae_iff]
    simpa using timeMeasure_singleton c
  have he : (fun s => GeneratorIdentity.generator F (harmonic F a b) ((S).process s ω))
      =ᵐ[timeMeasure_T c] fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with s hs hne
    have hi := CIRExitTimes.inside_before_exit
      ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hs.2 hne)).trans_le hcτ)
    exact harmonic_generator hF ha hi.1 hi.2
  rw [integral_congr_ae he, integral_zero]

theorem expected_harmonic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ ω, harmonic F a b (terminal hBF hcont hnull F x hF hx a b ω) ∂μ) =
      harmonic F a b x := by
  classical
  obtain ⟨K, hK, hbound⟩ := harmonic_bounds hF ha hb.le
  obtain ⟨C, hC, hgen⟩ := harmonic_generator_bound hF ha hb.le
  have hf2 : ContDiffOn ℝ 2 (harmonic F a b) (Ioi 0 \ ({a,b} : Finset ℝ)) := by
    intro y hy
    have hn : y ≠ a ∧ y ≠ b := by simpa using hy.2
    exact (harmonic_C2 hF ha hy.1 hn.1 hn.2).contDiffWithinAt
  have he := (CIRFiniteContactStoppedDynkin.expected_identity
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx (harmonic_C1 hF ha b).contDiffOn hK (fun y _ => (hbound y).1)
    {a,b} hf2 hC (fun y hy hn => by
      have hn' : y ≠ a ∧ y ≠ b := by simpa using hn
      exact hgen y hy hn'.1 hn'.2)
    (time hBF hcont hnull F x hF hx a b)
    (time_stopping hBF hcont hnull F x hF hx a b)
    (time_finite_mean hBF hcont hnull F x hF hx a b hb)).2.2
  have hg : CIRFilteredStoppedDynkin.generatorIntegral
      (ActualCIRControl.driver_filtered hBF hcont hnull)
      (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
      F x hF hx (f := harmonic F a b) (time hBF hcont hnull F x hF hx a b) =
        fun _ => 0 := by
    funext ω
    exact harmonic_generator_integral hBF hcont hnull F x hF hx ha ω
  rw [hg, integral_zero, add_zero] at he
  exact he

/-- The literal probability of hitting the upper endpoint first, expressed by
the actual CIR scale primitive. -/
theorem upper_probability {a b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    μ.real {ω | terminal hBF hcont hnull F x hF hx a b ω = b} =
      (ContactArea.E F x - ContactArea.E F a) /
        (ContactArea.E F b - ContactArea.E F a) := by
  classical
  let A := {ω | terminal hBF hcont hnull F x hF hx a b ω = b}
  have hA : MeasurableSet A := (terminal_measurable hBF hcont hnull F x hF hx a b)
    (measurableSet_singleton b)
  have hi : Integrable (A.indicator (fun _ : Ω => harmonic F a b b - harmonic F a b a)) μ :=
    (integrable_const _).indicator hA
  have he : (fun ω => harmonic F a b (terminal hBF hcont hnull F x hF hx a b ω)) =ᵐ[μ]
      fun ω => harmonic F a b a + A.indicator (fun _ => harmonic F a b b - harmonic F a b a) ω := by
    filter_upwards [terminal_boundary hBF hcont hnull F x hF hx hax hxb] with ω hω
    rcases hω with hl | hr
    · have hn : ω ∉ A := by
        change terminal hBF hcont hnull F x hF hx a b ω ≠ b
        rw [hl]
        exact (hax.trans hxb).ne
      simp only [hl, indicator_of_notMem hn, add_zero]
    · have hm : ω ∈ A := hr
      simp only [hr, indicator_of_mem hm]
      ring
  have hh := expected_harmonic hBF hcont hnull F x hF hx ha (hx.trans hxb)
  rw [integral_congr_ae he, integral_add (integrable_const _) hi,
    integral_const, integral_indicator_const _ hA] at hh
  have hab := hax.trans hxb
  have hba := harmonic_increment hF ha (u := a) (v := b) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  have hxa := harmonic_increment hF ha (u := a) (v := x) ⟨le_rfl, hab.le⟩ ⟨hax.le, hxb.le⟩
  have hpos := CanonicalEntryClock.scale_difference_pos hF ha hab
  apply (eq_div_iff hpos.ne').2
  change μ.real A * (ContactArea.E F b - ContactArea.E F a) = _
  simp only [probReal_univ, smul_eq_mul, one_mul] at hh
  rw [hba] at hh
  linarith


/-- On the probability-one finite-exit event, exiting at the upper endpoint is
exactly the strict ordering of the two literal singleton hitting times. -/
theorem terminal_upper_iff_firstHit_lt {a b : ℝ} (hax : a < x) (hxb : x < b) :
    ∀ᵐ ω ∂μ, terminal hBF hcont hnull F x hF hx a b ω = b ↔
      ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b ω <
        ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx a ω := by
  have hτ := time_stopping hBF hcont hnull F x hF hx a b
  have hfin := ae_lt_top (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
    (time_finite_mean hBF hcont hnull F x hF hx a b (hx.trans hxb))
  filter_upwards [hfin, terminal_boundary hBF hcont hnull F x hF hx hax hxb]
    with ω hω hbd
  let τ := time hBF hcont hnull F x hF hx a b ω
  let Ha := ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx a ω
  let Hb := ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b ω
  have hτb : τ ≤ Hb := time_le_firstHit hBF hcont hnull F x hF hx a b ω
  have hτa : τ ≤ Ha := by
    apply hittingAfter_apply_anti (S).process 0 ω
    intro y hy
    exact Or.inl (le_of_eq hy)
  have hτfinite : τ ≠ ⊤ := hω.ne
  have htime : ((τ.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτfinite
    rw [← ht, WithTop.untopD_coe]
  constructor
  · intro hub
    have hbt : Hb ≤ τ := by
      rw [← htime]
      exact hittingAfter_le_of_mem bot_le hub
    have hta : τ < Ha := lt_of_le_of_ne hτa (by
      intro he
      have hhit : hittingAfter (S).process {a} 0 ω =
          ((τ.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := he.symm.trans htime.symm
      have ha' := ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton
        (S).continuous hhit
      change terminal hBF hcont hnull F x hF hx a b ω = a at ha'
      exact (hax.trans hxb).ne (ha'.symm.trans hub))
    exact hbt.trans_lt hta
  · intro hlt
    rcases hbd with hlow | hupp
    · have hat : Ha ≤ τ := by
        rw [← htime]
        exact hittingAfter_le_of_mem bot_le hlow
      exact False.elim ((not_lt_of_ge (hat.trans hτb)) hlt)
    · exact hupp

/-- The paper's literal first-hit-order probability; all stopping and mean
properties are supplied by the actual CIR construction. -/
theorem firstHit_probability {a b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    μ.real {ω | ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b ω <
      ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx a ω} =
      (ContactArea.E F x - ContactArea.E F a) /
        (ContactArea.E F b - ContactArea.E F a) := by
  rw [← upper_probability hBF hcont hnull F x hF hx ha hax hxb]
  unfold Measure.real
  congr 1
  apply measure_congr
  filter_upwards [terminal_upper_iff_firstHit_lt hBF hcont hnull F x hF hx hax hxb]
    with ω hω
  exact propext hω.symm

end ItoPort.CIRTwoSidedExit
