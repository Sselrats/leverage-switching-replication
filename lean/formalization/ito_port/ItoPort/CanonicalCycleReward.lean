import ItoPort.BranchedCyclePolicyReward
import ItoPort.BranchedMirrorPolicyReward
import ItoPort.CIRFiniteContactStoppedDynkin
import ItoPort.CIRIntegrableRegenerativeMarks
import ItoPort.CIRBranchedCycleRewards
import ItoPort.CIRBranchedEntranceCycle
import ItoPort.CIRBranchedCycleMeans
import ItoPort.CanonicalPolicyCalibration

/-! # Stopped bias telescoping for the actual improving cycle

Branch choices are measurable in the earlier stopped past. Pasting the later
stop with the earlier one proves their Dynkin identities from genuine centered
noise. Actual contact values and held-mode geometry yield E[Y] = g E[T] + delta
for both entry directions, including the entrance-zero branch. Both reward and
duration are genuinely L1. The reward equals the actual held running integral
minus all counted interventions, including the terminal entry. No conditional
centering, cycle-reward, independence, or renewal conclusion is assumed.
-/

noncomputable section
namespace ItoPort.CanonicalCycleReward
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology Classical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "hR" => ActualCIRControl.driver_filtered hBF hcont hnull
local notation "hRm" => ActualCIRControl.driver_measurable hBF
local notation "hRc" => ActualCIRControl.driver_continuous (μ := μ) (B := B)
local notation "Y" => CIRStoppingOccupation.terminalState S
local notation "P" => CIRCycleOccupation.atStop
local notation "rate" => CIRIntegrableRegenerativeMarks.rate

/-- Actual finite-contact stopped Dynkin, expressed using the common occupation
primitive and allowing the original Brownian driver to be continuous only a.e. -/
theorem stopped_dynkin {f : ℝ → ℝ}
    (R : CanonicalDeletionVerification.MiddleRegularity F f)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hm : (∫⁻ ω, τ ω ∂μ) ≠ ⊤) :
    Integrable (fun ω => f (Y τ ω)) μ ∧
    Integrable (P (rate (S).process (GeneratorIdentity.generator F f)) τ) μ ∧
    (∫ ω, P (rate (S).process (GeneratorIdentity.generator F f)) τ ω ∂μ) =
      (∫ ω, f (Y τ ω) ∂μ) - f x := by
  have hd := CIRFiniteContactStoppedDynkin.expected_identity hR hRm hRc hnull F x hF hx
    R.first R.slope_nonneg R.slope_bound R.knots R.second
    R.generator_nonneg R.generator_bound τ hτ hm
  have he : P (rate (S).process (GeneratorIdentity.generator F f)) τ =
      CIRFilteredStoppedDynkin.generatorIntegral hR hRm hRc F x hF hx (f := f) τ := by
    funext ω
    exact CIRCycleOccupation.atStop_eq_integral _ _ _
  rw [he]
  have hd' : (∫ ω, f (Y τ ω) ∂μ) = f x +
      ∫ ω, CIRFilteredStoppedDynkin.generatorIntegral hR hRm hRc F x hF hx (f := f) τ ω ∂μ := hd.2.2
  exact ⟨hd.1, hd.2.1, by linarith [hd']⟩

/-- A stopped-past event selects the actual generator increment. Both its L1
property and expectation are conclusions, not martingale premises. -/
theorem selected_dynkin {f : ℝ → ℝ}
    (R : CanonicalDeletionVerification.MiddleRegularity F f)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hle : τ ≤ σ) (hm : (∫⁻ ω, σ ω ∂μ) ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    Integrable (A.indicator (fun ω =>
      P (rate (S).process (GeneratorIdentity.generator F f)) σ ω -
        P (rate (S).process (GeneratorIdentity.generator F f)) τ ω)) μ ∧
    (∫ ω, A.indicator (fun ω =>
      P (rate (S).process (GeneratorIdentity.generator F f)) σ ω -
        P (rate (S).process (GeneratorIdentity.generator F f)) τ ω) ω ∂μ) =
      ∫ ω, A.indicator (fun ω => f (Y σ ω) - f (Y τ ω)) ω ∂μ := by
  let ρ := A.piecewise σ τ
  have hρ : IsStoppingTime 𝓕 ρ :=
    CIRBranchedCycleTimes.stopping_piecewise hτ hσ hτ hle le_rfl hA
  have hρσ : ρ ≤ σ := by
    intro ω
    by_cases ha : ω ∈ A <;> simp only [ρ, piecewise, ha, ite_true, ite_false]
    · exact le_rfl
    · exact hle ω
  have hmρ : (∫⁻ ω, ρ ω ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (lintegral_mono hρσ)
  have hmτ : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hm (lintegral_mono hle)
  have ht := stopped_dynkin hBF hcont hnull F x hF hx R hτ hmτ
  have hr := stopped_dynkin hBF hcont hnull F x hF hx R hρ hmρ
  let G := P (rate (S).process (GeneratorIdentity.generator F f))
  have he : A.indicator (fun ω => G σ ω - G τ ω) = fun ω => G ρ ω - G τ ω := by
    funext ω
    by_cases ha : ω ∈ A <;> simp [G, ρ, CIRCycleOccupation.atStop, stoppedValue, ha]
  have hy : A.indicator (fun ω => f (Y σ ω) - f (Y τ ω)) =
      fun ω => f (Y ρ ω) - f (Y τ ω) := by
    funext ω
    by_cases ha : ω ∈ A <;> simp [ρ, CIRStoppingOccupation.terminalState, ha]
  change Integrable (A.indicator (fun ω => G σ ω - G τ ω)) μ ∧ _
  rw [he, hy]
  exact ⟨hr.2.1.sub ht.2.1, by
    rw [integral_sub hr.2.1 ht.2.1, integral_sub hr.1 ht.1, hr.2.2, ht.2.2]
    ring⟩

/-- Endpoint specialization keeps the branch event and the actual noise
correlated; only deterministic endpoint values are substituted. -/
theorem selected_dynkin_endpoints {f : ℝ → ℝ}
    (R : CanonicalDeletionVerification.MiddleRegularity F f)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hle : τ ≤ σ) (hm : (∫⁻ ω, σ ω ∂μ) ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {v w : ℝ} (hv : ∀ᵐ ω ∂μ, ω ∈ A → Y τ ω = v)
    (hw : ∀ᵐ ω ∂μ, ω ∈ A → Y σ ω = w) :
    Integrable (A.indicator (fun ω =>
      P (rate (S).process (GeneratorIdentity.generator F f)) σ ω -
        P (rate (S).process (GeneratorIdentity.generator F f)) τ ω)) μ ∧
    (∫ ω, A.indicator (fun ω =>
      P (rate (S).process (GeneratorIdentity.generator F f)) σ ω -
        P (rate (S).process (GeneratorIdentity.generator F f)) τ ω) ω ∂μ) =
      μ.real A * (f w - f v) := by
  have hd := selected_dynkin hBF hcont hnull F x hF hx R hτ hσ hle hm hA
  refine ⟨hd.1, hd.2.trans ?_⟩
  have he : A.indicator (fun ω => f (Y σ ω) - f (Y τ ω)) =ᵐ[μ]
      A.indicator (fun _ => f w - f v) := by
    filter_upwards [hv, hw] with ω hv hw
    by_cases ha : ω ∈ A <;> simp [ha, hv, hw]
  rw [integral_congr_ae he, integral_indicator_const _ (hτ.measurableSpace_le _ hA), smul_eq_mul]

/-- One finite family mode supplies the single-bias stopped Dynkin hypotheses. -/
def modeRegularity {n : ℕ} {u : Fin (n+1) → ℝ → ℝ}
    (R : CIRSwitchingIto.Regularity F u) (hm : ∀ k, Measurable (u k)) (k : Fin (n+1)) :
    CanonicalDeletionVerification.MiddleRegularity F (u k) where
  knots := R.knots k
  measurable := hm k
  first := R.first k
  second := R.second k
  slopeConstant := R.slopeConstant
  slope_nonneg := R.slope_nonneg
  slope_bound := R.slope_bound k
  generatorConstant := R.generatorConstant
  generator_nonneg := R.generator_nonneg
  generator_bound := R.generator_bound k

/-- Integration of two actual endpoint values on complementary events. -/
theorem integral_two_values {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    {v w : ℝ} (he : ∀ᵐ ω ∂μ, (ω ∈ A → f ω = v) ∧ (ω ∉ A → f ω = w)) :
    (∫ ω, f ω ∂μ) = μ.real A * v + μ.real Aᶜ * w := by
  have h : f =ᵐ[μ] fun ω => A.indicator (fun _ => v) ω + Aᶜ.indicator (fun _ => w) ω := by
    filter_upwards [he] with ω hω
    by_cases ha : ω ∈ A <;> simp [ha, hω]
  rw [integral_congr_ae h, integral_add ((integrable_const v).indicator hA)
    ((integrable_const w).indicator hA.compl), integral_indicator_const _ hA,
    integral_indicator_const _ hA.compl, smul_eq_mul, smul_eq_mul]

/-- A finite-contact generator telescopes over the genuine three branch
segments. The actual endpoint law and finite cycle mean are proved producers. -/
theorem generator_reward_mean {gamma beta dL dU : ℝ}
    (hg : 0 < gamma) (hgx : gamma < x) (hxb : x < beta)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (u : Fin 3 → ℝ → ℝ) (R : ∀ k, CanonicalDeletionVerification.MiddleRegularity F (u k))
    (kM kL kU kLL kLU : Fin 3) :
    let _τ := CIRBranchedCycleTimes.exitTime (S).process gamma beta
    let A := CIRBranchedCycleTimes.lowerEvent (S).process gamma beta
    let V := CIRBranchedCycleRewards.reward (S).process gamma x beta dL dU
      (GeneratorIdentity.generator F (u kM)) (GeneratorIdentity.generator F (u kL))
      (GeneratorIdentity.generator F (u kU)) (GeneratorIdentity.generator F (u kLL))
      (GeneratorIdentity.generator F (u kLU))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) =
      (μ.real A * u kM gamma + μ.real Aᶜ * u kM beta - u kM x) +
      (μ.real A * (u kL dL - u kL gamma) + μ.real Aᶜ * (u kU dU - u kU beta)) +
      (μ.real A * (u kLL x - u kLL dL) + μ.real Aᶜ * (u kLU x - u kLU dU)) := by
  intro τ A V
  let σ := CIRBranchedCycleTimes.waypointTime (S).process gamma beta dL dU
  let ρ := CIRBranchedCycleTimes.returnTime (S).process gamma x beta dL dU
  have hS := ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx
  have hτ := CIRBranchedCycleTimes.exit_stopping hS (S).continuous gamma beta
  have hσ := CIRBranchedCycleTimes.waypoint_stopping hS (S).continuous gamma beta dL dU
  have hρ := CIRBranchedCycleTimes.return_stopping hS (S).continuous gamma x beta dL dU
  have hτσ : τ ≤ σ := CIRBranchedCycleTimes.exit_le_waypoint _ _ _ _ _
  have hσρ : σ ≤ ρ := CIRBranchedCycleTimes.waypoint_le_return _ _ _ _ _ _
  have hA : MeasurableSet[hτ.measurableSpace] A :=
    CIRBranchedCycleTimes.lowerEvent_measurable hS (S).continuous gamma beta
  have hAσ : MeasurableSet[hσ.measurableSpace] A := hτ.measurableSpace_mono hσ hτσ _ hA
  have hAΩ : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hρfinite := CIRBranchedCycleTimes.return_finite_state
    hBF hcont hnull F gamma x beta hF hg hgx hxb dL dU hdL hdU
  have hρmean := CIRBranchedCycleMeans.duration_mean
    hBF hcont hnull F gamma x beta hF hg hgx hxb dL dU hdL hdU
  have hmρ : (∫⁻ ω, ρ ω ∂μ) ≠ ⊤ :=
    (integrable_toReal_iff hρ.measurable'.aemeasurable (hρfinite.mono fun _ h => h.1)).mp hρmean.1
  have hmσ : (∫⁻ ω, σ ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hmρ (lintegral_mono hσρ)
  have hmτ : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hmσ (lintegral_mono hτσ)
  have ht : ∀ᵐ ω ∂μ, (ω ∈ A → Y τ ω = gamma) ∧ (ω ∉ A → Y τ ω = beta) :=
    CIRBranchedCycleTimes.exit_state_on_branches hBF hcont hnull F gamma x beta hF hg hgx hxb
  have hs : ∀ᵐ ω ∂μ, (ω ∈ A → Y σ ω = dL) ∧ (ω ∉ A → Y σ ω = dU) :=
    (CIRBranchedCycleTimes.waypoint_finite_state
      hBF hcont hnull F gamma x beta hF hg hgx hxb dL dU hdL hdU).mono fun _ h => h.2
  have hr : ∀ᵐ ω ∂μ, Y ρ ω = x := hρfinite.mono fun _ h => h.2
  have hM := stopped_dynkin hBF hcont hnull F x hF hx (R kM) hτ hmτ
  have hMe : (∫ ω, u kM (Y τ ω) ∂μ) = μ.real A * u kM gamma + μ.real Aᶜ * u kM beta :=
    integral_two_values hAΩ (ht.mono fun _ h => ⟨fun ha => congrArg (u kM) (h.1 ha),
      fun ha => congrArg (u kM) (h.2 ha)⟩)
  have hL := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kL) hτ hσ hτσ hmσ hA
    (ht.mono fun _ h => h.1) (hs.mono fun _ h => h.1)
  have hU := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kU) hτ hσ hτσ hmσ hA.compl
    (ht.mono fun _ h => h.2) (hs.mono fun _ h => h.2)
  have hLL := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kLL) hσ hρ hσρ hmρ hAσ
    (hs.mono fun _ h => h.1) (hr.mono fun _ h _ => h)
  have hLU := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kLU) hσ hρ hσρ hmρ hAσ.compl
    (hs.mono fun _ h => h.2) (hr.mono fun _ h _ => h)
  change Integrable (fun ω => (_ + (_ + _)) + (_ + _)) μ ∧ _
  refine ⟨(hM.2.1.add (hL.1.add hU.1)).add (hLL.1.add hLU.1), ?_⟩
  have hsum := (integral_add (hM.2.1.add (hL.1.add hU.1)) (hLL.1.add hLU.1)).trans
    (congrArg₂ (· + ·)
      ((integral_add hM.2.1 (hL.1.add hU.1)).trans
        (congrArg₂ (· + ·) rfl (integral_add hL.1 hU.1)))
      (integral_add hLL.1 hLU.1))
  exact hsum.trans (by rw [hM.2.2, hMe, hL.2, hU.2, hLL.2, hLU.2])

/-- The nonmirror generator sum accounts for two switches on the lower
branch and three on the upper branch, plus the literal entry excess. -/
theorem nonmirror_generator_mean {eta cost r j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgx : gamma < x) (hxbeta : x < beta)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let A := CIRBranchedCycleTimes.lowerEvent (S).process gamma beta
    let V := CIRBranchedCycleRewards.reward (S).process gamma x beta x a
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 2))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) =
      -cost * (2 * μ.real A + 3 * μ.real Aᶜ) -
        (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := by
  intro u A V
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  have hu := CanonicalDeletionVerification.bias_measurable hb R
  have hm := generator_reward_mean hBF hcont hnull F x hF hx hg hgx hxbeta hx hb.lower_pos
    u (modeRegularity F Ru hu) 1 2 0 2 2
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hA : MeasurableSet A :=
    (CIRBranchedCycleTimes.exit_stopping
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta).measurableSpace_le _
        (CIRBranchedCycleTimes.lowerEvent_measurable
          (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta)
  have hprob := probReal_compl_eq_one_sub (μ := μ) hA
  have hj := (CanonicalPolicyCalibration.outer_jumps hb).1
  simp only [u, CanonicalDeletionVerification.bias, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at *
  rw [hgamma, hbeta, hprob]
  linear_combination -(1 - μ.real A) * hj

/-- The mirror uses the original CIR generator. Its three-switch branch is
now the lower branch; no ordering between b and beta is introduced. -/
theorem mirror_generator_mean {eta cost r j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgx : gamma < x) (hxbeta : x < beta)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let A := CIRBranchedCycleTimes.lowerEvent (S).process gamma beta
    let V := CIRBranchedCycleRewards.reward (S).process gamma x beta b x
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 0))
      (GeneratorIdentity.generator F (u 0))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) =
      -cost * (3 * μ.real A + 2 * μ.real Aᶜ) -
        (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := by
  intro u A V
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  have hu := CanonicalDeletionVerification.bias_measurable hb R
  have hm := generator_reward_mean hBF hcont hnull F x hF hx hg hgx hxbeta hb.upper_pos hx
    u (modeRegularity F Ru hu) 1 2 0 0 0
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hA : MeasurableSet A :=
    (CIRBranchedCycleTimes.exit_stopping
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta).measurableSpace_le _
        (CIRBranchedCycleTimes.lowerEvent_measurable
          (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta)
  have hprob := probReal_compl_eq_one_sub (μ := μ) hA
  have hj := (CanonicalPolicyCalibration.outer_jumps hb).2
  simp only [u, CanonicalDeletionVerification.bias, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at *
  rw [hgamma, hbeta, hprob]
  linear_combination -(μ.real A) * hj

/-- One actual event supplies integrability of every mode's literal generator
on every finite horizon, including the random completed cycle time. -/
theorem generator_path_integrable {u : Fin 3 → ℝ → ℝ}
    (R : ∀ k, CanonicalDeletionVerification.MiddleRegularity F (u k)) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∀ k,
      Integrable (fun t => GeneratorIdentity.generator F (u k) ((S).process t ω)) (timeMeasure_T T) := by
  have h (n : ℕ) (k : Fin 3) : ∀ᵐ ω ∂μ,
      Integrable (fun t => GeneratorIdentity.generator F (u k) ((S).process t ω)) (timeMeasure_T n) :=
    (CIRBiasIto.actual_generator_integrable_prod (hR).toIsPreBrownianReal hRm hRc F x hF hx
      (R k).first (R k).knots (R k).second (R k).generator_nonneg (R k).generator_bound n).prod_left_ae
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with ω hω T k
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (hω n k).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hn) le_rfl)

/-- Pointwise calibration integrates along a genuine measurable held-mode
path. The two selected integrands are L1 by finite selection. -/
theorem calibrated_integral {X : ℝ≥0 → ℝ} {q : ℝ≥0 → Fin 3}
    {f h : Fin 3 → ℝ → ℝ} {g : ℝ} {T : ℝ≥0}
    (hf : ∀ k, Integrable (fun t => f k (X t)) (timeMeasure_T T))
    (hh : ∀ k, Integrable (fun t => h k (X t)) (timeMeasure_T T))
    (hq : Measurable q) (hcal : ∀ t, f (q t) (X t) + h (q t) (X t) = g) :
    (∫ t, f (q t) (X t) ∂timeMeasure_T T) +
      (∫ t, h (q t) (X t) ∂timeMeasure_T T) = g * T := by
  rw [← integral_add (FiniteSwitchingIto.selected_integrable _ hf hq)
    (FiniteSwitchingIto.selected_integrable _ hh hq)]
  simp_rw [hcal]
  simp [integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc, mul_comm]

/-- Entrance-zero generator telescoping uses only beta, d, and the return
state. Strict positivity removes the lower event, so no bias value at zero is
used or required. -/
theorem entrance_generator_reward_mean {beta dL dU : ℝ}
    (hxb : x < beta) (hdU : 0 < dU)
    (u : Fin 3 → ℝ → ℝ) (R : ∀ k, CanonicalDeletionVerification.MiddleRegularity F (u k))
    (kM kL kU kLL kLU : Fin 3) :
    let V := CIRBranchedCycleRewards.reward (S).process 0 x beta dL dU
      (GeneratorIdentity.generator F (u kM)) (GeneratorIdentity.generator F (u kL))
      (GeneratorIdentity.generator F (u kU)) (GeneratorIdentity.generator F (u kLL))
      (GeneratorIdentity.generator F (u kLU))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) =
      (u kM beta - u kM x) + (u kU dU - u kU beta) + (u kLU x - u kLU dU) := by
  intro V
  let τ := CIRBranchedCycleTimes.exitTime (S).process 0 beta
  let σ := CIRBranchedCycleTimes.waypointTime (S).process 0 beta dL dU
  let ρ := CIRBranchedCycleTimes.returnTime (S).process 0 x beta dL dU
  have hS := ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx
  have hτ := CIRBranchedCycleTimes.exit_stopping hS (S).continuous 0 beta
  have hσ := CIRBranchedCycleTimes.waypoint_stopping hS (S).continuous 0 beta dL dU
  have hρ := CIRBranchedCycleTimes.return_stopping hS (S).continuous 0 x beta dL dU
  have hτσ : τ ≤ σ := CIRBranchedCycleTimes.exit_le_waypoint _ _ _ _ _
  have hσρ : σ ≤ ρ := CIRBranchedCycleTimes.waypoint_le_return _ _ _ _ _ _
  have hρfinite := CIRBranchedEntranceCycle.entrance_return_finite
    hBF hcont hnull F x beta hF hx hxb dL dU hdU
  have hρmean := CIRBranchedEntranceCycle.entrance_duration_mean
    hBF hcont hnull F x beta hF hx hxb dL dU hdU
  have hmρ : (∫⁻ ω, ρ ω ∂μ) ≠ ⊤ :=
    (integrable_toReal_iff hρ.measurable'.aemeasurable hρfinite).mp hρmean.1
  have hmσ : (∫⁻ ω, σ ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hmρ (lintegral_mono hσρ)
  have hmτ : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hmσ (lintegral_mono hτσ)
  have hempty := CIRBranchedEntranceCycle.lowerEvent_zero_empty (S).positive beta
  have hs_eq : σ = ThresholdHittingPolicy.hitAfterStopping (S).process {dU} τ := by
    change (CIRBranchedCycleTimes.lowerEvent (S).process 0 beta).piecewise _ _ = _
    rw [hempty, piecewise_empty]
    rfl
  have hstates : ∀ᵐ ω ∂μ, Y τ ω = beta ∧ Y σ ω = dU ∧ Y ρ ω = x := by
    filter_upwards [hρfinite] with ω hr
    have hs : σ ω ≠ ⊤ := ne_top_of_le_ne_top hr (hσρ ω)
    have ht : τ ω ≠ ⊤ := ne_top_of_le_ne_top hs (hτσ ω)
    obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp ht
    obtain ⟨s, hs'⟩ := WithTop.ne_top_iff_exists.mp hs
    obtain ⟨r, hr'⟩ := WithTop.ne_top_iff_exists.mp hr
    have hyt : (S).process t ω = beta := by
      have hh := ThresholdHittingPolicy.finite_hitAfterStopping_mem
        (X := (S).process) (A := {0, beta})
        («S» := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0))
        (isClosed_singleton.union isClosed_singleton) (S).continuous ht'.symm
      have hh' : (S).process t ω = 0 ∨ (S).process t ω = beta := by simpa using hh
      exact hh'.resolve_left ((S).positive t ω).ne'
    have hys : (S).process s ω = dU :=
      ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous
        ((congrFun hs_eq ω).symm.trans hs'.symm)
    have hyr : (S).process r ω = x :=
      ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous hr'.symm
    refine ⟨?_, ?_, ?_⟩
    · simpa only [CIRStoppingOccupation.terminalState, ← ht', WithTop.untopD_coe] using hyt
    · simpa only [CIRStoppingOccupation.terminalState, ← hs', WithTop.untopD_coe] using hys
    · change (S).process ((ρ ω).untopD 0) ω = x
      change (r : WithTop ℝ≥0) = ρ ω at hr'
      rw [← hr', WithTop.untopD_coe]
      exact hyr
  have hM := stopped_dynkin hBF hcont hnull F x hF hx (R kM) hτ hmτ
  have hMe : (∫ ω, u kM (Y τ ω) ∂μ) = u kM beta := by
    rw [integral_congr_ae (hstates.mono fun _ h => congrArg (u kM) h.1)]
    simp
  have hU := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kU) hτ hσ hτσ hmσ
    (A := univ) MeasurableSet.univ (hstates.mono fun _ h _ => h.1) (hstates.mono fun _ h _ => h.2.1)
  have hLU := selected_dynkin_endpoints hBF hcont hnull F x hF hx (R kLU) hσ hρ hσρ hmρ
    (A := univ) MeasurableSet.univ (hstates.mono fun _ h _ => h.2.1) (hstates.mono fun _ h _ => h.2.2)
  simp only [indicator_univ, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hU hLU
  have he : V = fun ω =>
      P (rate (S).process (GeneratorIdentity.generator F (u kM))) τ ω +
      (P (rate (S).process (GeneratorIdentity.generator F (u kU))) σ ω -
        P (rate (S).process (GeneratorIdentity.generator F (u kU))) τ ω) +
      (P (rate (S).process (GeneratorIdentity.generator F (u kLU))) ρ ω -
        P (rate (S).process (GeneratorIdentity.generator F (u kLU))) σ ω) := by
    funext ω
    simp only [V, CIRBranchedCycleRewards.reward, CIRBranchedCycleRewards.selectedIncrement,
      hempty, indicator_empty, compl_empty, indicator_univ, zero_add]
    rfl
  rw [he]
  refine ⟨(hM.2.1.add hU.1).add hLU.1, ?_⟩
  have hsum := (integral_add (hM.2.1.add hU.1) hLU.1).trans
    (congrArg₂ (· + ·) (integral_add hM.2.1 hU.1) rfl)
  exact hsum.trans (by rw [hM.2.2, hMe, hU.2, hLU.2])

/-- At entrance zero the nonmirror cycle has three genuine switches; the
lower contact value is absent from this identity. -/
theorem entrance_nonmirror_generator_mean {eta cost r j g a b beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle) (hxbeta : x < beta)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let V := CIRBranchedCycleRewards.reward (S).process 0 x beta x a
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 2))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) = -3 * cost -
      (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := by
  intro u V
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  have hu := CanonicalDeletionVerification.bias_measurable hb R
  have hm := entrance_generator_reward_mean hBF hcont hnull F x hF hx (dL := x) hxbeta hb.lower_pos
    u (modeRegularity F Ru hu) 1 2 0 2 2
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hj := (CanonicalPolicyCalibration.outer_jumps hb).1
  simp only [u, CanonicalDeletionVerification.bias, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  rw [hbeta]
  linarith

/-- The entrance mirror has two genuine switches, and its counterfactual
last search at the return state has zero occupation. -/
theorem entrance_mirror_generator_mean {eta cost r j g a b beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle) (hxbeta : x < beta)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let V := CIRBranchedCycleRewards.reward (S).process 0 x beta b x
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 0))
      (GeneratorIdentity.generator F (u 0))
    Integrable V μ ∧ (∫ ω, V ω ∂μ) = -2 * cost -
      (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := by
  intro u V
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  have hu := CanonicalDeletionVerification.bias_measurable hb R
  have hm := entrance_generator_reward_mean hBF hcont hnull F x hF hx (dL := b) hxbeta hx
    u (modeRegularity F Ru hu) 1 2 0 0 0
  refine ⟨hm.1, hm.2.trans ?_⟩
  simp only [u, CanonicalDeletionVerification.bias, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  rw [hbeta]
  ring

/-- The actual three-segment running reward with all charged entry switches. -/
def nonmirrorNetReward {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (eta cost r i j gamma a z beta : ℝ) (ω : Ω) : ℝ :=
  CIRBranchedCycleRewards.reward X gamma z beta z a
    (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
    (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta j)
    (GeneratorIdentity.reward eta j) ω -
      cost * (if ω ∈ CIRBranchedCycleTimes.lowerEvent X gamma beta then 2 else 3)

/-- Actual generator calibration on the middle-start policy identifies the
literal branch reward and duration on a single event. -/
theorem nonmirror_calibrated_sum {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let V := CIRBranchedCycleRewards.reward (S).process gamma x beta x a
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 2))
    let W := CIRBranchedCycleRewards.reward (S).process gamma x beta x a
      (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
      (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta j) (GeneratorIdentity.reward eta j)
    ∀ᵐ ω ∂μ, V ω + W ω = g * StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a) ω := by
  intro u V W
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  let Rm := modeRegularity F Ru (CanonicalDeletionVerification.bias_measurable hb R)
  let G : Fin 3 → ℝ → ℝ := fun k => GeneratorIdentity.generator F (u k)
  let H : Fin 3 → ℝ → ℝ := fun k =>
    GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k)
  let ρ := CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a
  have hfin : ∀ᵐ ω ∂μ, ρ ω ≠ ⊤ := by
    rcases hg.eq_or_lt with he | hp
    · have he' : gamma = 0 := he.symm
      subst gamma
      exact CIRBranchedEntranceCycle.entrance_return_finite
        hBF hcont hnull F x beta hF hx hxbeta x a hb.lower_pos
    · exact (CIRBranchedCycleTimes.return_finite_state
        hBF hcont hnull F gamma x beta hF hp hgx hxbeta x a hx hb.lower_pos).mono fun _ h => h.1
  filter_upwards [generator_path_integrable hBF hcont hnull F x hF hx Rm,
    hfin]
    with ω hGI hf
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
  have hHi (k : Fin 3) : Integrable (fun s => H k ((S).process s ω)) (timeMeasure_T t) := by
    change Integrable (fun s => eta * _ - _ ^ 2 * (S).process s ω / 2) _
    exact (integrable_const _).sub (((CIRStoppingOccupation.path_integrable S t ω).const_mul _).div_const 2)
  have hGe := BranchedCyclePolicyReward.selected_eq_reward gamma a x beta hgx hax hxbeta
    (S).continuous G ht.symm (hGI t)
  have hHe := BranchedCyclePolicyReward.selected_eq_reward gamma a x beta hgx hax hxbeta
    (S).continuous H ht.symm hHi
  change _ = V ω at hGe
  change _ = W ω at hHe
  rw [← hGe, ← hHe, CIRCycleOccupation.atStop_eq_integral,
    CIRCycleOccupation.atStop_eq_integral]
  change (∫ s, _ ∂timeMeasure_T ((ρ ω).untopD 0)) +
    (∫ s, _ ∂timeMeasure_T ((ρ ω).untopD 0)) = g * (((ρ ω).untopD 0 : ℝ≥0) : ℝ)
  rw [← ht, WithTop.untopD_coe]
  apply calibrated_integral (hGI t) hHi
    (FourThresholdOccupationPath.process_measurable gamma a x beta (fun _ => 1) ω)
  intro s
  exact CanonicalPolicyCalibration.generator_eq_of_holding hb hxb hmiddle ((S).positive s ω)
    (BranchedCyclePolicyPath.holding gamma a x beta hgx hax hxbeta (S).continuous ((S).initial ω) s)

/-- Genuine first-cycle net reward identity. The duration, reward L1, and
expected value are derived on the original CIR path from stopped Dynkin and
actual policy geometry; none is an input. -/
theorem nonmirror_mean {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (nonmirrorNetReward (S).process eta cost r i j gamma a x beta) μ ∧
    (∫ ω, nonmirrorNetReward (S).process eta cost r i j gamma a x beta ω ∂μ) =
      g * CanonicalEntryClock.entryJump F gamma a x beta +
        (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := by
  let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
  let V := CIRBranchedCycleRewards.reward (S).process gamma x beta x a
    (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
    (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 2))
    (GeneratorIdentity.generator F (u 2))
  let W := CIRBranchedCycleRewards.reward (S).process gamma x beta x a
    (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
    (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta j) (GeneratorIdentity.reward eta j)
  let T := StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a)
  let A := CIRBranchedCycleTimes.lowerEvent (S).process gamma beta
  let N : Ω → ℝ := fun ω => if ω ∈ A then 2 else 3
  have hG := nonmirror_generator_mean hBF hcont hnull F x hF hx hb R hg hgx hxbeta hgamma hbeta
  have hcal := nonmirror_calibrated_sum hBF hcont hnull F x hF hx hb R hg.le hgx hax hxb hxbeta hmiddle
  have hT := CIRBranchedCycleMeans.nonmirror_mean hBF hcont hnull F gamma x beta hF hg hgx hxbeta a hb.lower_pos hax
  have hWi : Integrable W μ := ((hT.1.const_mul g).sub hG.1).congr (by
    filter_upwards [hcal] with ω hω
    change g * T ω - V ω = W ω
    change V ω + W ω = g * T ω at hω
    linarith)
  have hA : MeasurableSet A :=
    (CIRBranchedCycleTimes.exit_stopping
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta).measurableSpace_le _
        (CIRBranchedCycleTimes.lowerEvent_measurable
          (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta)
  have hNi : Integrable N μ := Integrable.piecewise hA (integrable_const (2 : ℝ)) (integrable_const 3)
  have hNe : (∫ ω, N ω ∂μ) = μ.real A * 2 + μ.real Aᶜ * 3 :=
    integral_two_values hA (ae_of_all _ fun ω => by simp [N])
  have hsum : (∫ ω, V ω ∂μ) + (∫ ω, W ω ∂μ) = g * ∫ ω, T ω ∂μ := by
    rw [← integral_add hG.1 hWi, integral_congr_ae hcal, integral_const_mul]
  refine ⟨hWi.sub (hNi.const_mul cost), ?_⟩
  change (∫ ω, W ω - cost * N ω ∂μ) = _
  rw [integral_sub hWi (hNi.const_mul cost), integral_const_mul, hNe]
  have hG' : (∫ ω, V ω ∂μ) = -cost * (2 * μ.real A + 3 * μ.real Aᶜ) -
      (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := hG.2
  have hT' : (∫ ω, T ω ∂μ) = CanonicalEntryClock.entryJump F gamma a x beta := hT.2
  rw [hG', hT'] at hsum
  nlinarith [hsum]

/-- The actual three-segment running reward with all charged entry switches. -/
def mirrorNetReward {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (eta cost r i j gamma b z beta : ℝ) (ω : Ω) : ℝ :=
  CIRBranchedCycleRewards.reward X gamma z beta b z
    (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
    (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r)
    (GeneratorIdentity.reward eta r) ω -
      cost * (if ω ∈ CIRBranchedCycleTimes.lowerEvent X gamma beta then 3 else 2)

/-- Actual generator calibration on the middle-start policy identifies the
literal branch reward and duration on a single event. -/
theorem mirror_calibrated_sum {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g) :
    let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
    let V := CIRBranchedCycleRewards.reward (S).process gamma x beta b x
      (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
      (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 0))
      (GeneratorIdentity.generator F (u 0))
    let W := CIRBranchedCycleRewards.reward (S).process gamma x beta b x
      (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
      (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r)
    ∀ᵐ ω ∂μ, V ω + W ω = g * StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x) ω := by
  intro u V W
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  let Rm := modeRegularity F Ru (CanonicalDeletionVerification.bias_measurable hb R)
  let G : Fin 3 → ℝ → ℝ := fun k => GeneratorIdentity.generator F (u k)
  let H : Fin 3 → ℝ → ℝ := fun k =>
    GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k)
  let ρ := CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x
  have hfin : ∀ᵐ ω ∂μ, ρ ω ≠ ⊤ := by
    rcases hg.eq_or_lt with he | hp
    · have he' : gamma = 0 := he.symm
      subst gamma
      exact CIRBranchedEntranceCycle.entrance_return_finite
        hBF hcont hnull F x beta hF hx hxbeta b x hx
    · exact (CIRBranchedCycleTimes.return_finite_state
        hBF hcont hnull F gamma x beta hF hp hgx hxbeta b x hb.upper_pos hx).mono fun _ h => h.1
  filter_upwards [generator_path_integrable hBF hcont hnull F x hF hx Rm,
    hfin]
    with ω hGI hf
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
  have hHi (k : Fin 3) : Integrable (fun s => H k ((S).process s ω)) (timeMeasure_T t) := by
    change Integrable (fun s => eta * _ - _ ^ 2 * (S).process s ω / 2) _
    exact (integrable_const _).sub (((CIRStoppingOccupation.path_integrable S t ω).const_mul _).div_const 2)
  have hGe := BranchedMirrorPolicyReward.selected_eq_reward gamma x b beta hgx hxb hxbeta
    (S).continuous G ht.symm (hGI t)
  have hHe := BranchedMirrorPolicyReward.selected_eq_reward gamma x b beta hgx hxb hxbeta
    (S).continuous H ht.symm hHi
  change _ = V ω at hGe
  change _ = W ω at hHe
  rw [← hGe, ← hHe, CIRCycleOccupation.atStop_eq_integral,
    CIRCycleOccupation.atStop_eq_integral]
  change (∫ s, _ ∂timeMeasure_T ((ρ ω).untopD 0)) +
    (∫ s, _ ∂timeMeasure_T ((ρ ω).untopD 0)) = g * (((ρ ω).untopD 0 : ℝ≥0) : ℝ)
  rw [← ht, WithTop.untopD_coe]
  apply calibrated_integral (hGI t) hHi
    ((measurable_of_finite RelaxedFourThresholdPolicy.swapMode).comp
      (FourThresholdOccupationPath.process_measurable (-beta) (-b) (-x) (-gamma) (fun _ => 1) ω))
  intro s
  exact CanonicalPolicyCalibration.mirror_generator_eq_of_holding hb hax hmiddle ((S).positive s ω)
    (BranchedMirrorPolicyPath.holding gamma x b beta hgx hxb hxbeta (S).continuous ((S).initial ω) s)

/-- Genuine first-cycle net reward identity. The duration, reward L1, and
expected value are derived on the original CIR path from stopped Dynkin and
actual policy geometry; none is an input. -/
theorem mirror_mean {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (mirrorNetReward (S).process eta cost r i j gamma b x beta) μ ∧
    (∫ ω, mirrorNetReward (S).process eta cost r i j gamma b x beta ω ∂μ) =
      g * CanonicalMirrorClock.entryJump F gamma x b beta +
        (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := by
  let u := CanonicalDeletionVerification.bias F eta cost r j g a b middle
  let V := CIRBranchedCycleRewards.reward (S).process gamma x beta b x
    (GeneratorIdentity.generator F (u 1)) (GeneratorIdentity.generator F (u 2))
    (GeneratorIdentity.generator F (u 0)) (GeneratorIdentity.generator F (u 0))
    (GeneratorIdentity.generator F (u 0))
  let W := CIRBranchedCycleRewards.reward (S).process gamma x beta b x
    (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
    (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r)
  let T := StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x)
  let A := CIRBranchedCycleTimes.lowerEvent (S).process gamma beta
  let N : Ω → ℝ := fun ω => if ω ∈ A then 3 else 2
  have hG := mirror_generator_mean hBF hcont hnull F x hF hx hb R hg hgx hxbeta hgamma hbeta
  have hcal := mirror_calibrated_sum hBF hcont hnull F x hF hx hb R hg.le hgx hax hxb hxbeta hmiddle
  have hT := CIRBranchedCycleMeans.mirror_mean hBF hcont hnull F gamma x beta hF hg hgx hxbeta b hxb
  have hWi : Integrable W μ := ((hT.1.const_mul g).sub hG.1).congr (by
    filter_upwards [hcal] with ω hω
    change g * T ω - V ω = W ω
    change V ω + W ω = g * T ω at hω
    linarith)
  have hA : MeasurableSet A :=
    (CIRBranchedCycleTimes.exit_stopping
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta).measurableSpace_le _
        (CIRBranchedCycleTimes.lowerEvent_measurable
          (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous gamma beta)
  have hNi : Integrable N μ := Integrable.piecewise hA (integrable_const (3 : ℝ)) (integrable_const 2)
  have hNe : (∫ ω, N ω ∂μ) = μ.real A * 3 + μ.real Aᶜ * 2 :=
    integral_two_values hA (ae_of_all _ fun ω => by simp [N])
  have hsum : (∫ ω, V ω ∂μ) + (∫ ω, W ω ∂μ) = g * ∫ ω, T ω ∂μ := by
    rw [← integral_add hG.1 hWi, integral_congr_ae hcal, integral_const_mul]
  refine ⟨hWi.sub (hNi.const_mul cost), ?_⟩
  change (∫ ω, W ω - cost * N ω ∂μ) = _
  rw [integral_sub hWi (hNi.const_mul cost), integral_const_mul, hNe]
  have hG' : (∫ ω, V ω ∂μ) = -cost * (3 * μ.real A + 2 * μ.real Aᶜ) -
      (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := hG.2
  have hT' : (∫ ω, T ω ∂μ) = CanonicalMirrorClock.entryJump F gamma x b beta := hT.2
  rw [hG', hT'] at hsum
  nlinarith [hsum]

/-- An algebraic consumer of already-derived genuine L1 and calibration.
The actual cycle wrappers below discharge both inputs by stopped Dynkin. -/
theorem calibrated_reward_mean {G W T : Ω → ℝ} {g cost n delta : ℝ}
    (hG : Integrable G μ) (hT : Integrable T μ)
    (hcal : ∀ᵐ ω ∂μ, G ω + W ω = g * T ω)
    (hmean : (∫ ω, G ω ∂μ) = -n * cost - delta) :
    Integrable (fun ω => W ω - cost * n) μ ∧
      (∫ ω, W ω - cost * n ∂μ) = g * (∫ ω, T ω ∂μ) + delta := by
  have hW : Integrable W μ := ((hT.const_mul g).sub hG).congr (by
    filter_upwards [hcal] with ω hω
    change g * T ω - G ω = W ω
    linarith)
  have hsum : (∫ ω, G ω ∂μ) + (∫ ω, W ω ∂μ) = g * ∫ ω, T ω ∂μ := by
    rw [← integral_add hG hW, integral_congr_ae hcal, integral_const_mul]
  refine ⟨hW.sub (integrable_const _), ?_⟩
  rw [integral_sub hW (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  rw [hmean] at hsum
  nlinarith

/-- Entrance nonmirror net reward, with no fictitious lower contact value. -/
theorem entrance_nonmirror_mean {eta cost r i j g a b beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (nonmirrorNetReward (S).process eta cost r i j 0 a x beta) μ ∧
    (∫ ω, nonmirrorNetReward (S).process eta cost r i j 0 a x beta ω ∂μ) =
      g * CanonicalEntranceClock.entryDuration F a beta +
        (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := by
  have hG := entrance_nonmirror_generator_mean hBF hcont hnull F x hF hx hb R hxbeta hbeta
  have hcal := nonmirror_calibrated_sum hBF hcont hnull F x hF hx hb R (gamma := 0)
    le_rfl hx hax hxb hxbeta (fun y hy _ hyb => hmiddle y hy hyb)
  have hT := CIRBranchedEntranceCycle.nonmirror_mean hBF hcont hnull F x beta hF hx hxbeta a hb.lower_pos hax
  have hm := calibrated_reward_mean hG.1 hT.1 hcal hG.2
  have hempty := CIRBranchedEntranceCycle.lowerEvent_zero_empty (S).positive beta
  have he : nonmirrorNetReward (S).process eta cost r i j 0 a x beta =
      fun ω => CIRBranchedCycleRewards.reward (S).process 0 x beta x a
        (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
        (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta j)
        (GeneratorIdentity.reward eta j) ω - cost * 3 := by
    funext ω
    simp only [nonmirrorNetReward, hempty, mem_empty_iff_false, ite_false]
  rw [he]
  simpa only [hT.2] using hm

/-- Entrance mirror net reward: beta→x is the sole return leg and precisely
two actual switches are charged. -/
theorem entrance_mirror_mean {eta cost r i j g a b beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (mirrorNetReward (S).process eta cost r i j 0 b x beta) μ ∧
    (∫ ω, mirrorNetReward (S).process eta cost r i j 0 b x beta ω ∂μ) =
      g * CanonicalMirrorClock.entryJump F 0 x b beta +
        (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := by
  have hG := entrance_mirror_generator_mean hBF hcont hnull F x hF hx hb R hxbeta hbeta
  have hcal := mirror_calibrated_sum hBF hcont hnull F x hF hx hb R (gamma := 0)
    le_rfl hx hax hxb hxbeta (fun y hy _ hyb => hmiddle y hy hyb)
  have hT := CIRBranchedEntranceCycle.mirror_mean hBF hcont hnull F x beta hF hx hxbeta b
  have hm := calibrated_reward_mean hG.1 hT.1 hcal hG.2
  have hempty := CIRBranchedEntranceCycle.lowerEvent_zero_empty (S).positive beta
  have he : mirrorNetReward (S).process eta cost r i j 0 b x beta =
      fun ω => CIRBranchedCycleRewards.reward (S).process 0 x beta b x
        (GeneratorIdentity.reward eta i) (GeneratorIdentity.reward eta j)
        (GeneratorIdentity.reward eta r) (GeneratorIdentity.reward eta r)
        (GeneratorIdentity.reward eta r) ω - cost * 2 := by
    funext ω
    simp only [mirrorNetReward, hempty, mem_empty_iff_false, ite_false]
  rw [he]
  simpa only [hT.2] using hm

/-- The branch reward is the actual held-policy running integral minus the
literal counted interventions at the completed cycle, including its last entry. -/
theorem nonmirrorNetReward_eq_policy (eta cost r i j gamma a beta : ℝ)
    (hgx : gamma < x) (hax : a < x) (hxbeta : x < beta) {ω : Ω} {t : ℝ≥0}
    (ht : CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a ω = (t : WithTop ℝ≥0)) :
    nonmirrorNetReward (S).process eta cost r i j gamma a x beta ω =
      (∫ s, GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j
        (FourThresholdPolicy.process (S).process gamma a x beta (fun _ => 1) s ω))
        ((S).process s ω) ∂timeMeasure_T t) - cost *
          (SwitchingCount.count (FourThresholdPolicy.times (S).process gamma a x beta (fun _ => 1)) t ω : ℝ) := by
  let H : Fin 3 → ℝ → ℝ := fun k => GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k)
  have hHi (k : Fin 3) : Integrable (fun s => H k ((S).process s ω)) (timeMeasure_T t) := by
    change Integrable (fun s => eta * _ - _ ^ 2 * (S).process s ω / 2) _
    exact (integrable_const _).sub (((CIRStoppingOccupation.path_integrable S t ω).const_mul _).div_const 2)
  have he := BranchedCyclePolicyReward.selected_eq_reward gamma a x beta hgx hax hxbeta (S).continuous H ht hHi
  have hc := (BranchedCyclePolicyPath.return_count gamma a x beta hgx hax hxbeta (S).continuous ht).2.2
  rw [CIRCycleOccupation.atStop_eq_integral, ht, WithTop.untopD_coe] at he
  change nonmirrorNetReward (S).process eta cost r i j gamma a x beta ω =
    (∫ s, H (FourThresholdPolicy.process (S).process gamma a x beta (fun _ => 1) s ω)
      ((S).process s ω) ∂timeMeasure_T t) - _
  rw [he, hc]
  simp only [nonmirrorNetReward, H, ControlMenuMonotonicity.tripleLevels, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, BranchedCyclePolicyPath.cycleIndex]
  split_ifs <;> norm_num

/-- The opposite-entry policy has the same original-state interpretation,
with three charges on the lower branch and two on the upper branch. -/
theorem mirrorNetReward_eq_policy (eta cost r i j gamma b beta : ℝ)
    (hgx : gamma < x) (hxb : x < b) (hxbeta : x < beta) {ω : Ω} {t : ℝ≥0}
    (ht : CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x ω = (t : WithTop ℝ≥0)) :
    mirrorNetReward (S).process eta cost r i j gamma b x beta ω =
      (∫ s, GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j
        (BranchedMirrorPolicyPath.process (S).process gamma x b beta s ω))
        ((S).process s ω) ∂timeMeasure_T t) - cost *
          (SwitchingCount.count (RelaxedFourThresholdCyclePath.mirrorTimes (S).process gamma x b beta) t ω : ℝ) := by
  let H : Fin 3 → ℝ → ℝ := fun k => GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k)
  have hHi (k : Fin 3) : Integrable (fun s => H k ((S).process s ω)) (timeMeasure_T t) := by
    change Integrable (fun s => eta * _ - _ ^ 2 * (S).process s ω / 2) _
    exact (integrable_const _).sub (((CIRStoppingOccupation.path_integrable S t ω).const_mul _).div_const 2)
  have he := BranchedMirrorPolicyReward.selected_eq_reward gamma x b beta hgx hxb hxbeta (S).continuous H ht hHi
  have hc := (BranchedMirrorPolicyPath.return_count gamma x b beta hgx hxb hxbeta (S).continuous ht).2.2
  rw [CIRCycleOccupation.atStop_eq_integral, ht, WithTop.untopD_coe] at he
  change mirrorNetReward (S).process eta cost r i j gamma b x beta ω =
    (∫ s, H (BranchedMirrorPolicyPath.process (S).process gamma x b beta s ω)
      ((S).process s ω) ∂timeMeasure_T t) - _
  rw [he, hc]
  simp only [mirrorNetReward, H, ControlMenuMonotonicity.tripleLevels, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, BranchedMirrorPolicyPath.cycleIndex]
  split_ifs <;> norm_num

/-- The literal S4 identity E[Y]=g E[T]+delta, for both positive and entrance
lower contacts. Analytic continuation and contact conditions are the only bias
inputs; actual reward and duration integrability are conclusions. -/
theorem nonmirror_expected_reward {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (nonmirrorNetReward (S).process eta cost r i j gamma a x beta) μ ∧
    Integrable (StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a)) μ ∧
    (∫ ω, nonmirrorNetReward (S).process eta cost r i j gamma a x beta ω ∂μ) =
      g * (∫ ω, StoppingTimeFiniteMean.realTime
        (CIRBranchedCycleTimes.returnTime (S).process gamma x beta x a) ω ∂μ) +
        (middle x - ActivePairBias.upperBias F eta r j g b x - cost) := by
  rcases hg.eq_or_lt with he | hp
  · have he' : gamma = 0 := he.symm
    subst gamma
    have hm := entrance_nonmirror_mean hBF hcont hnull F x hF hx hb R hax hxb hxbeta
      (fun y hy hyb => hmiddle y hy hy hyb) hbeta
    have hT := CIRBranchedEntranceCycle.nonmirror_mean hBF hcont hnull F x beta hF hx hxbeta a hb.lower_pos hax
    exact ⟨hm.1, hT.1, hm.2.trans (by rw [hT.2])⟩
  · have hm := nonmirror_mean hBF hcont hnull F x hF hx hb R hp hgx hax hxb hxbeta hmiddle (hgamma hp) hbeta
    have hT := CIRBranchedCycleMeans.nonmirror_mean hBF hcont hnull F gamma x beta hF hp hgx hxbeta a hb.lower_pos hax
    exact ⟨hm.1, hT.1, hm.2.trans (by rw [hT.2])⟩

/-- The same actual cycle identity for the opposite entry, without an ordering
between the upper middle contact beta and the outer switch b. -/
theorem mirror_expected_reward {eta cost r i j g a b gamma beta : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgx : gamma < x) (hax : a < x) (hxb : x < b) (hxbeta : x < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    Integrable (mirrorNetReward (S).process eta cost r i j gamma b x beta) μ ∧
    Integrable (StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x)) μ ∧
    (∫ ω, mirrorNetReward (S).process eta cost r i j gamma b x beta ω ∂μ) =
      g * (∫ ω, StoppingTimeFiniteMean.realTime
        (CIRBranchedCycleTimes.returnTime (S).process gamma x beta b x) ω ∂μ) +
        (middle x - ActivePairBias.lowerBias F eta cost r j g a x - cost) := by
  rcases hg.eq_or_lt with he | hp
  · have he' : gamma = 0 := he.symm
    subst gamma
    have hm := entrance_mirror_mean hBF hcont hnull F x hF hx hb R hax hxb hxbeta
      (fun y hy hyb => hmiddle y hy hy hyb) hbeta
    have hT := CIRBranchedEntranceCycle.mirror_mean hBF hcont hnull F x beta hF hx hxbeta b
    exact ⟨hm.1, hT.1, hm.2.trans (by rw [hT.2])⟩
  · have hm := mirror_mean hBF hcont hnull F x hF hx hb R hp hgx hax hxb hxbeta hmiddle (hgamma hp) hbeta
    have hT := CIRBranchedCycleMeans.mirror_mean hBF hcont hnull F gamma x beta hF hp hgx hxbeta b hxb
    exact ⟨hm.1, hT.1, hm.2.trans (by rw [hT.2])⟩

end ItoPort.CanonicalCycleReward
