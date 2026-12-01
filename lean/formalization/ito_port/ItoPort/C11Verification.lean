import ItoPort.C11CIRBiasIto
import ItoPort.OneSidedFubini
import ItoPort.StochasticVerificationLimit
import ItoPort.FiniteSwitchingIto
import ItoPort.ActualCIRControl

/-! # Verification for the paper's full positive-domain C¹,¹ class

Only C¹ regularity, locally Lipschitz first derivatives, globally bounded
slopes, the Lebesgue-a.e. generator upper inequality, and the switching strip
are analytic inputs. Actual CIR occupation removes arbitrary null state sets.
The generalized Itô formula and one-sided Fubini derive generator L¹; no global
absolute generator bound or finite exceptional set is assumed. A measurable
zero extension is used internally, without imposing assumptions on values at
nonpositive states, which the actual CIR process never visits.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.C11Verification
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

/-- An internal extension, irrelevant to all actual positive CIR states. -/
def positiveVersion (f : ℝ → ℝ) (y : ℝ) : ℝ := if 0 < y then f y else 0

theorem positiveVersion_eq {f : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    positiveVersion f y = f y := ite_eq_left hy

theorem positiveVersion_eventuallyEq (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    positiveVersion f =ᶠ[𝓝 y] f := by
  filter_upwards [show ∀ᶠ z in 𝓝 y, 0 < z from isOpen_Ioi.mem_nhds hy] with z hz
  exact positiveVersion_eq hz

theorem positiveVersion_deriv (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (positiveVersion f) y = deriv f y := (positiveVersion_eventuallyEq f hy).deriv_eq

theorem positiveVersion_generator (F : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    Switching.GeneratorIdentity.generator F (positiveVersion f) y =
      Switching.GeneratorIdentity.generator F f y := by
  unfold Switching.GeneratorIdentity.generator
  rw [(positiveVersion_eventuallyEq f hy).deriv_eq,
    (positiveVersion_eventuallyEq f hy).deriv.deriv_eq]

theorem positiveVersion_measurable {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable (positiveVersion f) :=
  hf.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

theorem positiveVersion_first {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    ContDiffOn ℝ 1 (positiveVersion f) (Ioi 0) :=
  hf.congr (fun _ hy => positiveVersion_eq hy)

theorem positiveVersion_localLip {f : ℝ → ℝ}
    (hf : LocallyLipschitzOn (Ioi 0) (deriv f)) :
    LocallyLipschitzOn (Ioi 0) (deriv (positiveVersion f)) := by
  intro y hy
  obtain ⟨K, s, hs, hK⟩ := hf hy
  refine ⟨K, s ∩ Ioi 0, inter_mem hs self_mem_nhdsWithin, ?_⟩
  intro a ha b hb
  rw [positiveVersion_deriv f ha.2, positiveVersion_deriv f hb.2]
  exact hK ha.1 hb.1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ)
  (hf : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi 0))
  (hlip : ∀ i, LocallyLipschitzOn (Ioi 0) (deriv (u i)))
  (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K)
  (level fee : Fin (n + 1) → ℝ) (eta g : ℝ)
  (hgen : ∀ i, ∀ᵐ y ∂volume.restrict (Ioi 0),
    Switching.GeneratorIdentity.generator F (u i) y +
      Switching.OccupationPremium.reward level fee id eta i y ≤ g)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "L" => fun i => Switching.GeneratorIdentity.generator F (u i)

include hgen in
/-- All mode inequalities transfer from Lebesgue-a.e. positive states to
actual time/sample product measure, with no density assumption. -/
theorem generator_upper_prod (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (X z.1 z.2) + Switching.OccupationPremium.reward level fee id eta i (X z.1 z.2) ≤ g := by
  apply ae_all_iff.mpr
  intro i
  have hp := (ae_restrict_iff' measurableSet_Ioi).mp (hgen i)
  filter_upwards [CIRNullOccupation.ae_property hBF.toIsPreBrownianReal hBmeas hBcont
    F x hF hx T hp] with z hz
  exact hz ((S).positive z.1 z.2)

include hf hlip hslope hgen in
/-- Generator L¹ is a consequence of one-sided control and actual Itô,
not an extra global second-derivative assumption. -/
theorem generator_integrable_prod (T : ℝ≥0) (i : Fin (n + 1)) :
    Integrable (fun z : ℝ≥0 × Ω => L i (X z.1 z.2)) ((timeMeasure_T T).prod μ) := by
  obtain ⟨K, hK, hb⟩ := hslope i
  apply OneSidedFubini.integrable_prod_of_integrable_upper_bound
    ((C11CIRBiasIto.generator_measurable F (u i)).comp (S).measurable).aestronglyMeasurable
    (ae_of_all _ (fun ω => C11CIRBiasIto.generator_path_integrable hBF.toIsPreBrownianReal
      hBmeas hBcont F x hF hx (hf i) (hlip i) T ω))
    (g := fun z => g - Switching.OccupationPremium.reward level fee id eta i (X z.1 z.2))
  · exact (integrable_const g).sub
      ((integrable_const (level i * eta - fee i)).sub
        (((S).integrable_prod T).const_mul (level i ^ 2 / 2)))
  · filter_upwards [generator_upper_prod hBF hBmeas hBcont F x hF hx u level fee eta g hgen T]
      with z hz
    change Switching.GeneratorIdentity.generator F (u i) (X z.1 z.2) ≤
      g - Switching.OccupationPremium.reward level fee id eta i (X z.1 z.2)
    linarith [hz i]
  · exact C11CIRBiasIto.generator_integral_integrable hBF.toIsPreBrownianReal hBmeas hBcont
      F x hF hx (hf i) (hlip i) hK hb T

include hf hlip hslope hnull in
/-- Actual continuous martingale formulas are common across every mode and
time in the horizon, so later stopping-time evaluations are legitimate. -/
theorem exists_modewise_formula (T : ℝ≥0) :
    ∃ M : Fin (n + 1) → ℝ≥0 → Ω → ℝ,
      (∀ i ω, Continuous fun t => M i t ω) ∧ (∀ i, Martingale (M i) 𝓕 μ) ∧
      (∀ᵐ ω ∂μ, ∀ i t, t ≤ T → u i (X t ω) = u i (X 0 ω) +
        (∫ s, L i (X s ω) ∂timeMeasure_T t) + M i t ω) := by
  have he (i : Fin (n + 1)) : ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t => M t ω) ∧ Martingale M 𝓕 μ ∧
      (∀ᵐ ω ∂μ, ∀ t, t ≤ T → u i (X t ω) = u i x +
        (∫ s, L i (X s ω) ∂timeMeasure_T t) + M t ω) := by
    obtain ⟨K, hK, hb⟩ := hslope i
    obtain ⟨M, hMc, hMm, _, _, hMe⟩ :=
      C11CIRBiasIto.exists_filtered_formula hBF.toIsPreBrownianReal hBmeas hBcont
        F x hF hx (hf i) (hlip i) hK hb T hBF hnull
    exact ⟨M, hMc, hMm, hMe⟩
  choose M hMc hMm hMeq using he
  refine ⟨M, hMc, hMm, ?_⟩
  filter_upwards [ae_all_iff.mpr hMeq] with ω hω i t ht
  simpa only [CIRUnclippedPath.process_zero] using hω i t ht

include hf hlip hslope hgen hnull in
/-- Finite-index switching identities, including all time-zero and
simultaneous interventions, follow from the actual modewise formulas. -/
theorem finiteIdentity {initial : Fin (n + 1)}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels X u L := by
  have hLP := generator_integrable_prod hBF hBmeas hBcont F x hF hx u hf hlip hslope level fee eta g hgen
  have hid (T : ℝ≥0) (m : ℕ) :
      Integrable (SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T) μ ∧
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω) (X T ω) ∂μ) -
        (∫ ω, u (p.labels 0 ω) (X 0 ω) ∂μ) =
        (∫ ω, CalibratedSwitchingLimit.timeIntegral L
          (SwitchingLabel.truncatedProcess p.times p.labels m) X T ω ∂μ) +
        ∫ ω, SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T ω ∂μ := by
    obtain ⟨M, hMc, hMm, hformula⟩ :=
      exists_modewise_formula hBF hBmeas hBcont hnull F x hF hx u hf hlip hslope T
    have hinit (i : Fin (n + 1)) : Integrable (fun ω => u i (X 0 ω)) μ := by
      simpa only [CIRUnclippedPath.process_zero] using (integrable_const (u i x) :
        Integrable (fun _ : Ω => u i x) μ)
    exact FiniteSwitchingIto.expected_identity p.times p.labels p.stopping p.initial_measurable
      p.label_measurable (p.ordered.and p.no_accumulation) X u L
      M hMm hMc T hinit (hLP T) hformula m
  exact {
    rate_integrable := fun T m => FiniteSwitchingIto.truncated_rate_integrable
      p.times p.labels p.stopping p.initial_measurable p.label_measurable
      (p.ordered.and p.no_accumulation) X L T (hLP T) m
    jump_integrable := fun T m => (hid T m).1
    identity := fun T m => (hid T m).2
  }

include hf hlip hslope hgen hnull in
/-- Measurable-extension adapter. The public positive-domain theorem below
constructs this measurability rather than adding it to the paper assumptions. -/
theorem value_le_of_measurable (hu : ∀ i, Measurable (u i)) {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) (initial : Fin (n + 1)) :
    CIRSwitchingControl.value S level fee eta cost hc.le 𝓕 initial ≤ (g : EReal) := by
  exact StochasticVerificationLimit.value_le_of_bounded_slopes S level fee eta cost hc
    u L hu
    (fun i y hy => ((hf i y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    hslope (finiteIdentity hBF hBmeas hBcont hnull F x hF hx u hf hlip hslope level fee eta g hgen)
    (generator_upper_prod hBF hBmeas hBcont F x hF hx u level fee eta g hgen) hstrip

include hf hlip hslope hgen hnull in
/-- The full general C¹,¹ verification inequality for every admissible
policy, including policies with infinite expected switching counts. The
only bias assumptions are those on the positive state domain. -/
theorem value_le {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) (initial : Fin (n + 1)) :
    CIRSwitchingControl.value S level fee eta cost hc.le 𝓕 initial ≤ (g : EReal) := by
  let v := fun i => positiveVersion (u i)
  have hvf i := positiveVersion_first (hf i)
  have hvl i := positiveVersion_localLip (hlip i)
  have hvs i : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (v i) y| ≤ K := by
    obtain ⟨K, hK, hb⟩ := hslope i
    exact ⟨K, hK, fun y hy => by simpa only [v, positiveVersion_deriv _ hy] using hb y hy⟩
  have hvg i : ∀ᵐ y ∂volume.restrict (Ioi 0),
      Switching.GeneratorIdentity.generator F (v i) y +
        Switching.OccupationPremium.reward level fee id eta i y ≤ g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hgen i] with y hy hg
    simpa only [v, positiveVersion_generator F (u i) hy] using hg
  apply value_le_of_measurable hBF hBmeas hBcont hnull F x hF hx v hvf hvl hvs
    level fee eta g hvg (fun i => positiveVersion_measurable (hf i).continuousOn) hc
    (fun i j y hy => ?_) initial
  simpa only [v, positiveVersion_eq hy] using hstrip i j y hy

include hf hlip hslope hgen hnull in
/-- Each policy in the full original admissible class obeys the same bound. -/
theorem gain_le {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) {initial : Fin (n + 1)}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p ≤ (g : EReal) :=
  (CIRSwitchingControl.gain_le_value S level fee eta cost hc.le p).trans
    (value_le hBF hBmeas hBcont hnull F x hF hx u hf hlip hslope level fee eta g hgen hc hstrip initial)

include hf hlip hslope hgen hnull in
/-- Public almost-everywhere continuous Brownian-driver version on the same
supplied filtration. The canonical repaired driver constructs the actual CIR;
its regularity, occupation, moments and stochastic formula are conclusions. -/
theorem actual_value_le
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) (initial : Fin (n + 1)) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      level fee eta cost hc.le 𝓕 initial ≤ (g : EReal) :=
  value_le (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx u hf hlip hslope level fee eta g hgen hc hstrip initial

end ItoPort.C11Verification
