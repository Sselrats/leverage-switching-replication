import ItoPort.CIRFeller
import ItoPort.CIRMarkovApproximation
import ItoPort.FilteredBrownianFuture
import ItoPort.ActualCIRControl
import Mathlib.Probability.ConditionalExpectation

/-! # Actual conditional CIR Markov identity

The initial state at a deterministic restart is approximated by an explicit
countable positive grid. For each fixed grid value the canonical path is a
measurable function of the actual Brownian future. Its conditional expectation
is computed from proved future independence. Lamperti contraction and bounded
conditional-expectation convergence then identify the random-initial limit.
No jointly measurable solution map in the initial state, random-initial SDE,
or desired Markov identity is assumed.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRMarkov
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "W" => FilteredBrownianFuture.future (B := B)

/-- The original actual process, viewed in its positive state space. -/
def state (t : ℝ≥0) (ω : Ω) : CIRFeller.State :=
  ⟨(S).process t ω, (S).positive t ω⟩

theorem state_measurable (t : ℝ≥0) : Measurable (state hB hBm hBc F x hF hx t) :=
  ((S).measurable.comp (measurable_const.prodMk measurable_id)).subtype_mk

theorem state_measurable_filtered (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (t : ℝ≥0) :
    Measurable[𝓕 t] (state hB hBm hBc F x hF hx t) :=
  ((CIRConstructedProcess.adapted_to_filtered hB hBm hBc hnull F x hF hx t).measurable).subtype_mk

/-- Actual shifted paths and each fixed canonical positive-state path obey
one pathwise square-root contraction. -/
theorem shifted_sqrt_contraction (s : ℝ≥0) (a : CIRFeller.State) :
    ∀ᵐ ω ∂μ, ∀ t,
      |Real.sqrt ((S).process (s + t) ω) -
        Real.sqrt (CIRFeller.state F hF t a (fun r => W s r ω) : ℝ)| ≤
        |Real.sqrt ((S).process s ω) - Real.sqrt (a : ℝ)| := by
  have hW := FilteredBrownianFuture.future_hasLaw hB s
  have hWcont : ∀ ω, Continuous (fun t => W s t ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  filter_upwards [CIRLampertiFunctional.shifted_formula hB.toIsPreBrownianReal hBm hBc
      F x hF hx, CIRLampertiFunctional.pathMap_formula F a hF a.property hW hWcont]
    with ω hs hp
  have hp' : ∀ t, Real.sqrt (CIRLampertiFunctional.pathMap F a hF a.property
      (fun r => W s r ω) t) = Real.sqrt (a : ℝ) +
      (∫ r, CIRLamperti.drift F (Real.sqrt (CIRLampertiFunctional.pathMap F a hF a.property
        (fun r => W s r ω) r)) ∂timeMeasure_T t) +
      CIRLamperti.noise F * (B (s + t) ω - B s ω) := by
    intro t
    simpa only [FilteredBrownianFuture.future, add_zero, sub_self, sub_zero] using hp t
  exact CIRLamperti.positive_path_contraction (F := F) (by linarith)
    (Real.continuous_sqrt.comp (((S).continuous ω).comp (continuous_const.add continuous_id)))
    (Real.continuous_sqrt.comp
      ((CIRLampertiFunctional.canonical F a hF a.property).continuous (fun r => W s r ω)))
    (fun t => Real.sqrt_pos.mpr ((S).positive (s + t) ω))
    (fun t => Real.sqrt_pos.mpr
      ((CIRLampertiFunctional.canonical F a hF a.property).positive t (fun r => W s r ω)))
    (hs s) hp'

/-- Countably selected canonical future states converge to the actual state
at the later time. Only the fixed-initial canonical maps are used. -/
theorem trial_tendsto (s t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => CIRFeller.state F hF t
      (CIRMarkovApproximation.approx n (state hB hBm hBc F x hF hx s ω))
      (fun r => W s r ω)) atTop (𝓝 (state hB hBm hBc F x hF hx (s + t) ω)) := by
  have hc : ∀ᵐ ω ∂μ, ∀ n k : ℕ, ∀ t,
      |Real.sqrt ((S).process (s + t) ω) - Real.sqrt
        (CIRFeller.state F hF t (CIRMarkovApproximation.point n k) (fun r => W s r ω) : ℝ)| ≤
        |Real.sqrt ((S).process s ω) - Real.sqrt (CIRMarkovApproximation.point n k : ℝ)| :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
      shifted_sqrt_contraction hB hBm hBc F x hF hx s (CIRMarkovApproximation.point n k)
  filter_upwards [hc] with ω hc
  let q := fun n => CIRMarkovApproximation.approx n (state hB hBm hBc F x hF hx s ω)
  let V := fun n => CIRFeller.state F hF t (q n) (fun r => W s r ω)
  have hq : Tendsto q atTop (𝓝 (state hB hBm hBc F x hF hx s ω)) :=
    CIRMarkovApproximation.approx_tendsto _
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_subtype_rng.mp hq)
  have hδ : Tendsto (fun n => |Real.sqrt ((S).process s ω) - Real.sqrt (q n : ℝ)|)
      atTop (𝓝 0) := by
    simpa only [state, sub_self, abs_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := Real.sqrt ((S).process s ω))).sub hroot).abs
  have hdiff : Tendsto (fun n => Real.sqrt (V n : ℝ) - Real.sqrt ((S).process (s+t) ω))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hδ
    simpa only [Real.norm_eq_abs, abs_sub_comm, V, q, CIRMarkovApproximation.approx]
      using hc n (CIRMarkovApproximation.index n (state hB hBm hBc F x hF hx s ω)) t
  have hr : Tendsto (fun n => Real.sqrt (V n : ℝ)) atTop
      (𝓝 (Real.sqrt ((S).process (s+t) ω))) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (Real.sqrt ((S).process (s+t) ω))
  have hp := hr.pow 2
  have he : (fun n => (Real.sqrt (V n : ℝ))^2) = fun n => (V n : ℝ) :=
    funext fun n => Real.sq_sqrt (V n).property.le
  rw [he, Real.sq_sqrt ((S).positive (s+t) ω).le] at hp
  exact tendsto_subtype_rng.mpr hp


/-- The genuine conditional Markov identity in the supplied filtration.
The random state is treated by countable positive approximation, rather than
by postulating a jointly measurable solution operator. -/
theorem condExp_state (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (s t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    μ[fun ω => f (state hB hBm hBc F x hF hx (s+t) ω) | 𝓕 s] =ᵐ[μ]
      fun ω => CIRFeller.transition F hF t f (state hB hBm hBc F x hF hx s ω) := by
  let Xs := state hB hBm hBc F x hF hx s
  let future := fun ω r => W s r ω
  let test := fun n k ω => f (CIRFeller.state F hF t
    (CIRMarkovApproximation.point n k) (future ω))
  let select := fun n ω => test n (CIRMarkovApproximation.index n (Xs ω)) ω
  let means := fun n ω => CIRFeller.transition F hF t f
    (CIRMarkovApproximation.approx n (Xs ω))
  have hXm : Measurable[𝓕 s] Xs := state_measurable_filtered hB hBm hBc F x hF hx hnull s
  have hWm : Measurable future := Measurable.of_eval (fun r =>
    FilteredBrownianFuture.future_measurable hB s r)
  have hW := FilteredBrownianFuture.future_hasLaw hB s
  have htm (n k : ℕ) : Measurable (test n k) :=
    f.continuous.measurable.comp ((CIRFeller.state_measurable F hF t _).comp hWm)
  have hti (n k : ℕ) : Integrable (test n k) μ := by
    apply (integrable_const ‖f‖).mono' (htm n k).aestronglyMeasurable
    exact ae_of_all _ fun ω => f.norm_coe_le_norm _
  have hsm (n : ℕ) : Measurable (select n) := by
    have hp : Measurable (fun p : ℕ × Ω => test n p.1 p.2) :=
      measurable_from_prod_countable_right (htm n)
    have hXm' : Measurable Xs := hXm.mono (𝓕.le s) le_rfl
    have hI : Measurable (fun ω => CIRMarkovApproximation.index n (Xs ω)) :=
      (CIRMarkovApproximation.index_measurable n).comp hXm'
    have hpI : Measurable (fun ω => (CIRMarkovApproximation.index n (Xs ω), ω)) :=
      hI.prodMk measurable_id
    change Measurable ((fun p : ℕ × Ω => test n p.1 p.2) ∘
      (fun ω => (CIRMarkovApproximation.index n (Xs ω), ω)))
    exact hp.comp hpI
  have hsi (n : ℕ) : Integrable (select n) μ := by
    apply (integrable_const ‖f‖).mono' (hsm n).aestronglyMeasurable
    exact ae_of_all _ fun ω => f.norm_coe_le_norm _
  have hfixed (n k : ℕ) : μ[test n k | 𝓕 s] =ᵐ[μ]
      fun _ => CIRFeller.transition F hF t f (CIRMarkovApproximation.point n k) := by
    have hcm : Measurable[MeasurableSpace.comap future inferInstance] (test n k) :=
      (f.continuous.measurable.comp (CIRFeller.state_measurable F hF t _)).comp
        (comap_measurable future)
    have hc := condExp_indep_eq hWm.comap_le (𝓕.le s) hcm.stronglyMeasurable
      (FilteredBrownianFuture.indep_future hB s).symm
    have hi : (∫ ω, test n k ω ∂μ) =
        CIRFeller.transition F hF t f (CIRMarkovApproximation.point n k) :=
      hW.integral_comp (f.continuous.measurable.comp
        (CIRFeller.state_measurable F hF t _)).aestronglyMeasurable
    simpa only [hi] using hc
  have hce (n : ℕ) : μ[select n | 𝓕 s] =ᵐ[μ] means n :=
    CIRMarkovApproximation.condExp_select
      ((CIRMarkovApproximation.index_measurable n).comp hXm) (hti n) (hsi n) (hfixed n)
  apply CIRMarkovApproximation.condExp_eq_of_bounded_limits (𝓕.le s)
    (f := select) (g := means) (K := ‖f‖)
  · exact fun n => (hsm n).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _
  · filter_upwards [trial_tendsto hB hBm hBc F x hF hx s t] with ω hω
    exact f.continuous.continuousAt.tendsto.comp hω
  · exact hce
  · exact ae_of_all _ fun ω =>
      (CIRFeller.transition F hF t f).continuous.continuousAt.tendsto.comp
        (CIRMarkovApproximation.approx_tendsto (Xs ω))

/-- The unconditional expectation identity, convenient for occupation and
Cesàro consumers. -/
theorem integral_state (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (s t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, f (state hB hBm hBc F x hF hx (s+t) ω) ∂μ) =
      ∫ ω, CIRFeller.transition F hF t f (state hB hBm hBc F x hF hx s ω) ∂μ := by
  calc
    _ = ∫ ω, μ[fun ω => f (state hB hBm hBc F x hF hx (s+t) ω) | 𝓕 s] ω ∂μ :=
      (integral_condExp (𝓕.le s)).symm
    _ = _ := integral_congr_ae (condExp_state hB hBm hBc F x hF hx hnull s t f)

/-- Public almost-everywhere-continuous Brownian driver version, preserving
the original supplied filtration and the original constructed state. -/
theorem actual_condExp (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (s t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    let A := ActualCIRControl.solution hB hcont hnull F x hF hx
    μ[fun ω => f ⟨A.process (s+t) ω, A.positive (s+t) ω⟩ | 𝓕 s] =ᵐ[μ]
      fun ω => CIRFeller.transition F hF t f ⟨A.process s ω, A.positive s ω⟩ := by
  exact condExp_state (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    F x hF hx hnull s t f

theorem actual_integral (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (s t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    let A := ActualCIRControl.solution hB hcont hnull F x hF hx
    (∫ ω, f ⟨A.process (s+t) ω, A.positive (s+t) ω⟩ ∂μ) =
      ∫ ω, CIRFeller.transition F hF t f ⟨A.process s ω, A.positive s ω⟩ ∂μ := by
  exact integral_state (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    F x hF hx hnull s t f

end ItoPort.CIRMarkov
