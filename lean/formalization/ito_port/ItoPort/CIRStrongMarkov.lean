import ItoPort.CIRMarkov
import ItoPort.BrownianStoppingRestartAE

/-!
Actual conditional strong Markov identity at every almost-surely finite stopping
 time of the supplied Brownian filtration. The current state is random. Positive
 countable approximation, actual Brownian future independence, Lamperti
 contraction and conditional L1 convergence supply the result.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRStrongMarkov
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ)
  (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "τf" => BrownianStoppingRestartAE.finiteTime τ
local notation "W" => BrownianStoppingRestartAE.future (B := B) τ

def stoppedState (ω : Ω) : CIRFeller.State :=
  ⟨(S).process (τf ω) ω, (S).positive (τf ω) ω⟩

def stateAfter (t : ℝ≥0) (ω : Ω) : CIRFeller.State :=
  ⟨(S).process (τf ω + t) ω, (S).positive (τf ω + t) ω⟩

include hτ hfinite hnull in
theorem stoppedState_measurable :
    Measurable[hτ.measurableSpace] (stoppedState hB hBm hBc F x hF hx τ) := by
  have hf := BrownianStoppingRestartAE.finiteTime_isStoppingTime hτ hfinite hnull
  have ha := CIRConstructedProcess.adapted_to_filtered hB hBm hBc hnull F x hF hx
  have hm := measurable_stoppedValue (ha.isStronglyProgressive_of_continuous (S).continuous) hf
  have hm' : Measurable[hτ.measurableSpace] (fun ω => (S).process (τf ω) ω) := by
    exact hm.mono (hf.measurableSpace_mono hτ (fun ω => WithTop.coe_untopD_le (τ ω) 0)) le_rfl
  exact hm'.subtype_mk

omit [IsProbabilityMeasure μ] in
include hτ hBm hBc in
theorem future_measurable (t : ℝ≥0) : Measurable (W t) := by
  have hm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hc := measurable_uncurry_of_continuous_of_measurable hBc hBm
  exact (hc.comp (((hm.untopD 0).add_const t).prodMk measurable_id)).sub
    (hc.comp ((hm.untopD 0).prodMk measurable_id))

include hτ hfinite hnull

/-- Actual shifted paths and each fixed canonical positive-state path obey
one pathwise square-root contraction. -/
theorem shifted_sqrt_contraction (a : CIRFeller.State) :
    ∀ᵐ ω ∂μ, ∀ t,
      |Real.sqrt ((S).process (τf ω + t) ω) -
        Real.sqrt (CIRFeller.state F hF t a (fun r => W r ω) : ℝ)| ≤
        |Real.sqrt ((S).process (τf ω) ω) - Real.sqrt (a : ℝ)| := by
  have hW := BrownianStoppingRestartAE.future_hasLaw hB (ae_of_all _ hBc) hnull hτ hfinite
  have hWcont : ∀ ω, Continuous (fun t => W t ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  filter_upwards [CIRLampertiFunctional.shifted_formula hB.toIsPreBrownianReal hBm hBc
      F x hF hx, CIRLampertiFunctional.pathMap_formula F a hF a.property hW hWcont]
    with ω hs hp
  have hp' : ∀ t, Real.sqrt (CIRLampertiFunctional.pathMap F a hF a.property
      (fun r => W r ω) t) = Real.sqrt (a : ℝ) +
      (∫ r, CIRLamperti.drift F (Real.sqrt (CIRLampertiFunctional.pathMap F a hF a.property
        (fun r => W r ω) r)) ∂timeMeasure_T t) +
      CIRLamperti.noise F * (B (τf ω + t) ω - B (τf ω) ω) := by
    intro t
    simpa only [BrownianStoppingRestartAE.future, add_zero, sub_self, sub_zero] using hp t
  exact CIRLamperti.positive_path_contraction (F := F) (by linarith)
    (Real.continuous_sqrt.comp (((S).continuous ω).comp (continuous_const.add continuous_id)))
    (Real.continuous_sqrt.comp
      ((CIRLampertiFunctional.canonical F a hF a.property).continuous (fun r => W r ω)))
    (fun t => Real.sqrt_pos.mpr ((S).positive (τf ω + t) ω))
    (fun t => Real.sqrt_pos.mpr
      ((CIRLampertiFunctional.canonical F a hF a.property).positive t (fun r => W r ω)))
    (hs (τf ω)) hp'

/-- Countably selected canonical future states converge to the actual state
at the later time. Only the fixed-initial canonical maps are used. -/
theorem trial_tendsto (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => CIRFeller.state F hF t
      (CIRMarkovApproximation.approx n (stoppedState hB hBm hBc F x hF hx τ ω))
      (fun r => W r ω)) atTop (𝓝 (stateAfter hB hBm hBc F x hF hx τ t ω)) := by
  have hc : ∀ᵐ ω ∂μ, ∀ n k : ℕ, ∀ t,
      |Real.sqrt ((S).process (τf ω + t) ω) - Real.sqrt
        (CIRFeller.state F hF t (CIRMarkovApproximation.point n k) (fun r => W r ω) : ℝ)| ≤
        |Real.sqrt ((S).process (τf ω) ω) - Real.sqrt (CIRMarkovApproximation.point n k : ℝ)| :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
      shifted_sqrt_contraction hB hBm hBc F x hF hx τ hτ hfinite hnull (CIRMarkovApproximation.point n k)
  filter_upwards [hc] with ω hc
  let q := fun n => CIRMarkovApproximation.approx n (stoppedState hB hBm hBc F x hF hx τ ω)
  let V := fun n => CIRFeller.state F hF t (q n) (fun r => W r ω)
  have hq : Tendsto q atTop (𝓝 (stoppedState hB hBm hBc F x hF hx τ ω)) :=
    CIRMarkovApproximation.approx_tendsto _
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_subtype_rng.mp hq)
  have hδ : Tendsto (fun n => |Real.sqrt ((S).process (τf ω) ω) - Real.sqrt (q n : ℝ)|)
      atTop (𝓝 0) := by
    simpa only [stoppedState, sub_self, abs_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := Real.sqrt ((S).process (τf ω) ω))).sub hroot).abs
  have hdiff : Tendsto (fun n => Real.sqrt (V n : ℝ) - Real.sqrt ((S).process (τf ω + t) ω))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hδ
    simpa only [Real.norm_eq_abs, abs_sub_comm, V, q, CIRMarkovApproximation.approx]
      using hc n (CIRMarkovApproximation.index n (stoppedState hB hBm hBc F x hF hx τ ω)) t
  have hr : Tendsto (fun n => Real.sqrt (V n : ℝ)) atTop
      (𝓝 (Real.sqrt ((S).process (τf ω + t) ω))) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (Real.sqrt ((S).process (τf ω + t) ω))
  have hp := hr.pow 2
  have he : (fun n => (Real.sqrt (V n : ℝ))^2) = fun n => (V n : ℝ) :=
    funext fun n => Real.sq_sqrt (V n).property.le
  rw [he, Real.sq_sqrt ((S).positive (τf ω + t) ω).le] at hp
  exact tendsto_subtype_rng.mpr hp


/-- The genuine conditional Markov identity in the supplied filtration.
The random state is treated by countable positive approximation, rather than
by postulating a jointly measurable solution operator. -/
theorem condExp_state (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    μ[fun ω => f (stateAfter hB hBm hBc F x hF hx τ t ω) | hτ.measurableSpace] =ᵐ[μ]
      fun ω => CIRFeller.transition F hF t f (stoppedState hB hBm hBc F x hF hx τ ω) := by
  let Xs := stoppedState hB hBm hBc F x hF hx τ
  let future := fun ω r => W r ω
  let test := fun n k ω => f (CIRFeller.state F hF t
    (CIRMarkovApproximation.point n k) (future ω))
  let select := fun n ω => test n (CIRMarkovApproximation.index n (Xs ω)) ω
  let means := fun n ω => CIRFeller.transition F hF t f
    (CIRMarkovApproximation.approx n (Xs ω))
  have hXm : Measurable[hτ.measurableSpace] Xs := stoppedState_measurable hB hBm hBc F x hF hx τ hτ hfinite hnull
  have hWm : Measurable future := Measurable.of_eval (fun r =>
    future_measurable hBm hBc τ hτ r)
  have hW := BrownianStoppingRestartAE.future_hasLaw hB (ae_of_all _ hBc) hnull hτ hfinite
  have htm (n k : ℕ) : Measurable (test n k) :=
    f.continuous.measurable.comp ((CIRFeller.state_measurable F hF t _).comp hWm)
  have hti (n k : ℕ) : Integrable (test n k) μ := by
    apply (integrable_const ‖f‖).mono' (htm n k).aestronglyMeasurable
    exact ae_of_all _ fun ω => f.norm_coe_le_norm _
  have hsm (n : ℕ) : Measurable (select n) := by
    have hp : Measurable (fun p : ℕ × Ω => test n p.1 p.2) :=
      measurable_from_prod_countable_right (htm n)
    have hXm' : Measurable Xs := hXm.mono hτ.measurableSpace_le le_rfl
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
  have hfixed (n k : ℕ) : μ[test n k | hτ.measurableSpace] =ᵐ[μ]
      fun _ => CIRFeller.transition F hF t f (CIRMarkovApproximation.point n k) := by
    have hcm : Measurable[MeasurableSpace.comap future inferInstance] (test n k) :=
      (f.continuous.measurable.comp (CIRFeller.state_measurable F hF t _)).comp
        (comap_measurable future)
    have hc := condExp_indep_eq hWm.comap_le hτ.measurableSpace_le hcm.stronglyMeasurable
      (BrownianStoppingRestartAE.indep_future hB (ae_of_all _ hBc) hnull hτ hfinite).symm
    have hi : (∫ ω, test n k ω ∂μ) =
        CIRFeller.transition F hF t f (CIRMarkovApproximation.point n k) :=
      hW.integral_comp (f.continuous.measurable.comp
        (CIRFeller.state_measurable F hF t _)).aestronglyMeasurable
    simpa only [hi] using hc
  have hce (n : ℕ) : μ[select n | hτ.measurableSpace] =ᵐ[μ] means n :=
    CIRMarkovApproximation.condExp_select
      ((CIRMarkovApproximation.index_measurable n).comp hXm) (hti n) (hsi n) (hfixed n)
  apply CIRMarkovApproximation.condExp_eq_of_bounded_limits hτ.measurableSpace_le
    (f := select) (g := means) (K := ‖f‖)
  · exact fun n => (hsm n).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _
  · filter_upwards [trial_tendsto hB hBm hBc F x hF hx τ hτ hfinite hnull t] with ω hω
    exact f.continuous.continuousAt.tendsto.comp hω
  · exact hce
  · exact ae_of_all _ fun ω =>
      (CIRFeller.transition F hF t f).continuous.continuousAt.tendsto.comp
        (CIRMarkovApproximation.approx_tendsto (Xs ω))


/-- Original a.e.-continuous Brownian driver, unchanged supplied stopped past. -/
theorem actual_condExp (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    let A := ActualCIRControl.solution hB hcont hnull F x hF hx
    μ[fun ω => f ⟨A.process (τf ω+t) ω, A.positive (τf ω+t) ω⟩ | hτ.measurableSpace] =ᵐ[μ]
      fun ω => CIRFeller.transition F hF t f ⟨A.process (τf ω) ω, A.positive (τf ω) ω⟩ := by
  exact condExp_state (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    F x hF hx τ hτ hfinite hnull t f

end ItoPort.CIRStrongMarkov
