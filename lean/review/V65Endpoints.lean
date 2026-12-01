import ItoPort.ActualMenuSize
import ItoPort.PathCycleMean
import ItoPort.PhysicalCIRControl
import ItoPort.CIRStoppingEnergy
import ItoPort.CIRFilteredStoppedBiasNoise
import ItoPort.IIDDelayedRenewalReward
import ItoPort.CountedOccupationVariation
import ItoPort.InverseGammaDensity
import Switching.CompatibleBiasStrip
import Lean.Util.CollectAxioms

/-! Endpoints for the six mathematical wording changes made in v6.5.
The renewal proof below also tests the sharper displayed expectation of an
absolute error, using domination of every reward increment by its variation. -/

noncomputable section
namespace ManuscriptV65
open MeasureTheory ProbabilityTheory Set Filter ItoPort Switching
open scoped Topology BigOperators

theorem log_cost_from_wealth {wealth loss kappa theta : ℝ}
    (hw : 0 < wealth) (hc : 0 < loss) (hc' : loss < 1)
    (hk : 0 < kappa) (hθ : 0 < theta) :
    Real.log wealth - Real.log (wealth * (1 - loss)) = -Real.log (1 - loss) ∧
      0 < kappa * (-Real.log (1 - loss)) / theta := by
  have hr : 0 < 1 - loss := sub_pos.mpr hc'
  constructor
  · rw [Real.log_mul hw.ne' hr.ne']
    ring
  · exact div_pos (mul_pos hk (neg_pos.mpr (Real.log_neg hr (by linarith)))) hθ

theorem later_edge_start {level : ℕ → ℝ} {N v₁ a : ℕ} {eta : ℝ}
    (order : ∀ i j, i < j → j ≤ N → level i < level j)
    (premium : eta < (level 0 + level 1) / 2)
    (hv : 0 < v₁) (hva : v₁ ≤ a) (ha : a ≤ N) :
    eta < (level 0 + level 1) / 2 ∧ (level 0 + level 1) / 2 < level 1 ∧
      level 1 ≤ level v₁ ∧ level v₁ ≤ level a := by
  have weak {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : level i ≤ level j :=
    hij.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (order i j h hj).le)
  have h1 : 1 ≤ N := by omega
  have h01 := order 0 1 Nat.zero_lt_one h1
  exact ⟨premium, by linarith, weak hv (hva.trans ha), weak hva ha⟩

open CompatibleAreas CompatibleBiasStrip in
theorem calibrated_bias_peaks {F eta cost g k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    IsGreatest (range (d1 F eta g k gamma a beta)) (2 * cost) ∧
    d1 F eta g k gamma a beta u = 2 * cost ∧
    IsGreatest (range (d3 F eta g k gamma a b beta)) (2 * cost) ∧
    d3 F eta g k gamma a b beta zeta = 2 * cost ∧
    IsGreatest (range (fun x => d1 F eta g k gamma a beta x - cost)) cost ∧
    IsGreatest (range (fun x => d3 F eta g k gamma a b beta x - cost)) cost := by
  have peak {f : ℝ → ℝ} {p : ℝ} (hp : f p = 2 * cost)
      (hm : MonotoneOn f (Iic p)) (ha : AntitoneOn f (Ici p)) :
      IsGreatest (range f) (2 * cost) ∧
      IsGreatest (range (fun x => f x - cost)) cost := by
    have upper x : f x ≤ 2 * cost := by
      rw [← hp]
      rcases le_total x p with hx | hx
      · exact hm hx (Set.mem_Iic.mpr le_rfl) hx
      · exact ha (Set.mem_Ici.mpr le_rfl) hx hx
    exact ⟨⟨⟨p, hp⟩, by rintro _ ⟨x, rfl⟩; exact upper x⟩,
      ⟨⟨p, by change f p - cost = cost; rw [hp]; ring⟩, by rintro _ ⟨x, rfl⟩; linarith [upper x]⟩⟩
  have hu := (d1_at_u h).trans h12
  have hz := (d3_at_zeta h).trans h23
  have p := peak hu (d1_monotone_left h) (d1_antitone_right h)
  have q := peak hz (d3_monotone_left h) (d3_antitone_right h)
  exact ⟨p.1, hu, q.1, hz, p.2, q.2⟩

section Renewal
open IIDDelayedRenewalReward DelayedRenewalReward RenewalMarkedSum
variable {Ω : Type*}

/-- Reward earned strictly after entry, with the starting charge assigned
to the segment fixed by the cumulative reward convention. -/
def postReward (X : ℕ → Ω → Mark) (A : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  if T < entry X ω then 0 else A T ω - A (entry X ω) ω

/-- At most one unfinished suffix remains. Its modulus is bounded by
one whole-cycle variation. The increment hypotheses are proved for
counted occupation payoffs by CountedOccupationVariation.bounds. -/
theorem post_remainder {X : ℕ → Ω → Mark} {A U : ℝ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hL : ∀ n, 0 ≤ length X n ω)
    (hf : (RenewalDelayedCount.indices (entry X) (length X) T ω).Finite)
    (hmarks : ∀ n, reward X n ω = A (start X (n+1) ω) ω - A (start X n ω) ω ∧
      variation X n ω = U (start X (n+1) ω) ω - U (start X n ω) ω)
    (hmono : Monotone (fun s => U s ω))
    (hinc : ∀ s t, s ≤ t → |A t ω - A s ω| ≤ U t ω - U s ω) :
    startedSum (start X) (reward X) T ω - postReward X A T ω = 0 ∨
    ∃ n, start X n ω ≤ T ∧
      |startedSum (start X) (reward X) T ω - postReward X A T ω| ≤ variation X n ω := by
  classical
  by_cases hb : T < entry X ω
  · simp [postReward, hb, startedSum_before_entry hL hb]
  have h0 : start X 0 ω = entry X ω := by
    simp [start, RenewalDelayedCount.start, RenewalCount.start]
  have hne : (RenewalDelayedCount.indices (entry X) (length X) T ω).Nonempty :=
    ⟨0, (show start X 0 ω ≤ T by rw [h0]; exact le_of_not_gt hb)⟩
  let n := hf.toFinset.max' (hf.toFinset_nonempty.mpr hne)
  have hn : start X n ω ≤ T := hf.mem_toFinset.mp (Finset.max'_mem _ _)
  have hn1 : T < start X (n+1) ω := by
    apply lt_of_not_ge
    intro hh
    have hh' : n+1 ∈ hf.toFinset := hf.mem_toFinset.mpr hh
    exact (Nat.not_succ_le_self n) (Finset.le_max' _ _ hh')
  refine Or.inr ⟨n, hn, ?_⟩
  have hsum : (∑ j ∈ Finset.range n, reward X j ω) =
      A (start X n ω) ω - A (entry X ω) ω := by
    simp_rw [fun j => (hmarks j).1]
    rw [Finset.sum_range_sub (fun j => A (start X j ω) ω) n, h0]
  rw [startedSum_at_partial_cycle hL hn hn1, hsum, (hmarks n).1,
    postReward, ite_eq_right hb, (hmarks n).2]
  ring_nf
  have hu := hmono hn
  have hi := hinc T _ hn1.le
  convert hi.trans (show U (start X (n+1) ω) ω - U T ω ≤
      U (start X (n+1) ω) ω - U (start X n ω) ω by linarith) using 1 <;> ring_nf

/-- Exactly the coefficient-one bound in Supplement S1, before dividing
by the horizon. All assumptions describe the marked renewal model,
variation increments or ordinary measurability and first moments. -/
theorem expected_post_error {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Mark} {A U : ℝ → Ω → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (meas : ∀ n, Measurable (X n)) (indep : iIndepFun X μ)
    (same : ∀ n, IdentDistrib (X (n+1)) (X 1) μ μ)
    (hD : ∀ᵐ ω ∂μ, 0 ≤ entry X ω)
    (hL : Integrable (length X 0) μ) (hL₀ : ∀ᵐ ω ∂μ, 0 ≤ length X 0 ω)
    (hm : 0 < ∫ ω, length X 0 ω ∂μ) (hV : Integrable (variation X 0) μ)
    (hmarks : ∀ᵐ ω ∂μ, ∀ n, reward X n ω = A (start X (n+1) ω) ω - A (start X n ω) ω ∧
      variation X n ω = U (start X (n+1) ω) ω - U (start X n ω) ω)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun s => U s ω))
    (hinc : ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → |A t ω - A s ω| ≤ U t ω - U s ω)
    (hpost : AEStronglyMeasurable (postReward X A T) μ) :
    (∫ ω, |startedSum (start X) (reward X) T ω - postReward X A T ω| ∂μ) ≤
      K + (∫ ω, (RenewalDelayedCount.count (entry X) (length X) T ω : ℝ) ∂μ) *
        ∫ ω, tail K (variation X 0 ω) ∂μ := by
  have hd : Measurable (entry X) := (meas 0).fst
  have hl n : Measurable (length X n) := (meas (n+1)).fst
  have hs n : Measurable (start X n) := RenewalDelayedCount.measurable_start hd hl n
  have law n : IdentDistrib (length X n) (length X 0) μ μ := (same n).comp measurable_fst
  have hn n : ∀ᵐ ω ∂μ, 0 ≤ length X n ω := (law n).symm.ae_snd measurableSet_Ici hL₀
  have hc := RenewalDelayedCount.count_finite_integrable hd hl
    (fun n => (start_indep_mark meas indep n).comp measurable_id measurable_fst)
    law hL hD hn hT hm
  have hc' := hc.1.mono fun _ hf => RenewalDelayedCount.count_hasSum hf
  have hvm : Measurable (variation X 0) := (meas 1).snd.snd
  have hity n : IndepFun (start X n) (fun ω => tail K (variation X n ω)) μ :=
    (start_indep_mark meas indep n).comp measurable_id ((tail_measurable K).comp measurable_snd.snd)
  have hdist n : IdentDistrib (fun ω => tail K (variation X n ω))
      (fun ω => tail K (variation X 0 ω)) μ μ := (same n).comp ((tail_measurable K).comp measurable_snd.snd)
  have ht := iid_integral_started_sum hs (tail_integrable hvm hV K) hity hdist T hc.2 hc'
  have hts := iid_summable_started_sum hs (tail_integrable hvm hV K) hity hdist T hc.2 hc'
  let delta ω := startedSum (start X) (reward X) T ω - postReward X A T ω
  let tails ω := startedSum (start X) (fun n ω => tail K (variation X n ω)) T ω
  have hb : ∀ᵐ ω ∂μ, |delta ω| ≤ K + tails ω := by
    filter_upwards [ae_all_iff.mpr hn, hc.1, hmarks, hmono, hinc, hts] with ω hl' hf hm' hu hi hs'
    have hnn n : 0 ≤ started (start X n) (fun ω => tail K (variation X n ω)) T ω := by
      by_cases h : start X n ω ≤ T <;> simp [started, h, tail_nonneg hK]
    have ht0 : 0 ≤ tails ω := tsum_nonneg hnn
    rcases post_remainder hl' hf hm' hu hi with h | ⟨n, hstart, hrem⟩
    · change delta ω = 0 at h
      rw [h, abs_zero]
      linarith
    · change |delta ω| ≤ variation X n ω at hrem
      by_cases small : variation X n ω ≤ K
      · linarith
      · have hb' := hs'.le_tsum n (fun j _ => hnn j)
        simp only [started, ite_eq_left hstart, tail, ite_eq_left (lt_of_not_ge small)] at hb'
        change variation X n ω ≤ tails ω at hb'
        linarith
  have hsumMeas : Measurable (startedSum (start X) (reward X) T) :=
    Measurable.tsum (fun n => (meas (n+1)).snd.fst.indicator ((hs n) measurableSet_Iic))
  have hDelta : AEStronglyMeasurable delta μ := hsumMeas.aestronglyMeasurable.sub hpost
  have hupper : Integrable (fun ω => K + tails ω) μ := (integrable_const K).add ht.1
  have hInt : Integrable delta μ := hupper.mono' hDelta hb
  calc
    _ ≤ ∫ ω, K + tails ω ∂μ := integral_mono_ae hInt.abs hupper hb
    _ = _ := by rw [integral_add (f := fun _ => K) (g := tails) (integrable_const K) ht.1,
                      integral_const, probReal_univ, one_smul,
                      show (∫ ω, tails ω ∂μ) = _ from ht.2, mul_comm]

end Renewal
end ManuscriptV65

/- Check the selected theorem declarations and reject every additional
transitive axiom, including sorryAx and native-evaluation trust. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    ``ManuscriptV65.log_cost_from_wealth,
    ``ItoPort.PhysicalCIRControl.value_eq_normalized,
    ``ItoPort.PathCycleMean.gamma_primal_dual,
    ``ItoPort.ActualCIRControl.value_eq_anchor_iff_threshold_le,
    ``ManuscriptV65.later_edge_start,
    ``Switching.AnalyticMenuCertificate.later_endpoint_ge_eta,
    ``ItoPort.ActualMenuSize.later_edge_lt,
    ``ItoPort.CIRStoppingOccupation.capped_occupation_mean_le,
    ``ItoPort.CIRStoppingOccupation.integrable_stopping_time_bounds,
    ``ItoPort.CIRStoppingEnergy.stopped_coefficient_memLp_and_energy,
    ``ItoPort.CIRFilteredStoppedBiasNoise.terminalNoise_memLp_centered,
    ``ItoPort.CountedOccupationVariation.bounds,
    ``ItoPort.IIDDelayedRenewalReward.startedSum_before_entry,
    ``ItoPort.IIDDelayedRenewalReward.startedSum_at_partial_cycle,
    ``ItoPort.RenewalMarkedSum.iid_integral_started_sum,
    ``ItoPort.RenewalDelayedCount.expected_count_div_tendsto,
    ``ItoPort.DelayedRenewalReward.integral_tail_tendsto,
    ``ManuscriptV65.post_remainder,
    ``ManuscriptV65.expected_post_error,
    ``ItoPort.IIDDelayedRenewalReward.expected_reward_tendsto,
    ``ItoPort.InverseGammaDensity.integral_density,
    ``ItoPort.InverseGammaDensity.integral_firstMoment,
    ``ItoPort.InverseGammaDensity.flux_hasDerivAt,
    ``ItoPort.InverseGammaDensity.flux_tendsto_atTop,
    ``ItoPort.InverseGammaDensity.garch_flux_eq,
    ``Switching.CompatibleBiasStrip.d1_at_u,
    ``Switching.CompatibleBiasStrip.d3_at_zeta,
    ``Switching.CompatibleBiasStrip.adjacent_calibration,
    ``ManuscriptV65.calibrated_bias_peaks]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in targets do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Expected theorem {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unapproved transitive axiom {axiomName} in {name}"
    logInfo m!"V65_ENDPOINT {name} {axioms}"
  logInfo m!"V65_ENDPOINTS_PASS {targets.size}"
