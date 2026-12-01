import ItoPort.FourThresholdControl
import ItoPort.ControlMenuMonotonicity

/-!
# Actual coattainment at a compatible contact

The analytic contact equations imply the four deterministic verification
bounds. The actual four-threshold policy and an embedded actual outer-pair
policy then attain the same full-menu value, from any initial label. Every
initialization intervention at zero is charged. The outer policy's selected
label process avoids the middle label even at zero, after these interventions.

This is a conditional contact theorem: it does not assert existence or
uniqueness of a parameter-side contact chart.
-/

noncomputable section
namespace ItoPort.ContactCoattainment

open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl
open scoped NNReal ENNReal Topology

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- Root geometry supplies the lower area's nonnegativity, so the contact
assumptions contain only its upper bound. -/
theorem area12_nonneg (h : RootOrder F eta g k gamma a u zeta b beta) :
    0 ≤ area12 F eta g k u beta :=
  intervalIntegral.integral_nonneg h.u_lt_beta.le
    (fun _ hx => CompatibleBiasStrip.kernel12_nonneg h hx)

/-- The contact equations themselves imply the complete bias-strip certificate. -/
theorem fourBounds (h : RootOrder F eta g k gamma a u zeta b beta)
    (hc : 0 < cost) (hQ : coupling F eta g k gamma a beta = cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost) :
    FourBounds F eta cost g k gamma a u zeta b beta := by
  refine ⟨?_, ?_, ?_, ?_, area12_nonneg h, h12, ?_, ?_⟩ <;>
    simp only [hQ, h13, h23] <;> linarith

/-- The actual outer roots form an active pair band at the contact cost. -/
theorem outerBand (h : RootOrder F eta g k gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : area13 F eta g a b = 2 * cost) :
    ActivePairHuber.Band F eta cost 1 3 g a b := by
  have hp := CompatibleBiasStrip.outer_peaks h
  refine ⟨h.parameter, h.premium, hc, by norm_num, by norm_num,
    h.a_pos, hp.1, hp.2, h.a_root, h.b_root, ?_⟩
  rw [PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (1 : ℝ) < 3) (by norm_num) h.a_pos hp.1 hp.2 h.a_root h.b_root]
  exact h13

/-- The physical outer labels 1 and 3 correspond to indices 0 and 2. -/
def outerEmbedding : Fin 2 → Fin 3 := ![0, 2]

theorem outerEmbedding_injective : Function.Injective outerEmbedding := by decide

theorem outerEmbedding_level (i : Fin 2) :
    CompatibleMeasureCertificate.levels (outerEmbedding i) = PairBandValue.levels 1 3 i := by
  fin_cases i <;> rfl

theorem outerEmbedding_ne_middle (i : Fin 2) : outerEmbedding i ≠ 1 := by
  fin_cases i <;> decide

section Policy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A prescribed initial label changes only the pre-intervention index-zero
label; the selected process retains the original actual process at every time. -/
theorem transfer_process {j : Fin 3} (p : Policy (μ := μ) 𝓕 j) (i : Fin 3) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (PolicyInitializationGain.transfer p i).process t ω = p.process t ω := by
  classical
  by_cases hij : i = j
  · subst i
    exact ae_of_all _ (fun _ _ => by simp [PolicyInitializationGain.transfer])
  · have hp := PolicyInitialization.prepend_process (i := i) p 1
      (fun n => if n = 0 then i else j) (by simp) (by simp) (by
        intro n hn
        have hn0 : n = 0 := by omega
        simpa [hn0] using Ne.symm hij)
    simpa [PolicyInitializationGain.transfer, hij, PolicyInitialization.prependOne] using hp

/-- Embedding and charged initialization preserve the actual outer selector
on one common event. In particular no positive-time holding in the middle is inserted. -/
theorem outer_process {j : Fin 2} (p : Policy (μ := μ) 𝓕 j) (i : Fin 3) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (ControlMenuMonotonicity.embedWithInitial p outerEmbedding
        outerEmbedding_injective i).process t ω = outerEmbedding (p.process t ω) :=
  transfer_process (PolicyEmbedding.embed p outerEmbedding outerEmbedding_injective) i

end Policy

section ActualControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

include hnull

/-- The outer contact band gives a genuine full-menu policy with integrable
counts, convergent expected averages, calibrated gain, and no middle holdings. -/
theorem exists_outer_policy
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h13 : area13 F eta g a b = 2 * cost) (initial : Fin 3) :
    ∃ q : Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => finiteGain S levels (fun _ => 0)
        eta cost hc.le q t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      gain S levels (fun _ => 0) eta cost hc.le q = (g : EReal) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, q.process t ω ≠ 1) := by
  obtain ⟨p, hcount, hlim, hgain⟩ := PairControl.exists_attaining_band
    hBF hBmeas hBcont hnull F x hF hx (outerBand h hc h13) (0 : Fin 2)
  let q := ControlMenuMonotonicity.embedWithInitial p outerEmbedding
    outerEmbedding_injective initial
  have hl : levels ∘ outerEmbedding = PairBandValue.levels 1 3 :=
    funext outerEmbedding_level
  refine ⟨q, fun T => (ControlMenuMonotonicity.embedWithInitial_count_integrable_iff
    p outerEmbedding outerEmbedding_injective initial T).2 (hcount T), ?_, ?_, ?_⟩
  · apply PolicyInitializationGain.average_transfer_tendsto S levels (fun _ => 0)
      eta cost hc.le (PolicyEmbedding.embed p outerEmbedding outerEmbedding_injective) initial
    simpa only [PolicyEmbedding.finiteGain_embed, hl, Function.comp_def] using hlim
  · exact (ControlMenuMonotonicity.embedWithInitial_gain S (PairBandValue.levels 1 3)
      (fun _ => 0) levels (fun _ => 0) eta cost hc.le p outerEmbedding
      outerEmbedding_injective outerEmbedding_level (fun _ => rfl) initial).trans hgain
  · filter_upwards [outer_process p initial] with ω hω t
    exact (hω t).trans_ne (outerEmbedding_ne_middle _)

/-- Both actual control values agree at the contact, and two actual policies
attain the full-menu value. The first is the explicit four-threshold policy;
the second uses only the outer levels after the charged initialization. -/
theorem coattainment
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost) (initial : Fin 3) :
    value S levels (fun _ => 0) eta cost hc.le 𝓕 initial = (g : EReal) ∧
    (∀ outerInitial : Fin 2, value S (PairBandValue.levels 1 3) (fun _ => 0)
      eta cost hc.le 𝓕 outerInitial = (g : EReal)) ∧
    (let p := FourThresholdControl.initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial
     (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
       Tendsto (fun t : ℝ => finiteGain S levels (fun _ => 0)
         eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
       gain S levels (fun _ => 0) eta cost hc.le p =
         value S levels (fun _ => 0) eta cost hc.le 𝓕 initial) ∧
    ∃ q : Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => finiteGain S levels (fun _ => 0)
        eta cost hc.le q t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      gain S levels (fun _ => 0) eta cost hc.le q =
        value S levels (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, q.process t ω ≠ 1) := by
  have hf := fourBounds h hc hQ h13 h23 h12
  have hv := FourThresholdControl.value_eq hBF hBmeas hBcont hnull F x hF hx
    h hf hc hQ h23 initial
  obtain ⟨hN, hlim, hgain⟩ := FourThresholdControl.initialized_policy_gain
    hBF hBmeas hBcont hnull F x hF hx h hc hQ h23 initial
  obtain ⟨q, hqN, hqlim, hqgain, houter⟩ := exists_outer_policy
    hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
  exact ⟨hv, fun j => PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx
    (outerBand h hc h13) j, ⟨hN, hlim, hgain.trans hv.symm⟩,
    q, hqN, hqlim, hqgain.trans hv.symm, houter⟩

/-- Public contact coattainment for an almost-surely continuous supplied
Brownian driver. The common null-event repair retains its original filtration. -/
theorem coattainment_ae_driver
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost) (initial : Fin 3) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    value S' levels (fun _ => 0) eta cost hc.le 𝓕 initial = (g : EReal) ∧
    (∀ outerInitial : Fin 2, value S' (PairBandValue.levels 1 3) (fun _ => 0)
      eta cost hc.le 𝓕 outerInitial = (g : EReal)) ∧
    ∃ p q : Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => finiteGain S' levels (fun _ => 0)
        eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      gain S' levels (fun _ => 0) eta cost hc.le p =
        value S' levels (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => finiteGain S' levels (fun _ => 0)
        eta cost hc.le q t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      gain S' levels (fun _ => 0) eta cost hc.le q =
        value S' levels (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, q.process t ω ≠ 1) := by
  obtain ⟨hv, ho, hp, q, hq⟩ := coattainment
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc hQ h13 h23 h12 initial
  exact ⟨hv, ho, _, q, hp.1, hp.2.1, hp.2.2, hq⟩

end ActualControl
end ItoPort.ContactCoattainment
