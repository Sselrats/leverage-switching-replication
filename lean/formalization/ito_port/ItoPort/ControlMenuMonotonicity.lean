import ItoPort.PolicyEmbedding
import ItoPort.PolicyInitializationGain
import ItoPort.ActualControlRates

/-!
# Actual menu inclusion and the positive pair-comparison deletion test

An injective label map preserves all original stopping times, interventions,
and rewards. A genuine time-zero initialization switch permits any prescribed
initial label in the larger menu; it contributes exactly zero or one additional
intervention and preserves long-run gain. No count-integrability restriction is
placed on the policy class.

The final application identifies both comparison pair values by the proved
actual pair-control theorem. A positive analytic pair-value difference then
implies a strictly positive actual full-menu improvement. It does not assume
the desired stochastic-value inequality or an actual full-menu formula.
-/

noncomputable section
namespace ItoPort.ControlMenuMonotonicity

open Switching MeasureTheory ProbabilityTheory Filter Set CIRSwitchingControl
open scoped NNReal ENNReal Topology

/-- The deterministic charge in interventions for changing the prescribed
initial label; coincident labels require no artificial self-switch. -/
def initializationCount {C : Type*} (target original : C) : ℕ := by
  classical
  exact if target = original then 0 else 1

section Embedding

variable {Ω A C : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype A] [Fintype C]
  [MeasurableSpace A] [MeasurableSpace C]
  [MeasurableSingletonClass A] [MeasurableSingletonClass C]
  {𝓕 : Filtration ℝ≥0 mΩ} {initial : A}

/-- The actual large-menu policy, including an admissible initial switch
when its externally prescribed label differs from the embedded one. -/
def embedWithInitial (p : Policy (μ := μ) 𝓕 initial)
    (e : A → C) (he : Function.Injective e) (target : C) :
    Policy (μ := μ) 𝓕 target :=
  PolicyInitializationGain.transfer (PolicyEmbedding.embed p e he) target

omit [IsProbabilityMeasure μ] [Fintype C] [MeasurableSingletonClass C] in
/-- Original time-zero interventions are retained, and the initialization
correction adds exactly zero or one genuine intervention on one common event. -/
theorem embedWithInitial_count (p : Policy (μ := μ) 𝓕 initial)
    (e : A → C) (he : Function.Injective e) (target : C) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingCount.count (embedWithInitial p e he target).times T ω =
        initializationCount target (e initial) + SwitchingCount.count p.times T ω := by
  classical
  by_cases h : target = e initial
  · subst target
    exact ae_of_all _ (fun ω T => by
      simp [embedWithInitial, PolicyInitializationGain.transfer, initializationCount])
  · have hp := PolicyInitialization.prepend_count (i := target) (PolicyEmbedding.embed p e he) 1
      (fun n => if n = 0 then target else e initial) (by simp) (by simp) (by
        intro n hn
        have hn0 : n = 0 := by omega
        simpa [hn0] using Ne.symm h)
    filter_upwards [hp] with ω hω T
    simpa [embedWithInitial, PolicyInitializationGain.transfer, h,
      PolicyInitialization.prependOne, initializationCount] using hω T

omit [Fintype C] [MeasurableSingletonClass C] in
/-- Integrability of the actual finite-horizon count is preserved in both
directions, including the distinction between finite and infinite expectation. -/
theorem embedWithInitial_count_integrable_iff (p : Policy (μ := μ) 𝓕 initial)
    (e : A → C) (he : Function.Injective e) (target : C) (T : ℝ≥0) :
    Integrable (fun ω => (SwitchingCount.count (embedWithInitial p e he target).times T ω : ℝ)) μ ↔
      Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ :=
  PolicyInitializationGain.transfer_count_integrable_iff (PolicyEmbedding.embed p e he) target T

variable {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (levelA feeA : A → ℝ) (levelC feeC : C → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)

/-- The actual extended long-run payoff is preserved by the injection and
charged initialization. Physical levels and fees are checked pointwise. -/
theorem embedWithInitial_gain (p : Policy (μ := μ) 𝓕 initial)
    (e : A → C) (he : Function.Injective e)
    (hlevel : ∀ a, levelC (e a) = levelA a)
    (hfee : ∀ a, feeC (e a) = feeA a) (target : C) :
    gain S levelC feeC eta cost hc (embedWithInitial p e he target) =
      gain S levelA feeA eta cost hc p := by
  have hl : levelC ∘ e = levelA := funext hlevel
  have hf : feeC ∘ e = feeA := funext hfee
  rw [embedWithInitial, PolicyInitializationGain.gain_transfer,
    PolicyEmbedding.gain_embed, hl, hf]

/-- Every actual small-menu policy has a genuine large-menu policy with the
same gain, from an arbitrary prescribed large-menu initial label. -/
theorem exists_policy_same_gain (p : Policy (μ := μ) 𝓕 initial)
    (e : A → C) (he : Function.Injective e)
    (hlevel : ∀ a, levelC (e a) = levelA a)
    (hfee : ∀ a, feeC (e a) = feeA a) (target : C) :
    ∃ q : Policy (μ := μ) 𝓕 target,
      gain S levelC feeC eta cost hc q = gain S levelA feeA eta cost hc p ∧
      (∀ᵐ ω ∂μ, ∀ T : ℝ≥0, SwitchingCount.count q.times T ω =
        initializationCount target (e initial) + SwitchingCount.count p.times T ω) :=
  ⟨embedWithInitial p e he target,
    embedWithInitial_gain S levelA feeA levelC feeC eta cost hc p e he hlevel hfee target,
    embedWithInitial_count p e he target⟩

/-- Actual menu monotonicity for arbitrary initial labels, arbitrary premium,
and compatible levels and fees. The supremum keeps every admissible policy,
including those with infinite expected intervention counts. -/
theorem value_le_of_injective (e : A → C) (he : Function.Injective e)
    (hlevel : ∀ a, levelC (e a) = levelA a)
    (hfee : ∀ a, feeC (e a) = feeA a) (initial : A) (target : C) :
    value S levelA feeA eta cost hc 𝓕 initial ≤
      value S levelC feeC eta cost hc 𝓕 target := by
  apply iSup_le
  intro p
  rw [← embedWithInitial_gain S levelA feeA levelC feeC eta cost hc p e he hlevel hfee target]
  exact gain_le_value S levelC feeC eta cost hc (embedWithInitial p e he target)

end Embedding

/-- The ordered physical triple, with labels kept separate from their values. -/
def tripleLevels (r i j : ℝ) : Fin 3 → ℝ := ![r, i, j]

section TripleInclusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (𝓕 : Filtration ℝ≥0 mΩ) (eta cost r i j : ℝ) (hc : 0 ≤ cost)

/-- The actual left pair is a policy subclass of the full triple, with
arbitrary initial labels on both sides. No ordering is needed for inclusion. -/
theorem left_pair_value_le_triple (initial : Fin 2) (target : Fin 3) :
    value S (PairBandValue.levels r i) (fun _ => 0) eta cost hc 𝓕 initial ≤
      value S (tripleLevels r i j) (fun _ => 0) eta cost hc 𝓕 target := by
  apply value_le_of_injective S (PairBandValue.levels r i) (fun _ => 0)
    (tripleLevels r i j) (fun _ => 0) eta cost hc (Fin.castAdd 1)
    (Fin.castAdd_injective 2 1) ?_ (fun _ => rfl) initial target
  intro a
  fin_cases a <;> rfl

/-- The actual outer pair is also retained in the full triple. -/
theorem outer_pair_value_le_triple (initial : Fin 2) (target : Fin 3) :
    value S (PairBandValue.levels r j) (fun _ => 0) eta cost hc 𝓕 initial ≤
      value S (tripleLevels r i j) (fun _ => 0) eta cost hc 𝓕 target := by
  let e : Fin 2 → Fin 3 := ![0, 2]
  have he : Function.Injective e := by decide
  apply value_le_of_injective S (PairBandValue.levels r j) (fun _ => 0)
    (tripleLevels r i j) (fun _ => 0) eta cost hc e he ?_ (fun _ => rfl) initial target
  intro a
  fin_cases a <;> rfl

end TripleInclusion

/-- The real pair-value comparison used in the positive-D deletion branch. -/
def pairGap (F eta cost r i j : ℝ) : ℝ :=
  BalancedPremium.value F 1 (PairBandValue.levels r i) (fun _ => 0) cost eta -
    BalancedPremium.value F 1 (PairBandValue.levels r j) (fun _ => 0) cost eta

section ActualPairComparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost r i j : ℝ}

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The analytic pair gap is a proved lower bound on the actual extended
triple-minus-outer value gap. Both pair-value identifications are derived. -/
theorem pairGap_le_actual_triple_gap
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j) (hc : 0 < cost)
    (outerInitial : Fin 2) (fullInitial : Fin 3) :
    (pairGap F eta cost r i j : EReal) ≤
      value S (tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 fullInitial -
        value S (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial := by
  have hleft := ActualControlRates.pair_value_eq_measure hBF hcont hnull F x hF hx
    heta hr hri hc (0 : Fin 2)
  have houter := ActualControlRates.pair_value_eq_measure hBF hcont hnull F x hF hx
    heta hr (hri.trans hij) hc outerInitial
  rw [pairGap, EReal.coe_sub, ← hleft, ← houter]
  exact EReal.sub_le_sub
    (left_pair_value_le_triple S 𝓕 eta cost r i j hc.le 0 fullInitial) le_rfl

/-- Positive D forces a strictly positive actual deletion gap. This includes
the active-outer-pair branch and does not need that additional restriction. -/
theorem actual_triple_gap_pos_of_pairGap_pos
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j) (hc : 0 < cost)
    (hD : 0 < pairGap F eta cost r i j)
    (outerInitial : Fin 2) (fullInitial : Fin 3) :
    0 < value S (tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 fullInitial -
      value S (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial :=
  (show (0 : EReal) < (pairGap F eta cost r i j : EReal) from
    EReal.coe_lt_coe_iff.mpr hD).trans_le
    (pairGap_le_actual_triple_gap hBF hcont hnull F x hF hx
      heta hr hri hij hc outerInitial fullInitial)

/-- Consequently the middle level cannot be deleted without loss whenever
the actual analytic left-pair comparison is strictly better than the outer pair. -/
theorem outer_value_lt_triple_of_pairGap_pos
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j) (hc : 0 < cost)
    (hD : 0 < pairGap F eta cost r i j)
    (outerInitial : Fin 2) (fullInitial : Fin 3) :
    value S (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial <
      value S (tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 fullInitial :=
  EReal.sub_pos.mp (actual_triple_gap_pos_of_pairGap_pos hBF hcont hnull F x hF hx
    heta hr hri hij hc hD outerInitial fullInitial)

end ActualPairComparison
end ItoPort.ControlMenuMonotonicity
