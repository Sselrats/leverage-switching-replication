import ItoPort.CIRBranchedCycleVariation

/-! Actual charged marks of an endpoint-branched CIR return. Endpoint-past
measurability is proved for every starting stopping time; genuine L1 at a fixed
initial state follows from the actual Green occupation and duration formulas. -/
noncomputable section
namespace ItoPort.CIRBranchedCycleMarkedMoments
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedCycleRewards CIRIntegrableRegenerativeMarks
open scoped NNReal

abbrev Sources := Fin 5 → ℝ → ℝ
abbrev Mark := ℝ × ℝ × ℝ

def branchCount {Ω : Type*} (A : Set Ω) (cL cU : ℕ) (ω : Ω) : ℝ :=
  A.indicator (fun _ => (cL : ℝ)) ω + Aᶜ.indicator (fun _ => (cU : ℝ)) ω

def fromReward {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ)
    (f : Sources) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  let ν := exitFrom X gamma beta τ
  let σ := waypointFrom X gamma beta dL dU τ
  let ρ := returnFrom X gamma z beta dL dU τ
  let A := lowerEventFrom X gamma beta τ
  increment X (f 0) τ ν ω + selectedIncrement X A (f 1) (f 2) ν σ ω +
    selectedIncrement X A (f 3) (f 4) σ ρ ω

def fromMark {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ)
    (f : Sources) (cL cU : ℕ) (cost : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Mark :=
  let N := branchCount (lowerEventFrom X gamma beta τ) cL cU ω
  (StoppingTimeFiniteMean.realTime (returnFrom X gamma z beta dL dU τ) ω -
    StoppingTimeFiniteMean.realTime τ ω,
   fromReward X gamma z beta dL dU f τ ω - cost*N,
   fromReward X gamma z beta dL dU (fun i y => |f i y|) τ ω + |cost| * N)

theorem branchCount_nonneg {Ω : Type*} (A : Set Ω) (cL cU : ℕ) (ω : Ω) :
    0 ≤ branchCount A cL cU ω := by
  classical
  by_cases h : ω ∈ A <;> simp [branchCount, h]

theorem fromReward_zero {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ)
    (f : Sources) : fromReward X gamma z beta dL dU f (fun _ => (0 : ℝ≥0)) =
      reward X gamma z beta dL dU (f 0) (f 1) (f 2) (f 3) (f 4) := by
  funext ω
  have hz : CIRCycleOccupation.atStop (rate X (f 0)) (fun _ => (0 : ℝ≥0)) ω = 0 := by
    rw [CIRCycleOccupation.atStop_eq_integral]
    exact CIRCycleOccupation.primitive_zero _ _
  dsimp only [fromReward, reward, increment, mark]
  rw [hz, sub_zero]
  rfl

section Measurability
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, Continuous (fun t => X t ω))
    (gamma z beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)

private theorem ordered_from :
    τ ≤ exitFrom X gamma beta τ ∧
    exitFrom X gamma beta τ ≤ waypointFrom X gamma beta dL dU τ ∧
    waypointFrom X gamma beta dL dU τ ≤ returnFrom X gamma z beta dL dU τ := by
  classical
  refine ⟨ThresholdHittingPolicy.start_le_hitAfterStopping _ _, ?_,
    ThresholdHittingPolicy.start_le_hitAfterStopping _ _⟩
  intro ω
  by_cases h : ω ∈ lowerEventFrom X gamma beta τ
  · simp only [waypointFrom, piecewise_eq_of_mem _ _ _ h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  · simp only [waypointFrom, piecewise_eq_of_notMem _ _ _ h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

include hX hc hf hτ in
theorem fromReward_stopped_measurable :
    Measurable[(returnFrom_stopping hX hc gamma z beta dL dU hτ).measurableSpace]
      (fromReward X gamma z beta dL dU f τ) := by
  have hν := exitFrom_stopping hX hc gamma beta hτ
  have hσ := waypointFrom_stopping hX hc gamma beta dL dU hτ
  have hρ := returnFrom_stopping hX hc gamma z beta dL dU hτ
  have ho := ordered_from (X := X) gamma z beta dL dU (τ := τ)
  have hA := lowerEventFrom_measurable hX hc gamma beta hτ
  have hAm : MeasurableSet[hρ.measurableSpace] (lowerEventFrom X gamma beta τ) :=
    hν.measurableSpace_mono hρ (ho.2.1.trans ho.2.2) _ hA
  have hM := ((mark_measurable hX hc (f 0) (hf 0) hτ hν ho.1).snd.fst).mono
    (hν.measurableSpace_mono hρ (ho.2.1.trans ho.2.2)) le_rfl
  have hW (i : Fin 5) := ((mark_measurable hX hc (f i) (hf i) hν hσ ho.2.1).snd.fst).mono
    (hσ.measurableSpace_mono hρ ho.2.2) le_rfl
  have hR (i : Fin 5) := (mark_measurable hX hc (f i) (hf i) hσ hρ ho.2.2).snd.fst
  exact (hM.add (((hW 1).indicator hAm).add ((hW 2).indicator hAm.compl))).add
    (((hR 3).indicator hAm).add ((hR 4).indicator hAm.compl))

include hX hc hf hτ in
theorem fromMark_stopped_measurable (cL cU : ℕ) (cost : ℝ) :
    Measurable[(returnFrom_stopping hX hc gamma z beta dL dU hτ).measurableSpace]
      (fromMark X gamma z beta dL dU f cL cU cost τ) := by
  have hν := exitFrom_stopping hX hc gamma beta hτ
  have hρ := returnFrom_stopping hX hc gamma z beta dL dU hτ
  have ho := ordered_from (X := X) gamma z beta dL dU (τ := τ)
  have hA : MeasurableSet[hρ.measurableSpace] (lowerEventFrom X gamma beta τ) :=
    hν.measurableSpace_mono hρ (ho.2.1.trans ho.2.2) _
      (lowerEventFrom_measurable hX hc gamma beta hτ)
  have hN : Measurable[hρ.measurableSpace]
      (branchCount (lowerEventFrom X gamma beta τ) cL cU) :=
    (measurable_const.indicator hA).add (measurable_const.indicator hA.compl)
  have hL := (hρ.measurable.untopD 0).coe_nnreal_real.sub
    (((hτ.measurable.untopD 0).coe_nnreal_real).mono
      (hτ.measurableSpace_mono hρ (ho.1.trans (ho.2.1.trans ho.2.2))) le_rfl)
  have hY := fromReward_stopped_measurable hX hc gamma z beta dL dU f hf hτ
  have hV := fromReward_stopped_measurable hX hc gamma z beta dL dU
    (fun i y => |f i y|) (fun i => (hf i).abs) hτ
  exact hL.prodMk ((hY.sub (hN.const_mul cost)).prodMk (hV.add (hN.const_mul |cost|)))

end Measurability

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < beta)
local notation "hz" => lt_trans hg hgz
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz
include hzb

theorem integrable (dL dU : ℝ) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Integrable (f i) (GammaMeasure.law F))
    (cL cU : ℕ) (cost : ℝ) :
    Integrable (fromMark (S).process gamma z beta dL dU f cL cU cost
      (fun _ => (0 : ℝ≥0))) μ := by
  have hm := CIRBranchedCycleMeans.duration_mean hBF hcont hnull F gamma z beta hF hg hgz hzb dL dU hdL hdU
  have hr := (CIRBranchedCycleRewards.integrable_mean hBF hcont hnull F gamma z beta hF hg hgz hzb
    dL dU hdL hdU (f 0) (f 1) (f 2) (f 3) (f 4) (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
    (hi 0) (hi 1) (hi 2) (hi 3) (hi 4)).1
  have hv := (CIRBranchedCycleRewards.integrable_mean hBF hcont hnull F gamma z beta hF hg hgz hzb
    dL dU hdL hdU (fun y => |f 0 y|) (fun y => |f 1 y|) (fun y => |f 2 y|)
    (fun y => |f 3 y|) (fun y => |f 4 y|) (hf 0).abs (hf 1).abs (hf 2).abs (hf 3).abs (hf 4).abs
    (hi 0).abs (hi 1).abs (hi 2).abs (hi 3).abs (hi 4).abs).1
  have hA := (exit_stopping hS (S).continuous gamma beta).measurableSpace_le _
    (lowerEvent_measurable hS (S).continuous gamma beta)
  have hN : Integrable (branchCount (lowerEvent (S).process gamma beta) cL cU) μ :=
    ((integrable_const (cL : ℝ)).indicator hA).add ((integrable_const (cU : ℝ)).indicator hA.compl)
  have hY : Integrable (fromReward (S).process gamma z beta dL dU f (fun _ => (0 : ℝ≥0))) μ := by
    rw [fromReward_zero]
    exact hr
  have hV : Integrable (fromReward (S).process gamma z beta dL dU (fun i y => |f i y|)
      (fun _ => (0 : ℝ≥0))) μ := by
    rw [fromReward_zero]
    exact hv
  have hL : Integrable (fun ω => StoppingTimeFiniteMean.realTime
      (returnFrom (S).process gamma z beta dL dU (fun _ => (0 : ℝ≥0))) ω -
      StoppingTimeFiniteMean.realTime (fun _ => (0 : ℝ≥0)) ω) μ := by
    have he : (fun ω => StoppingTimeFiniteMean.realTime
        (returnFrom (S).process gamma z beta dL dU (fun _ => (0 : ℝ≥0))) ω -
        StoppingTimeFiniteMean.realTime (fun _ => (0 : ℝ≥0)) ω) =
        StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) := by
      funext ω
      change StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) ω - 0 = _
      exact sub_zero _
    rw [he]
    exact hm.1
  exact hL.prodMk ((hY.sub (hN.const_mul cost)).prodMk (hV.add (hN.const_mul |cost|)))

end Actual
end ItoPort.CIRBranchedCycleMarkedMoments
