import ItoPort.BranchedMirrorPolicyRegeneration
import ItoPort.RelaxedPolicyShift
import ItoPort.CIRBranchedMarkShift
import ItoPort.CIRBranchedEntranceMarks

/-! Literal cumulative rewards and charges of the same mirror policy, cut at
its repeated raw middle returns. The final actual-CIR wrappers supply finite
completion themselves, including the positive-path zero-entrance case. -/
noncomputable section
namespace ItoPort.BranchedMirrorMarkRegeneration
open MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open RelaxedFourThresholdCyclePath ThresholdCycleShift CIRBranchedCycleTimes
open CIRBranchedCycleMarkedMoments BranchedMirrorPolicyRegeneration
open scoped NNReal Classical
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Original-state middle/high/low/low/low rates in the raw branch mark. -/
def sources (f : Fin 3 → ℝ → ℝ) : Sources := ![f 1,f 2,f 0,f 0,f 0]

private def reflectedRates (f : Fin 3 → ℝ → ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  f (RelaxedFourThresholdPolicy.swapMode i) (-y)

/-- Cumulative selected reward of the single original mirror policy. -/
def primitive (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  FourThresholdRewardPath.primitive (fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma)
    (fun _ => 1) (reflectedRates f) t ω

theorem primitive_eq_timeIntegral (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    primitive X gamma z b beta f t ω = ∫ s,
      f (BranchedMirrorPolicyPath.process X gamma z b beta s ω) (X s ω) ∂timeMeasure_T t := by
  rw [primitive,FourThresholdRewardPath.primitive_eq_timeIntegral]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by
    simp only [FourThresholdRewardPath.rate,reflectedRates,BranchedMirrorPolicyPath.process,neg_neg]

@[simp] theorem primitive_zero (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ) (ω : Ω) :
    primitive X gamma z b beta f 0 ω = 0 := FourThresholdRewardPath.primitive_zero _ _ _ _ _ _ _

theorem primitive_shift (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω}
    (hk : mirrorTimes X gamma z b beta k ω = (s ω : WithTop ℝ≥0))
    (hl : mirrorLabels X gamma z b beta k ω = 1) (t : ℝ≥0) :
    primitive X gamma z b beta f (s ω+t) ω = primitive X gamma z b beta f (s ω) ω +
      primitive (shift X s) gamma z b beta f t ω := by
  let Y := fun t ω => -X t ω
  have hl' : FourThresholdPolicy.labels Y (-beta) (-b) (-z) (-gamma) (fun _ => 1) k ω = 1 := by
    apply RelaxedFourThresholdPolicy.swapMode_injective
    exact hl.trans RelaxedFourThresholdPolicy.swapMode_one.symm
  have hh := RelaxedPolicyShift.primitive_shift (-beta) (-b) (-z) (-gamma) (fun _ => 1)
    (reflectedRates f) (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
    (X:=Y) (fun ω => (hX ω).neg) (fun i => (hf _).comp continuous_neg) s k hk t
  have he := FourThresholdRewardPath.primitive_path_congr (-beta) (-b) (-z) (-gamma)
    (FourThresholdPolicy.labels Y (-beta) (-b) (-z) (-gamma) (fun _ => 1) k) (reflectedRates f)
    (X:=shift Y s) (Y:=fun t ω => -(shift X s t ω)) (K₀:=fun _ => 1)
    (ω:=ω) (v:=ω) (fun _ => rfl) hl' t
  exact hh.trans (congrArg (fun q => primitive X gamma z b beta f (s ω) ω+q) he)

private theorem path_integrable (hX : ∀ ω, Continuous (fun t => X t ω))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (R : ℝ≥0) (ω : Ω) (i : Fin 3) :
    Integrable (fun t => f i (X t ω)) (timeMeasure_T R) := by
  have hc : Continuous (fun t : ℝ => f i (X t.toNNReal ω)) :=
    (hf i).comp ((hX ω).comp (by fun_prop))
  have hi := (hc.intervalIntegrable (μ:=volume) 0 (R:ℝ)).1
  have h := (CIRTimeBridge.integrable_time_iff R (fun t => f i (X t.toNNReal ω))).mp hi
  simpa only [Real.toNNReal_coe] using h

/-- The selected reward increment after any genuine middle intervention is
exactly the raw fromReward on that same original path and start. -/
theorem increment_eq_fromReward (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    (s : Ω → ℝ≥0) {τ : Ω → WithTop ℝ≥0} {k : ℕ} {ω : Ω} {R : ℝ≥0}
    (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hk : mirrorTimes X gamma z b beta k ω = (s ω : WithTop ℝ≥0))
    (hl : mirrorLabels X gamma z b beta k ω = 1)
    (hR : returnFrom X gamma z beta b z τ ω = (R : WithTop ℝ≥0)) :
    primitive X gamma z b beta f R ω - primitive X gamma z b beta f (s ω) ω =
      fromReward X gamma z beta b z (sources f) τ ω := by
  let Y := shift X s
  have hr := CIRBranchedCycleShift.returnFrom_shift hX s gamma z beta b z hτ
  have hfin : returnTime Y gamma z beta b z ω ≠ ⊤ := by
    intro ht
    rw [hR,ht,add_top] at hr
    exact WithTop.coe_ne_top hr
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hsum : s ω+u = R := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add,hu,←hr,hR]
  have hh := primitive_shift gamma z b beta f hgz hzb hzbeta hX hf s k hk hl u
  rw [hsum] at hh
  have hY := shift_continuous hX s
  have hsel := BranchedMirrorPolicyReward.selected_eq_reward gamma z b beta hgz hzb hzbeta
    hY f hu.symm (path_integrable hY f hf u ω)
  rw [BranchedCyclePolicyReward.atStop_of_coe _ hu.symm] at hsel
  have he := CIRBranchedMarkShift.fromReward_shift hX s gamma z beta b z (sources f)
    (fun i => by fin_cases i <;> exact hf _) hτ (hR ▸ WithTop.coe_ne_top)
  rw [CIRBranchedCycleMarkedMoments.fromReward_zero] at he
  have hpr : primitive Y gamma z b beta f u ω =
      fromReward X gamma z beta b z (sources f) τ ω := by
    rw [primitive_eq_timeIntegral,hsel,he]
    rfl
  linarith

/-- The original cumulative positive-index count has the exact branch charge
increment on each raw repeated cycle. -/
theorem count_increment (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta b z n ω ≠ ⊤) (n : ℕ) :
    (SwitchingCount.count (mirrorTimes X gamma z b beta)
      ((CIRBranchedRegeneration.times X gamma z beta b z (n+1) ω).untopD 0) ω : ℝ) -
    (SwitchingCount.count (mirrorTimes X gamma z b beta)
      ((CIRBranchedRegeneration.times X gamma z beta b z n ω).untopD 0) ω : ℝ) =
      branchCount (lowerEventFrom X gamma beta (CIRBranchedRegeneration.times X gamma z beta b z n)) 3 2 ω := by
  rw [all_cycle_counts gamma z b beta hgz hzb hzbeta hX hinit hfinite (n+1),
    all_cycle_counts gamma z b beta hgz hzb hzbeta hX hinit hfinite n,index_succ,Nat.cast_add]
  simp only [add_sub_cancel_left,step,branchCount]
  split_ifs with ha <;> simp [ha]

/-- One complete mark is the actual original-policy duration, charged reward
increment and absolute-variation increment, with no independent-cycle premise. -/
theorem cycle_mark (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ) (cost : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta b z n ω ≠ ⊤) (n : ℕ) :
    let τ := CIRBranchedRegeneration.times X gamma z beta b z
    let s := (τ n ω).untopD 0
    let t := (τ (n+1) ω).untopD 0
    let dN := (SwitchingCount.count (mirrorTimes X gamma z b beta) t ω : ℝ) -
      SwitchingCount.count (mirrorTimes X gamma z b beta) s ω
    fromMark X gamma z beta b z (sources f) 3 2 cost (τ n) ω =
      ((t:ℝ)-s,
       primitive X gamma z b beta f t ω - primitive X gamma z b beta f s ω - cost*dN,
       primitive X gamma z b beta (fun i y => |f i y|) t ω -
         primitive X gamma z b beta (fun i y => |f i y|) s ω + |cost| * dN) := by
  let τ := CIRBranchedRegeneration.times X gamma z beta b z
  let s : Ω → ℝ≥0 := fun v => (τ n v).untopD 0
  let t : ℝ≥0 := (τ (n+1) ω).untopD 0
  have hs : τ n ω = (s ω : WithTop ℝ≥0) := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hfinite n)
    simp only [s,τ,←hv,WithTop.untopD_coe]
  have ht : returnFrom X gamma z beta b z (τ n) ω = (t : WithTop ℝ≥0) := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    change τ (n+1) ω = _
    simp only [t,τ,←hv,WithTop.untopD_coe]
  have hentry := all_cycle_entries gamma z b beta hgz hzb hzbeta hX hfinite n
  have hY := increment_eq_fromReward gamma z b beta f hgz hzb hzbeta hX hf s hs
    (hentry.1.trans hs) hentry.2 ht
  have hV := increment_eq_fromReward gamma z b beta (fun i y => |f i y|) hgz hzb hzbeta hX
    (fun i => (hf i).abs) s hs (hentry.1.trans hs) hentry.2 ht
  have hN := count_increment gamma z b beta hgz hzb hzbeta hX hinit hfinite n
  have habs : sources (fun i y => |f i y|) = fun i y => |sources f i y| := by
    funext i y
    fin_cases i <;> rfl
  rw [habs] at hV
  dsimp only [fromMark]
  exact Prod.ext rfl (Prod.ext (by rw [←hY,←hN]) (by rw [←hV,←hN]))

/-- Literal increment of the original mirror policy's cumulative duration,
net reward and absolute variation, cut at the raw repeated returns. -/
def policyMark (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) (f : Fin 3 → ℝ → ℝ)
    (cost : ℝ) (n : ℕ) (ω : Ω) : Mark :=
  let τ := CIRBranchedRegeneration.times X gamma z beta b z
  let s := (τ n ω).untopD 0
  let t := (τ (n+1) ω).untopD 0
  let dN := (SwitchingCount.count (mirrorTimes X gamma z b beta) t ω : ℝ) -
    SwitchingCount.count (mirrorTimes X gamma z b beta) s ω
  ((t:ℝ)-s,
   primitive X gamma z b beta f t ω - primitive X gamma z b beta f s ω - cost*dN,
   primitive X gamma z b beta (fun i y => |f i y|) t ω -
     primitive X gamma z b beta (fun i y => |f i y|) s ω + |cost| * dN)

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)

/-- Positive-lower-boundary CIR cycles: all raw repeated returns are actual
interventions of the same mirror policy, and every raw mark is its original
cumulative increment. Completion and restart are derived, not assumed. -/
theorem actual_cycles (F gamma z b beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    let S := ActualCIRControl.solution hBF hcont hnull F z hF (hg.trans hgz)
    let τ := CIRBranchedRegeneration.times S.process gamma z beta b z
    ∀ᵐ ω ∂μ, ∀ n,
      mirrorTimes S.process gamma z b beta (index S.process gamma z b beta n ω) ω = τ n ω ∧
      mirrorLabels S.process gamma z b beta (index S.process gamma z b beta n ω) ω = 1 ∧
      SwitchingCount.count (mirrorTimes S.process gamma z b beta) ((τ n ω).untopD 0) ω =
        index S.process gamma z b beta n ω ∧
      fromMark S.process gamma z beta b z (sources f) 3 2 cost (τ n) ω =
        policyMark S.process gamma z b beta f cost n ω := by
  let S := ActualCIRControl.solution hBF hcont hnull F z hF (hg.trans hgz)
  have hfin := CIRBranchedRegeneration.all_finite_states hBF hcont hnull
    F gamma z beta b z hF hg hgz hzbeta ((hg.trans hgz).trans hzb) (hg.trans hgz)
  filter_upwards [hfin] with ω hw
  have hfinit : ∀ n, CIRBranchedRegeneration.times S.process gamma z beta b z n ω ≠ ⊤ :=
    fun n => (hw n).1
  intro n
  have he := all_cycle_entries gamma z b beta hgz hzb hzbeta S.continuous hfinit n
  exact ⟨he.1,he.2,
    all_cycle_counts gamma z b beta hgz hzb hzbeta S.continuous (S.initial ω) hfinit n,
    cycle_mark gamma z b beta f cost hgz hzb hzbeta S.continuous hf (S.initial ω) hfinit n⟩

/-- Entrance-zero CIR cycles have no lower event and exactly two original
interventions per return. The same raw mark is the original policy increment. -/
theorem entrance_actual_cycles (F z b beta : ℝ) (hF : 1 < F) (hz : 0 < z)
    (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    let S := ActualCIRControl.solution hBF hcont hnull F z hF hz
    let τ := CIRBranchedRegeneration.times S.process 0 z beta b z
    ∀ᵐ ω ∂μ, ∀ n,
      mirrorTimes S.process 0 z b beta (2*n) ω = τ n ω ∧
      mirrorLabels S.process 0 z b beta (2*n) ω = 1 ∧
      SwitchingCount.count (mirrorTimes S.process 0 z b beta) ((τ n ω).untopD 0) ω = 2*n ∧
      fromMark S.process 0 z beta b z (sources f) 3 2 cost (τ n) ω =
        policyMark S.process 0 z b beta f cost n ω := by
  let S := ActualCIRControl.solution hBF hcont hnull F z hF hz
  have hfin := CIRBranchedEntranceMarks.all_finite_states hBF hcont hnull F z beta hF hz hzbeta b z hz
  filter_upwards [hfin] with ω hw
  have hfinit : ∀ n, CIRBranchedRegeneration.times S.process 0 z beta b z n ω ≠ ⊤ :=
    fun n => (hw n).1
  intro n
  have he := all_cycle_entries 0 z b beta hz hzb hzbeta S.continuous hfinit n
  have hc := all_cycle_counts 0 z b beta hz hzb hzbeta S.continuous (S.initial ω) hfinit n
  rw [index_zero_boundary S.positive] at he hc
  exact ⟨he.1,he.2,hc,
    cycle_mark 0 z b beta f cost hz hzb hzbeta S.continuous hf (S.initial ω) hfinit n⟩
end Actual
end ItoPort.BranchedMirrorMarkRegeneration
