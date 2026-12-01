import ItoPort.FourThresholdRewardPath
import ItoPort.PolicyEndpointMarks

/-! # Completed full-policy marks at repeated four-threshold returns

The reward and count coordinates below are stopped-past measurable indexed
marks. At every finite raw return they are proved equal to the actual counted
policy's time integral and count. The same mark is a functional of the whole
state path. This module contains deterministic and measurability identities;
Brownian restart supplies its law and independence in the actual consumer.
-/
noncomputable section
namespace ItoPort.FourThresholdCycleMarksPath
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Topology

abbrev Mark := ℝ × ℝ × ℝ × ℝ
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
  (gamma a zeta beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2)
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 2)
local notation "R" => FourThresholdRegenerationPath.cycleTimes X a beta

theorem cycleTimes_mono (ω : Ω) : Monotone (fun n => R n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (ThresholdHittingPolicy.start_le_hitAfterStopping {beta} (R n) ω).trans
    (ThresholdHittingPolicy.start_le_hitAfterStopping {a}
      (ThresholdHittingPolicy.hitAfterStopping X {beta} (R n)) ω)

/-- A finite endpoint has an actual history index even when later raw
cycles may be infinite. No all-future recurrence assumption is used here. -/
theorem finite_cycle_entry
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    (n : ℕ) (hf : R n ω ≠ ⊤) :
    ∃ k : ℕ, τ k ω = R n ω ∧ ι k ω = 2 := by
  induction n with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ n ih =>
    have hprev : R n ω ≠ ⊤ := ne_top_of_le_ne_top hf
      (cycleTimes_mono a beta ω (Nat.le_succ n))
    obtain ⟨k,hk,hl⟩ := ih hprev
    let s : Ω → ℝ≥0 := fun v => (R n v).untopD 0
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hprev
    have hs : (s ω : WithTop ℝ≥0) = R n ω := by
      simp only [s,←ht,WithTop.untopD_coe]
    have hstate : X (s ω) ω = a := by
      cases n with
      | zero => simpa only [s,FourThresholdRegenerationPath.cycleTimes,WithTop.untopD_coe] using hinit
      | succ n => exact ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hX hs.symm
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
    have he := ThresholdCycleShift.hitAfterStopping_congr (X := X) (Y := X) (fun _ => rfl) {beta} hk
    have hr : FourThresholdRegenerationPath.returnFrom X a beta (τ k) ω = (u : WithTop ℝ≥0) :=
      (ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {a} he).trans hu.symm
    obtain ⟨m,_,hm,hml,_⟩ := FourThresholdRegenerationPath.next_entry gamma a zeta beta
      hga haz hzb hX s (hk.trans hs.symm) hl hstate hr
    exact ⟨m,hm.trans hu,hml⟩

theorem count_zero (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a) :
    SwitchingCount.count τ 0 ω = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hc
  have ht := (FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta
    (fun _ => 2) hga haz hzb hX 0 ω 1).mpr hc
  have ht0 : τ 1 ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := le_antisymm ht bot_le
  rw [FourThresholdCycleRotation.first_time gamma a zeta beta] at ht0
  have hz := ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hX ht0
  have : X 0 ω = zeta := hz
  exact haz.ne (hinit.symm.trans this)

theorem count_at_entry (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {k : ℕ} {t : ℝ≥0} (hk : τ k ω = (t : WithTop ℝ≥0)) :
    SwitchingCount.count τ t ω = k := by
  cases k with
  | zero =>
    have ht : t = 0 := WithTop.coe_injective hk.symm
    rw [ht]
    exact count_zero gamma a zeta beta hga haz hzb hX hinit
  | succ k =>
    exact FourThresholdTrialPath.count_at_intervention gamma a zeta beta
      (fun _ => 2) hga haz hzb hX hk

/-- Completed indexed occupation at an arbitrary stopping horizon. -/
def rewardPrefix (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (T : Ω → WithTop ℝ≥0) : Ω → ℝ :=
  PolicyEndpointMarks.completedReward
    (FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2))
    (FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 2))
    (fun i t ω => f i (X t ω)) T 2

theorem rewardPrefix_eq (f : Fin 3 → ℝ → ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    {ω : Ω} (hinit : X 0 ω = a) (n : ℕ) :
    rewardPrefix X gamma a zeta beta f (R n) ω =
      FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) f
        ((R n ω).untopD 0) ω := by
  by_cases htop : R n ω = ⊤
  · simp only [rewardPrefix, PolicyEndpointMarks.completedReward,
      PolicyEndpointMarks.count, htop, ne_eq, not_true_eq_false, and_false,
      Set.ofPred_false, Set.ncard_empty, Finset.range_zero, Finset.sum_empty,
      WithTop.untopD_top, FourThresholdRewardPath.primitive_zero]
  · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨k,hk,_⟩ := finite_cycle_entry gamma a zeta beta hga haz hzb hX hinit n htop
    rw [←ht,WithTop.untopD_coe]
    rw [FourThresholdRewardPath.primitive_eq_timeIntegral]
    apply PolicyEndpointMarks.completedReward_eq_integral
      (hzero := rfl) (hmono := FourThresholdPolicy.times_mono gamma a zeta beta (fun _ => 2) ω)
      (hnoacc := FourThresholdPolicy.noAccumulation gamma a zeta beta (fun _ => 2) hga haz hzb hX ω)
      (hR := ht.symm) (hT := hk.trans ht.symm)
      (hcount := count_at_entry gamma a zeta beta hga haz hzb hX hinit (hk.trans ht.symm))
      (hp := FourThresholdOccupationPath.process_measurable gamma a zeta beta (fun _ => 2) ω)
    intro i
    exact ((hf i).comp (hX ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Literal time, signed occupation, absolute occupation, and indexed count. -/
def completedMark (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : Mark :=
  (((T ω).untopD 0 : ℝ≥0), rewardPrefix X gamma a zeta beta f T ω,
    rewardPrefix X gamma a zeta beta (fun i y => |f i y|) T ω,
    (PolicyEndpointMarks.count
      (FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2)) T ω : ℝ))

/-- Consecutive differences are marks of the one original policy. -/
def mark (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (n : ℕ) (ω : Ω) : Mark :=
  completedMark X gamma a zeta beta f (FourThresholdRegenerationPath.cycleTimes X a beta (n+1)) ω -
    completedMark X gamma a zeta beta f (FourThresholdRegenerationPath.cycleTimes X a beta n) ω

def firstMark (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) : Ω → Mark :=
  completedMark X gamma a zeta beta f (FourThresholdCycleRotation.returnTime X a beta)

section Measurability
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

 theorem cycleTimes_stopping (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (n : ℕ) :
    IsStoppingTime 𝓕 (R n) := by
  induction n with
  | zero => exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ n ih =>
    exact ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX hcont
      (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX hcont ih)

theorem prefix_measurable (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime 𝓕 T) :
    Measurable[hT.measurableSpace] (completedMark X gamma a zeta beta f T) := by
  let hτ := FourThresholdPolicy.times_isStoppingTime gamma a zeta beta (fun _ => 2)
    hX hcont measurable_const
  have hι := FourThresholdPolicy.labels_measurable_at gamma a zeta beta (fun _ => 2)
    hX hcont measurable_const
  have hq (q : Fin 3 → ℝ → ℝ) (hq : ∀ i, Continuous (q i)) :
      Measurable[hT.measurableSpace] (rewardPrefix X gamma a zeta beta q T) :=
    PolicyEndpointMarks.completedReward_measurable hτ hι
      (fun i t => ((hq i).measurable.comp (hX t).measurable).stronglyMeasurable)
      (fun i ω => (hq i).comp (hcont ω)) hT 2
  exact (hT.measurable.untopD 0).coe_nnreal_real.prodMk
    ((hq f hf).prodMk ((hq (fun i y => |f i y|) (fun i => (hf i).abs)).prodMk
      ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
        (PolicyEndpointMarks.count_measurable hτ hT))))

theorem mark_stopped_measurable (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    Measurable[(cycleTimes_stopping a beta hX hcont (n+1)).measurableSpace]
      (mark X gamma a zeta beta f n) := by
  exact (prefix_measurable gamma a zeta beta hX hcont f hf
    (cycleTimes_stopping a beta hX hcont (n+1))).sub
    ((prefix_measurable gamma a zeta beta hX hcont f hf
      (cycleTimes_stopping a beta hX hcont n)).mono
      ((cycleTimes_stopping a beta hX hcont n).measurableSpace_mono
        (cycleTimes_stopping a beta hX hcont (n+1))
        (fun ω => cycleTimes_mono a beta ω (Nat.le_succ n))) le_rfl)

end Measurability
section PathCongruence
variable {Λ : Type*} {Y : ℝ≥0 → Λ → ℝ} {ω : Ω} {v : Λ}
  (hXY : ∀ t, X t ω = Y t v)
  {T : Ω → WithTop ℝ≥0} {U : Λ → WithTop ℝ≥0} (hTU : T ω = U v)

include hXY hTU

private theorem count_congr :
    PolicyEndpointMarks.count τ T ω = PolicyEndpointMarks.count
      (FourThresholdPolicy.times Y gamma a zeta beta (fun _ => 2)) U v := by
  apply congrArg Set.ncard
  ext n
  simp only [Set.mem_ofPred_eq, hTU,
    (FourThresholdOccupationRenewal.history_path_congr gamma a zeta beta hXY
      (L₀ := fun _ => 2) (K₀ := fun _ => 2) rfl n).1]

 theorem rewardPrefix_path_congr (f : Fin 3 → ℝ → ℝ) :
    rewardPrefix X gamma a zeta beta f T ω = rewardPrefix Y gamma a zeta beta f U v := by
  unfold rewardPrefix PolicyEndpointMarks.completedReward
  rw [count_congr gamma a zeta beta hXY hTU]
  apply Finset.sum_congr rfl
  intro j _
  have hh (n : ℕ) := FourThresholdOccupationRenewal.history_path_congr gamma a zeta beta hXY
    (L₀ := fun _ => 2) (K₀ := fun _ => 2) rfl n
  have hlabel : PolicyEndpointMarks.labelBefore τ ι T 2 j ω =
      PolicyEndpointMarks.labelBefore
        (FourThresholdPolicy.times Y gamma a zeta beta (fun _ => 2))
        (FourThresholdPolicy.labels Y gamma a zeta beta (fun _ => 2)) U 2 j v := by
    simp only [PolicyEndpointMarks.labelBefore, (hh j).1, (hh j).2, hTU]
  simp only [PolicyEndpointMarks.increment, hlabel,
    CIRCycleOccupation.atStop_eq_integral, Pi.inf_apply, (hh j).1, (hh (j+1)).1, hTU]
  congr 1 <;> apply integral_congr_ae <;> exact ae_of_all _ (fun t => by dsimp only; rw [hXY t])

 theorem prefix_path_congr (f : Fin 3 → ℝ → ℝ) :
    completedMark X gamma a zeta beta f T ω = completedMark Y gamma a zeta beta f U v := by
  change (_,_,_,_) = (_,_,_,_)
  rw [hTU, rewardPrefix_path_congr gamma a zeta beta hXY hTU,
    rewardPrefix_path_congr gamma a zeta beta hXY hTU,
    count_congr gamma a zeta beta hXY hTU]

end PathCongruence

 theorem firstMark_path_congr {Λ : Type*} {Y : ℝ≥0 → Λ → ℝ} {ω : Ω} {v : Λ}
    (hXY : ∀ t, X t ω = Y t v) (f : Fin 3 → ℝ → ℝ) :
    firstMark X gamma a zeta beta f ω = firstMark Y gamma a zeta beta f v := by
  apply prefix_path_congr gamma a zeta beta hXY
  apply FourThresholdOccupationRenewal.hitAfterStopping_path_congr hXY {a}
  exact FourThresholdOccupationRenewal.hitAfterStopping_path_congr hXY {beta} rfl

/-- The whole-path observable, defined from the actual policy recursion. -/
def functional (gamma a zeta beta : ℝ) (f : Fin 3 → ℝ → ℝ) (w : ℝ≥0 → ℝ) : Mark :=
  firstMark (fun t (_ : Unit) => w t) gamma a zeta beta f ()

theorem functional_eq (X : ℝ≥0 → Ω → ℝ) (f : Fin 3 → ℝ → ℝ) (ω : Ω) :
    functional gamma a zeta beta f (fun t => X t ω) = firstMark X gamma a zeta beta f ω :=
  firstMark_path_congr (X := fun t (_ : Unit) => X t ω) (Y := X) (ω := ()) (v := ω)
    gamma a zeta beta (fun _ => rfl) f

theorem canonical_measurable (F : ℝ) (hF : 1 < F) (ha : 0 < a)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Measurable (fun w => functional gamma a zeta beta f
      (CIRLampertiFunctional.pathMap F a hF ha w)) := by
  let C := CIRLampertiFunctional.canonical F a hF ha
  have hT := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (X := C.process)
    (A := {a}) isClosed_singleton C.adapted C.continuous
    (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {beta}) isClosed_singleton
      C.adapted C.continuous (isStoppingTime_const _ (0 : ℝ≥0)))
  have hm := (prefix_measurable gamma a zeta beta C.adapted C.continuous f hf hT).mono
    hT.measurableSpace_le le_rfl
  have he : (fun w => functional gamma a zeta beta f
      (CIRLampertiFunctional.pathMap F a hF ha w)) = firstMark C.process gamma a zeta beta f := by
    funext w
    exact functional_eq gamma a zeta beta C.process f w
  rw [he]
  exact hm

 theorem prefix_eq (f : Fin 3 → ℝ → ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    {ω : Ω} (hinit : X 0 ω = a) (n : ℕ) {t : ℝ≥0} (ht : R n ω = (t : WithTop ℝ≥0)) :
    completedMark X gamma a zeta beta f (R n) ω =
      ((t : ℝ), FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) f t ω,
        FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) (fun i y => |f i y|) t ω,
        (SwitchingCount.count τ t ω : ℝ)) := by
  change (_,_,_,_) = (_,_,_,_)
  rw [rewardPrefix_eq gamma a zeta beta f hga haz hzb hX hf hinit n,
    rewardPrefix_eq gamma a zeta beta (fun i y => |f i y|) hga haz hzb hX
      (fun i => (hf i).abs) hinit n, PolicyEndpointMarks.count_eq ht, ht, WithTop.untopD_coe]

 theorem firstMark_eq (f : Fin 3 → ℝ → ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    {ω : Ω} (hinit : X 0 ω = a) {t : ℝ≥0}
    (ht : FourThresholdCycleRotation.returnTime X a beta ω = (t : WithTop ℝ≥0)) :
    firstMark X gamma a zeta beta f ω =
      ((t : ℝ), FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) f t ω,
        FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) (fun i y => |f i y|) t ω,
        (SwitchingCount.count τ t ω : ℝ)) :=
  prefix_eq gamma a zeta beta f hga haz hzb hX hf hinit 1 ht

/-- The full duration/reward/absolute-reward/count mark is a path functional
of the actual shifted future, proved from the original policy's history. -/
theorem mark_eq_firstMark_shift (f : Fin 3 → ℝ → ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    {ω : Ω} (hinit : X 0 ω = a) (n : ℕ)
    (hsfinite : R n ω ≠ ⊤) (htfinite : R (n+1) ω ≠ ⊤) :
    mark X gamma a zeta beta f n ω = firstMark
      (ThresholdCycleShift.shift X (fun v => (R n v).untopD 0)) gamma a zeta beta f ω := by
  let s : Ω → ℝ≥0 := fun v => (R n v).untopD 0
  let Y := ThresholdCycleShift.shift X s
  obtain ⟨s₀,hs₀⟩ := WithTop.ne_top_iff_exists.mp hsfinite
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp htfinite
  have hs : R n ω = (s ω : WithTop ℝ≥0) := by
    simp only [s,←hs₀,WithTop.untopD_coe]
  have hY := ThresholdCycleShift.shift_continuous hX s
  have hstate : Y 0 ω = a := by
    change X (s ω+0) ω = a
    rw [add_zero]
    cases n with
    | zero => simpa only [s,FourThresholdRegenerationPath.cycleTimes,WithTop.untopD_coe] using hinit
    | succ n => exact ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hX hs
  have hshift := FourThresholdRegenerationPath.returnFrom_shift a beta hX s hs
  change R (n+1) ω = (s ω : WithTop ℝ≥0) + FourThresholdCycleRotation.returnTime Y a beta ω at hshift
  have huFinite : FourThresholdCycleRotation.returnTime Y a beta ω ≠ ⊤ := by
    intro htop
    rw [htop,add_top] at hshift
    exact htfinite hshift
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp huFinite
  have hsum : s ω+u=t := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add,hu,←hshift,←ht]
  obtain ⟨k,hk,hl⟩ := finite_cycle_entry gamma a zeta beta hga haz hzb hX hinit n hsfinite
  have hk' : τ k ω = (s ω : WithTop ℝ≥0) := hk.trans hs
  have hreward (q : Fin 3 → ℝ → ℝ) (hq : ∀ i, Continuous (q i)) :
      FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) q t ω -
        FourThresholdRewardPath.primitive X gamma a zeta beta (fun _ => 2) q (s ω) ω =
          FourThresholdRewardPath.primitive Y gamma a zeta beta (fun _ => 2) q u ω := by
    have he := FourThresholdRewardPath.primitive_shift gamma a zeta beta (fun _ => 2) q
      hga haz hzb hX hq s k hk' u
    have hqeq := FourThresholdRewardPath.primitive_path_congr
      (X := Y) (Y := Y) (K₀ := fun _ => 2) (ω := ω) (v := ω)
      gamma a zeta beta (ι k) q (fun _ => rfl) hl u
    rw [hsum,hqeq] at he
    linarith
  have hcount := FourThresholdHistoryShift.count_shift gamma a zeta beta (fun _ => 2)
    hga haz hzb hX s k hk' u
  have hcountY : SwitchingCount.count
      (FourThresholdPolicy.times Y gamma a zeta beta (ι k)) u ω =
      SwitchingCount.count (FourThresholdPolicy.times Y gamma a zeta beta (fun _ => 2)) u ω := by
    apply congrArg Set.ncard
    ext j
    change (1 ≤ j ∧ _ ≤ _) ↔ (1 ≤ j ∧ _ ≤ _)
    rw [(FourThresholdOccupationRenewal.history_path_congr gamma a zeta beta
      (X := Y) (Y := Y) (L₀ := ι k) (K₀ := fun _ => 2) (ω := ω) (v := ω)
      (fun _ => rfl) hl j).1]
  rw [hsum,hcountY] at hcount
  have hc₀ := count_at_entry gamma a zeta beta hga haz hzb hX hinit hk'
  have hcReal : (SwitchingCount.count τ t ω : ℝ) - (SwitchingCount.count τ (s ω) ω : ℝ) =
      (SwitchingCount.count (FourThresholdPolicy.times Y gamma a zeta beta (fun _ => 2)) u ω : ℝ) := by
    rw [hcount,hc₀,Nat.cast_add]
    ring
  unfold mark
  rw [prefix_eq gamma a zeta beta f hga haz hzb hX hf hinit (n+1) ht.symm,
    prefix_eq gamma a zeta beta f hga haz hzb hX hf hinit n hs,
    firstMark_eq gamma a zeta beta f hga haz hzb hY hf hstate hu.symm]
  refine Prod.ext ?_ (Prod.ext (hreward f hf) (Prod.ext
    (hreward (fun i y => |f i y|) (fun i => (hf i).abs)) hcReal))
  change (t : ℝ) - s ω = u
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hsum.symm.trans (add_comm _ _))

end ItoPort.FourThresholdCycleMarksPath
