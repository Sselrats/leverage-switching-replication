import ItoPort.FourThresholdCycleRotation
import ItoPort.FourThresholdOccupationRenewal
import ItoPort.FourThresholdTrialPath
import ItoPort.CIRTwoPointCycles

/-! # Repeated raw return cycles are cycles of the same actual four-policy

The raw recursion first hits beta and then a from each cycle start. Its
translation law is proved from actual hitting times. Starting from an actual
high-label intervention at state a, the next raw return is another actual
high-label intervention. Induction therefore identifies every repeated raw
cycle with a segment of the one original counted policy.
-/
noncomputable section
namespace ItoPort.FourThresholdRegenerationPath
open MeasureTheory Set
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Actual up/down return after an arbitrary stopping start. -/
def returnFrom (X : ℝ≥0 → Ω → ℝ) (a beta : ℝ) (S : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {a}
    (ThresholdHittingPolicy.hitAfterStopping X {beta} S)

def cycleTimes (X : ℝ≥0 → Ω → ℝ) (a beta : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => (0 : ℝ≥0)
  | n+1 => returnFrom X a beta (cycleTimes X a beta n)

/-- Literal path translation of the entire raw up/down cycle, including infinity. -/
theorem returnFrom_shift (a beta : ℝ) (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) {S : Ω → WithTop ℝ≥0} {ω : Ω}
    (hS : S ω = (s ω : WithTop ℝ≥0)) :
    returnFrom X a beta S ω = (s ω : WithTop ℝ≥0) +
      FourThresholdCycleRotation.returnTime (ThresholdCycleShift.shift X s) a beta ω := by
  have hu := FourThresholdHistoryShift.hitAfterStopping_shift hX s (A := {beta}) isClosed_singleton
    (S := S) (T := fun _ => (0 : ℝ≥0)) (ω := ω) (by rw [WithTop.coe_zero,add_zero]; exact hS)
  exact FourThresholdHistoryShift.hitAfterStopping_shift hX s (A := {a}) isClosed_singleton hu

/-- The raw recursion is the existing alternating-threshold recursion, once
its initial a hit is identified with the prescribed starting time zero. -/
theorem cycleTimes_eq_twoPoint (a beta : ℝ) (hinit : ∀ ω, X 0 ω = a) (n : ℕ) :
    cycleTimes X a beta n = ThresholdHittingPolicy.times X (CIRTwoPointCycles.target a beta) (2*n+1) := by
  induction n with
  | zero =>
    funext ω
    symm
    exact ThresholdHittingPolicy.times_one_eq_zero_of_initial (CIRTwoPointCycles.target a beta)
      (by simpa only [CIRTwoPointCycles.target,Nat.zero_mod,ite_true] using hinit ω)
  | succ n ih =>
    change returnFrom X a beta (cycleTimes X a beta n) = _
    rw [ih]
    have hi : 2*(n+1)+1 = (2*n+1)+1+1 := by omega
    rw [hi]
    change ThresholdHittingPolicy.hitAfterStopping X {a}
      (ThresholdHittingPolicy.hitAfterStopping X {beta}
        (ThresholdHittingPolicy.times X (CIRTwoPointCycles.target a beta) (2*n+1))) =
      ThresholdHittingPolicy.hitAfterStopping X {CIRTwoPointCycles.target a beta ((2*n+1)+1)}
        (ThresholdHittingPolicy.hitAfterStopping X {CIRTwoPointCycles.target a beta (2*n+1)}
          (ThresholdHittingPolicy.times X (CIRTwoPointCycles.target a beta) (2*n+1)))
    rw [CIRTwoPointCycles.target_odd]
    congr 2
    have hi' : 2*n+1+1 = 2*(n+1) := by omega
    rw [hi',CIRTwoPointCycles.target_even]

variable (gamma a zeta beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2)
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 2)

/-- A finite raw return after an actual high-label entry is another actual
high-label entry of the same policy, with its full positive-index count. -/
theorem next_entry
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {k : ℕ} {ω : Ω} {R : ℝ≥0}
    (hk : τ k ω = (s ω : WithTop ℝ≥0)) (hl : ι k ω = 2) (hx : X (s ω) ω = a)
    (hR : returnFrom X a beta (τ k) ω = (R : WithTop ℝ≥0)) :
    ∃ m : ℕ, k < m ∧ τ m ω = (R : WithTop ℝ≥0) ∧ ι m ω = 2 ∧
      SwitchingCount.count τ R ω = m := by
  let Y := ThresholdCycleShift.shift X s
  have hshift := returnFrom_shift a beta hX s hk
  have hfinite : FourThresholdCycleRotation.returnTime Y a beta ω ≠ ⊤ := by
    intro ht
    rw [hR,ht,add_top] at hshift
    exact WithTop.coe_ne_top hshift
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hsum : s ω+u=R := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add,hu,←hshift,hR]
  have hY := ThresholdCycleShift.shift_continuous hX s
  obtain ⟨n,hn,ht,hnlabel⟩ := FourThresholdCycleRotation.exists_return_intervention
    gamma a zeta beta hga haz hzb hY (by simpa only [Y,ThresholdCycleShift.shift,add_zero] using hx) hu.symm
  have hh := FourThresholdHistoryShift.history_shift gamma a zeta beta (fun _ => 2) hX s k hk n
  have hcongr := FourThresholdOccupationRenewal.history_path_congr gamma a zeta beta
    (X := Y) (Y := Y) (L₀ := ι k) (K₀ := fun _ => 2) (ω := ω) (v := ω) (fun _ => rfl) hl n
  dsimp only at hh
  dsimp only [Y] at hcongr
  have htime : τ (k+n) ω = (R : WithTop ℝ≥0) := by
    rw [hcongr.1,ht,←WithTop.coe_add,hsum] at hh
    exact hh.1
  have hlabel : ι (k+n) ω = 2 := by
    have hf : FourThresholdPolicy.times Y gamma a zeta beta (ι k) n ω ≠ ⊤ := by
      rw [hcongr.1,ht]
      exact WithTop.coe_ne_top
    exact (hh.2 hf).trans (hcongr.2.trans hnlabel)
  have hpositive : 0 < k+n := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpositive.ne'
  refine ⟨k+n,by omega,htime,hlabel,?_⟩
  have hj' : k+n=j+1 := hj
  rw [hj'] at htime ⊢
  exact FourThresholdTrialPath.count_at_intervention gamma a zeta beta (fun _ => 2)
    hga haz hzb hX htime

/-- Every finite repeated raw cycle endpoint is an actual high-label policy
intervention. The initial endpoint is included as history index zero. -/
theorem all_cycle_entries
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    (hfinite : ∀ n, cycleTimes X a beta n ω ≠ ⊤) :
    ∀ n, ∃ k : ℕ, τ k ω = cycleTimes X a beta n ω ∧ ι k ω = 2 := by
  intro n
  induction n with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,hl⟩ := ih
    let s : Ω → ℝ≥0 := fun v => (cycleTimes X a beta n v).untopD 0
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite n)
    have hs : (s ω : WithTop ℝ≥0) = cycleTimes X a beta n ω := by
      simp only [s,←ht,WithTop.untopD_coe]
    have hstate : X (s ω) ω = a := by
      cases n with
      | zero => simpa only [s,cycleTimes,WithTop.untopD_coe] using hinit
      | succ n => exact ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hX hs.symm
    obtain ⟨R,hR⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    have hr : returnFrom X a beta (τ k) ω = (R : WithTop ℝ≥0) := by
      have he := ThresholdCycleShift.hitAfterStopping_congr (X := X) (Y := X) (fun _ => rfl) {beta} hk
      exact (ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {a} he).trans hR.symm
    obtain ⟨m,_,hm,hml,_⟩ := next_entry gamma a zeta beta hga haz hzb hX s (hk.trans hs.symm) hl hstate hr
    exact ⟨m,hm.trans hR,hml⟩

end ItoPort.FourThresholdRegenerationPath
