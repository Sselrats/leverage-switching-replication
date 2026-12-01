import ItoPort.CIRRegenerativeTimes
import ItoPort.CIRStoppingRestartEvent
import ItoPort.CIRCycleOccupation

/-!
# Actual two-sided-exit trial cycles of the original CIR path

Each trial starts at zeta, first hits {gamma,beta}, and then returns to
zeta. The recursion continues after upper exits as well as lower exits;
this counterfactual continuation permits independent marked trials to be
identified with a policy only up to its first success. This module first
constructs the literal stopping times and proves their finiteness and
attained states from actual CIR restart and positive-level recurrence.
-/

noncomputable section
namespace ItoPort.CIRExitTrialCycles
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

variable {Ω : Type*}

/-- Trial starts, including the counterfactual return after every upper exit. -/
def starts (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => (0 : ℝ≥0)
  | n+1 => ThresholdHittingPolicy.hitAfterStopping X {zeta}
      (ThresholdHittingPolicy.hitAfterStopping X {gamma,beta} (starts X gamma zeta beta n))

/-- The two-sided exit belonging to a trial. -/
def exits (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {gamma,beta} (starts X gamma zeta beta n)

@[simp] theorem starts_zero (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) :
    starts X gamma zeta beta 0 = fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0) := rfl

@[simp] theorem starts_succ (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (n : ℕ) :
    starts X gamma zeta beta (n+1) =
      ThresholdHittingPolicy.hitAfterStopping X {zeta} (exits X gamma zeta beta n) := rfl

theorem start_le_exit (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (n : ℕ) (ω : Ω) :
    starts X gamma zeta beta n ω ≤ exits X gamma zeta beta n ω :=
  ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

theorem exit_le_next_start (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (n : ℕ) (ω : Ω) :
    exits X gamma zeta beta n ω ≤ starts X gamma zeta beta (n+1) ω :=
  ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

theorem starts_mono (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (ω : Ω) :
    Monotone (fun n => starts X gamma zeta beta n ω) :=
  monotone_nat_of_le_succ fun n =>
    (start_le_exit X gamma zeta beta n ω).trans (exit_le_next_start X gamma zeta beta n ω)

private theorem hitAfter_set_anti (X : ℝ≥0 → Ω → ℝ) {A C : Set ℝ} (hAC : A ⊆ C)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    ThresholdHittingPolicy.hitAfterStopping X C τ ω ≤
      ThresholdHittingPolicy.hitAfterStopping X A τ ω := by
  cases ht : τ ω with
  | top => simp [ThresholdHittingPolicy.hitAfterStopping,ht]
  | coe t =>
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe C ht,
      ThresholdHittingPolicy.hitAfterStopping_of_coe A ht]
    exact hittingAfter_apply_anti X t ω hAC

section Stopping
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
  (hcont : ∀ ω, Continuous (fun t => X t ω))

include hX hcont in
theorem starts_stopping (gamma zeta beta : ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (starts X gamma zeta beta n) := by
  induction n with
  | zero => exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ n ih =>
    exact ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX hcont
      (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
        (isClosed_singleton.union isClosed_singleton) hX hcont ih)

include hX hcont in
theorem exits_stopping (gamma zeta beta : ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (exits X gamma zeta beta n) :=
  ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_singleton.union isClosed_singleton) hX hcont
    (starts_stopping hX hcont gamma zeta beta n)

end Stopping

section Restart
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Fixed-state restart can be used on either endpoint event; the state
need not be deterministic on the entire probability space. -/
theorem hitAfter_eq_add_on_hit {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a →
      ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω =
        (BrownianStoppingRestartAE.finiteTime τ ω : WithTop ℝ≥0) +
          CIRRegenerativeTimes.canonicalHit F a hF ha b
            (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω) := by
  filter_upwards [CIRStoppingRestartEvent.path_identification_on_hit
      hBF hcont hnull F x hF hx hτ hfinite ha,
    BrownianStoppingRestartAE.coe_finiteTime_ae hfinite] with ω hp ht hh
  rw [ThresholdHittingPolicy.hitAfterStopping_of_coe {b} ht.symm]
  have hs := ThresholdCycleShift.hittingAfter_shift (S).continuous
    (BrownianStoppingRestartAE.finiteTime τ) (A := {b}) isClosed_singleton 0 ω
  simp only [add_zero] at hs
  rw [hs]
  apply congrArg (fun t : WithTop ℝ≥0 =>
    (BrownianStoppingRestartAE.finiteTime τ ω : WithTop ℝ≥0) + t)
  exact ThresholdCycleShift.hittingAfter_congr
    (Y := fun t ω => CIRLampertiFunctional.pathMap F a hF ha
      (fun r => BrownianStoppingRestartAE.future (B := B) τ r ω) t) (hp hh) {b} 0

theorem hitAfter_finite_on_hit {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a →
      ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω ≠ ⊤ := by
  have hW := BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite
  have hc : ∀ᵐ ω ∂μ, CIRRegenerativeTimes.canonicalHit F a hF ha b
      (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω) ≠ ⊤ :=
    ae_of_ae_map hW.aemeasurable
      (p := fun w => CIRRegenerativeTimes.canonicalHit F a hF ha b w ≠ ⊤)
      (by rw [hW.map_eq]; exact CIRRegenerativeTimes.canonicalHit_finite F a hF ha b hb)
  filter_upwards [hitAfter_eq_add_on_hit hBF hcont hnull F x hF hx hτ hfinite ha b,hc]
    with ω he hc hh
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hc
  rw [he hh,←ht,←WithTop.coe_add]
  exact WithTop.coe_ne_top

end Restart

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hgz : gamma < zeta) (hzb : zeta < beta)

local notation "hz" => lt_trans hg hgz
local notation "hb" => lt_trans (lt_trans hg hgz) hzb
local notation "S" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F zeta hF hz

include hzb

/-- Every counterfactual return is finite and actually attains zeta. -/
theorem starts_finite_state (n : ℕ) :
    ∀ᵐ ω ∂μ, starts (S).process gamma zeta beta n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (starts (S).process gamma zeta beta n) ω) ω = zeta := by
  induction n with
  | zero => exact ae_of_all μ fun ω => ⟨WithTop.coe_ne_top,(S).initial ω⟩
  | succ n ih =>
    have ht := starts_stopping hS (S).continuous gamma zeta beta n
    have he := exits_stopping hS (S).continuous gamma zeta beta n
    have hsingle := CIRRegenerativeTimes.hitAfter_finite hBF hcont hnull F zeta hF hz
      ht (ih.mono fun _ h => h.1) hz (ih.mono fun _ h => h.2) beta hb
    have hfinite : ∀ᵐ ω ∂μ, exits (S).process gamma zeta beta n ω ≠ ⊤ := by
      filter_upwards [hsingle] with ω hω
      apply ne_top_of_le_ne_top hω
      exact hitAfter_set_anti (S).process (by intro y hy; simp only [mem_singleton_iff] at hy; simp [hy]) _ ω
    have hboundary : ∀ᵐ ω ∂μ,
        (S).process (BrownianStoppingRestartAE.finiteTime (exits (S).process gamma zeta beta n) ω) ω = gamma ∨
        (S).process (BrownianStoppingRestartAE.finiteTime (exits (S).process gamma zeta beta n) ω) ω = beta := by
      filter_upwards [BrownianStoppingRestartAE.coe_finiteTime_ae hfinite] with ω hω
      simpa only [mem_union,mem_insert_iff,mem_singleton_iff] using
        ThresholdHittingPolicy.finite_hitAfterStopping_mem
          (isClosed_singleton.union isClosed_singleton) (S).continuous hω.symm
    have hreturn : ∀ᵐ ω ∂μ, starts (S).process gamma zeta beta (n+1) ω ≠ ⊤ := by
      filter_upwards [hboundary,
        hitAfter_finite_on_hit hBF hcont hnull F zeta hF hz he hfinite hg zeta hz,
        hitAfter_finite_on_hit hBF hcont hnull F zeta hF hz he hfinite hb zeta hz]
        with ω hω hγ hβ
      exact hω.elim hγ hβ
    filter_upwards [hreturn,BrownianStoppingRestartAE.coe_finiteTime_ae hreturn] with ω hf heq
    refine ⟨hf,?_⟩
    exact ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton
      (S).continuous heq.symm

/-- All exit times are finite and their states are exactly the two endpoints. -/
theorem exits_finite_state (n : ℕ) :
    ∀ᵐ ω ∂μ, exits (S).process gamma zeta beta n ω ≠ ⊤ ∧
      ((S).process (BrownianStoppingRestartAE.finiteTime
        (exits (S).process gamma zeta beta n) ω) ω = gamma ∨
       (S).process (BrownianStoppingRestartAE.finiteTime
        (exits (S).process gamma zeta beta n) ω) ω = beta) := by
  have hr := starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb (n+1)
  have hf : ∀ᵐ ω ∂μ, exits (S).process gamma zeta beta n ω ≠ ⊤ :=
    hr.mono fun ω h => ne_top_of_le_ne_top h.1 (exit_le_next_start _ _ _ _ n ω)
  filter_upwards [hf,BrownianStoppingRestartAE.coe_finiteTime_ae hf] with ω hω heq
  refine ⟨hω,?_⟩
  simpa only [mem_union,mem_insert_iff,mem_singleton_iff] using
    ThresholdHittingPolicy.finite_hitAfterStopping_mem
      (isClosed_singleton.union isClosed_singleton) (S).continuous heq.symm

/-- One common event supports every trial's finite start, finite exit, and
correct endpoints; the recursion is never stopped at its first upper exit. -/
theorem all_finite_states : ∀ᵐ ω ∂μ, ∀ n,
    (starts (S).process gamma zeta beta n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (starts (S).process gamma zeta beta n) ω) ω = zeta) ∧
    (exits (S).process gamma zeta beta n ω ≠ ⊤ ∧
      ((S).process (BrownianStoppingRestartAE.finiteTime
        (exits (S).process gamma zeta beta n) ω) ω = gamma ∨
       (S).process (BrownianStoppingRestartAE.finiteTime
        (exits (S).process gamma zeta beta n) ω) ω = beta)) :=
  ae_all_iff.mpr fun n => (starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n).and
    (exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n)

end Actual
end ItoPort.CIRExitTrialCycles
