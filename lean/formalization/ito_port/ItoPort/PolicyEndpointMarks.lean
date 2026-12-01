import ItoPort.SequentialHoldingReward

/-! # Actual policy marks in the stopped past

The count and completed holding rewards are constructed from the indexed
stopping times and their stopped-past labels. Localizing each label to the
event that it has already occurred, and capping its reward primitives at the
terminal stopping time, makes every summand measurable in that terminal past.
At a finite actual intervention endpoint the sum is the literal policy reward.
Infinite endpoints are assigned the explicit zero-count representative.
-/
noncomputable section
namespace ItoPort.PolicyEndpointMarks
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal BigOperators

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} [Fintype Label] [DecidableEq Label]
  [MeasurableSpace Label] [MeasurableSingletonClass Label]

/-- Actual positive-index count at a finite stopping endpoint, zero at infinity. -/
def count (τ : ℕ → Ω → WithTop ℝ≥0) (R : Ω → WithTop ℝ≥0) (ω : Ω) : ℕ :=
  ({n : ℕ | 1 ≤ n ∧ τ n ω ≤ R ω ∧ R ω ≠ ⊤} : Set ℕ).ncard

theorem count_eq {τ : ℕ → Ω → WithTop ℝ≥0} {R : Ω → WithTop ℝ≥0}
    {ω : Ω} {T : ℝ≥0} (hR : R ω = (T : WithTop ℝ≥0)) :
    count τ R ω = SwitchingCount.count τ T ω := by
  simp only [count, SwitchingCount.count, SwitchingCount.indices, hR,
    WithTop.coe_ne_top, ne_eq, not_false_eq_true, and_true]

theorem count_measurable {τ : ℕ → Ω → WithTop ℝ≥0} {R : Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) (hR : IsStoppingTime 𝓕 R) :
    Measurable[hR.measurableSpace] (count τ R) := by
  let : MeasurableSpace Ω := hR.measurableSpace
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOfPred.mp
  change MeasurableSet {ω | 1 ≤ n ∧ τ n ω ≤ R ω ∧ R ω ≠ ⊤}
  by_cases hn : 1 ≤ n
  · have ht : MeasurableSet[hR.measurableSpace] {ω | R ω ≠ ⊤} :=
      ((measurableSet_singleton ⊤).preimage hR.measurable).compl
    simp only [hn, true_and]
    exact (IsStoppingTime.measurableSet_stopping_time_le (hτ n) hR).inter ht
  · simp [hn]

/-- The already chosen label, with a fixed harmless label before its event. -/
def labelBefore (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (R : Ω → WithTop ℝ≥0) (default : Label) (j : ℕ) (ω : Ω) : Label :=
  if τ j ω ≤ R ω then ι j ω else default

omit [Fintype Label] [DecidableEq Label] [MeasurableSingletonClass Label] in
theorem labelBefore_measurable {τ : ℕ → Ω → WithTop ℝ≥0} {ι : ℕ → Ω → Label}
    {R : Ω → WithTop ℝ≥0} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n))
    (hι : ∀ n, Measurable[(hτ n).measurableSpace] (ι n))
    (hR : IsStoppingTime 𝓕 R) (default : Label) (j : ℕ) :
    Measurable[hR.measurableSpace] (labelBefore τ ι R default j) := by
  classical
  intro s hs
  have hloc : MeasurableSet[hR.measurableSpace]
      ((ι j ⁻¹' s) ∩ {ω | τ j ω ≤ R ω}) :=
    ((hτ j).measurableSet_min_iff hR _).mp
      ((hτ j).measurableSet_inter_le hR _ (hι j hs)) |>.2
  have hevent := IsStoppingTime.measurableSet_stopping_time_le (hτ j) hR
  have he : (labelBefore τ ι R default j) ⁻¹' s =
      ((ι j ⁻¹' s) ∩ {ω | τ j ω ≤ R ω}) ∪
        (if default ∈ s then {ω | τ j ω ≤ R ω}ᶜ else ∅) := by
    ext ω
    by_cases hle : τ j ω ≤ R ω <;> simp [labelBefore, hle]
  rw [he]
  split_ifs
  · exact hloc.union hevent.compl
  · simpa using hloc

/-- A completed candidate holding increment, capped at the stopping horizon. -/
def increment (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (L : Label → ℝ≥0 → Ω → ℝ) (R : Ω → WithTop ℝ≥0)
    (default : Label) (j : ℕ) (ω : Ω) : ℝ :=
  CIRCycleOccupation.atStop (L (labelBefore τ ι R default j ω)) (τ (j+1) ⊓ R) ω -
    CIRCycleOccupation.atStop (L (labelBefore τ ι R default j ω)) (τ j ⊓ R) ω

omit [DecidableEq Label] in
theorem increment_measurable {τ : ℕ → Ω → WithTop ℝ≥0} {ι : ℕ → Ω → Label}
    {L : Label → ℝ≥0 → Ω → ℝ} {R : Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n))
    (hι : ∀ n, Measurable[(hτ n).measurableSpace] (ι n))
    (hL : ∀ i, StronglyAdapted 𝓕 (L i))
    (hcont : ∀ i ω, Continuous (fun t => L i t ω))
    (hR : IsStoppingTime 𝓕 R) (default : Label) (j : ℕ) :
    Measurable[hR.measurableSpace] (increment τ ι L R default j) := by
  have hm (k : ℕ) (i : Label) : Measurable[hR.measurableSpace]
      (CIRCycleOccupation.atStop (L i) (τ k ⊓ R)) :=
    (CIRCycleOccupation.atStop_measurable (hL i) (hcont i) ((hτ k).min hR)).mono
      (((hτ k).min hR).measurableSpace_mono hR (fun _ => min_le_right _ _)) le_rfl
  have hv (k : ℕ) : Measurable[hR.measurableSpace] (fun ω =>
      CIRCycleOccupation.atStop (L (labelBefore τ ι R default j ω)) (τ k ⊓ R) ω) :=
    (measurable_from_prod_countable_right
      (f := fun z : Label × Ω => CIRCycleOccupation.atStop (L z.1) (τ k ⊓ R) z.2) (hm k)).comp
      ((labelBefore_measurable hτ hι hR default j).prodMk measurable_id)
  exact (hv (j+1)).sub (hv j)

/-- The literal completed indexed holding sum, with measurable zero extension. -/
def completedReward (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (L : Label → ℝ≥0 → Ω → ℝ) (R : Ω → WithTop ℝ≥0)
    (default : Label) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (count τ R ω), increment τ ι L R default j ω

omit [DecidableEq Label] in
theorem completedReward_measurable {τ : ℕ → Ω → WithTop ℝ≥0}
    {ι : ℕ → Ω → Label} {L : Label → ℝ≥0 → Ω → ℝ} {R : Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n))
    (hι : ∀ n, Measurable[(hτ n).measurableSpace] (ι n))
    (hL : ∀ i, StronglyAdapted 𝓕 (L i))
    (hcont : ∀ i ω, Continuous (fun t => L i t ω))
    (hR : IsStoppingTime 𝓕 R) (default : Label) :
    Measurable[hR.measurableSpace] (completedReward τ ι L R default) := by
  have hm (n : ℕ) : Measurable[hR.measurableSpace]
      (fun ω => ∑ j ∈ Finset.range n, increment τ ι L R default j ω) :=
    Finset.measurable_sum _ fun j _ => increment_measurable hτ hι hL hcont hR default j
  exact (measurable_from_prod_countable_right
    (f := fun z : ℕ × Ω => ∑ j ∈ Finset.range z.1, increment τ ι L R default j z.2) hm).comp
    ((count_measurable hτ hR).prodMk measurable_id)

/-- At an actual intervention endpoint the measurable completed sum is the
original counted policy's genuine time integral, including zero-time switches. -/
theorem completedReward_eq_integral {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (L : Label → ℝ≥0 → Ω → ℝ)
    (R : Ω → WithTop ℝ≥0) (default : Label) {ω : Ω}
    (hzero : τ 0 ω = 0) (hmono : Monotone (fun n => τ n ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) {N : ℕ} {T : ℝ≥0}
    (hR : R ω = (T : WithTop ℝ≥0)) (hT : τ N ω = (T : WithTop ℝ≥0))
    (hcount : SwitchingCount.count τ T ω = N)
    (hp : Measurable (fun t => SwitchingLabel.process τ ι t ω))
    (hL : ∀ i, Integrable (fun t => L i t ω) (timeMeasure_T T)) :
    completedReward τ ι L R default ω =
      ∫ t, L (SwitchingLabel.process τ ι t ω) t ω ∂timeMeasure_T T := by
  rw [SequentialHoldingReward.integral_process_at_event ι L hzero hmono hnoacc N T hT hcount hp hL]
  unfold completedReward
  rw [count_eq hR, hcount]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j+1 ≤ N := Finset.mem_range.mp hj
  have hle (k : ℕ) (hk : k ≤ N) : τ k ω ≤ R ω := by
    rw [hR, ← hT]
    exact hmono hk
  have hlabel : labelBefore τ ι R default j ω = ι j ω :=
    ite_eq_left (hle j (Nat.le_trans (Nat.le_succ j) hjN))
  simp only [increment, hlabel, CIRCycleOccupation.atStop_eq_integral,
    Pi.inf_apply, min_eq_left (hle (j+1) hjN),
    min_eq_left (hle j (Nat.le_trans (Nat.le_succ j) hjN)), CIRCycleOccupation.primitive]

end ItoPort.PolicyEndpointMarks
