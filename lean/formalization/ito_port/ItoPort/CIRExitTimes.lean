import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-!
# Actual exit times of continuous adapted state processes

The exit time from `(a,b)` is the first hitting time of the closed complement
`(-∞,a] ∪ [b,∞)`. Continuity makes the first finite hit attained. Measurability
of the path restricted to `[0,T]`, with its compact-open topology, proves the
stopping-time property for any filtration; no right-continuity hypothesis on
the filtration is needed.

These statements construct exit times of a supplied continuous adapted process.
They do not construct the process or assert any stochastic differential equation.
-/

noncomputable section

namespace ItoPort.CIRExitTimes

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- Closed target for exit from the open interval `(a,b)`. -/
def boundaryTarget (a b : ℝ) : Set ℝ := Iic a ∪ Ici b

theorem mem_boundaryTarget {a b x : ℝ} :
    x ∈ boundaryTarget a b ↔ x ≤ a ∨ b ≤ x := Iff.rfl

theorem not_mem_boundaryTarget {a b x : ℝ} :
    x ∉ boundaryTarget a b ↔ x ∈ Ioo a b := by
  simp only [boundaryTarget, mem_union, mem_Iic, mem_Ici, not_or, not_le, mem_Ioo]

theorem boundaryTarget_isClosed (a b : ℝ) : IsClosed (boundaryTarget a b) :=
  isClosed_Iic.union isClosed_Ici

/-- The actual first time the state exits `(a,b)`, with infinity when no exit occurs. -/
def exitTime (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter X (boundaryTarget a b) 0

theorem inside_before_exit {a b : ℝ} {t : ℝ≥0} {ω : Ω}
    (ht : (t : WithTop ℝ≥0) < exitTime a b X ω) : X t ω ∈ Ioo a b := by
  apply not_mem_boundaryTarget.mp
  exact notMem_of_lt_hittingAfter ht bot_le

/-- Every finite first exit actually belongs to the closed target. -/
theorem finite_exit_mem {a b : ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    {t : ℝ≥0} {ω : Ω} (ht : exitTime a b X ω = (t : WithTop ℝ≥0)) :
    X t ω ∈ boundaryTarget a b := by
  classical
  have hex : ∃ s : ℝ≥0, 0 ≤ s ∧ X s ω ∈ boundaryTarget a b := by
    by_contra hn
    simp only [exitTime, hittingAfter, ite_eq_right hn] at ht
    exact WithTop.top_ne_coe ht
  have hclosed : IsClosed {s : ℝ≥0 | 0 ≤ s ∧ X s ω ∈ boundaryTarget a b} :=
    isClosed_Ici.inter ((boundaryTarget_isClosed a b).preimage (hcont ω))
  have hinf := hclosed.csInf_mem hex (show BddBelow
      {s : ℝ≥0 | 0 ≤ s ∧ X s ω ∈ boundaryTarget a b} from
    ⟨0, fun _ _ => bot_le⟩)
  have heq : sInf {s : ℝ≥0 | 0 ≤ s ∧ X s ω ∈ boundaryTarget a b} = t := by
    apply WithTop.coe_injective
    simpa only [exitTime, hittingAfter, ite_eq_left hex] using ht
  exact heq ▸ hinf.2

/-- Finite-horizon exit is equivalent to the existence of an actual hit by that horizon. -/
theorem exitTime_le_iff {a b : ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    (T : ℝ≥0) (ω : Ω) :
    exitTime a b X ω ≤ (T : WithTop ℝ≥0) ↔
      ∃ s : ℝ≥0, s ≤ T ∧ X s ω ∈ boundaryTarget a b := by
  constructor
  · intro ht
    have hn : exitTime a b X ω ≠ ⊤ := by
      intro h
      rw [h] at ht
      exact WithTop.not_top_le_coe T ht
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn
    refine ⟨s, ?_, finite_exit_mem hcont hs.symm⟩
    rw [← hs] at ht
    exact WithTop.coe_le_coe.mp ht
  · rintro ⟨s, hs, hout⟩
    exact (hittingAfter_le_of_mem bot_le hout).trans (WithTop.coe_le_coe.mpr hs)

/-- The continuous sample path restricted to a fixed compact time window. -/
def windowPath (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (ω : Ω) :
    C(Icc (0 : ℝ≥0) T, ℝ) :=
  ⟨fun s => X s ω, (hcont ω).comp continuous_subtype_val⟩

theorem windowPath_measurable (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    Measurable[𝓕 T] (windowPath hcont T) := by
  let : MeasurableSpace Ω := 𝓕 T
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  exact (hX s).measurable.mono (𝓕.mono s.property.2) le_rfl

/-- Continuous adapted paths have stopping exit times from open intervals.
The proof uses compact-open path measurability rather than right continuity of the filtration. -/
theorem exitTime_isStoppingTime (a b : ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) : IsStoppingTime 𝓕 (exitTime a b X) := by
  intro T
  have hin : MeasurableSet[𝓕 T]
      {ω | ∀ s : Icc (0 : ℝ≥0) T, X s ω ∈ Ioo a b} := by
    have hopen : IsOpen {f : C(Icc (0 : ℝ≥0) T, ℝ) | MapsTo f univ (Ioo a b)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo
    convert hopen.measurableSet.preimage (windowPath_measurable hX hcont T) using 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, MapsTo, mem_univ, true_implies, windowPath]
    exact ⟨fun h s => h s, fun h s => @h s⟩
  convert hin.compl using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, not_forall]
  rw [exitTime_le_iff hcont]
  constructor
  · rintro ⟨s, hs, hout⟩
    exact ⟨⟨s, bot_le, hs⟩, fun hi => (not_mem_boundaryTarget.mpr hi) hout⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, s.property.2, Classical.not_not.mp
      (fun hout => hs (not_mem_boundaryTarget.mp hout))⟩

/-- Expanding the interval can only delay its first exit. -/
theorem exitTime_mono {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) (ω : Ω) :
    exitTime a b X ω ≤ exitTime c d X ω := by
  apply hittingAfter_apply_anti X 0 ω
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl (hx.trans hca)
  · exact Or.inr (hbd.trans hx)

/-- Until and including the first exit, a continuous path stays in the closed interval. -/
theorem state_mem_Icc_until_exit {a b : ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    {t : ℝ≥0} {ω : Ω} (hinit : X 0 ω ∈ Icc a b)
    (ht : (t : WithTop ℝ≥0) ≤ exitTime a b X ω) : X t ω ∈ Icc a b := by
  by_cases ht0 : t = 0
  · simpa only [ht0] using hinit
  have hpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht0)
  have hc : IsClosed {s : ℝ≥0 | X s ω ∈ Icc a b} :=
    isClosed_Icc.preimage (hcont ω)
  have hsub : Iio t ⊆ {s : ℝ≥0 | X s ω ∈ Icc a b} := by
    intro s hs
    have hi := inside_before_exit ((WithTop.coe_lt_coe.mpr hs).trans_le ht)
    exact ⟨hi.1.le, hi.2.le⟩
  apply closure_minimal hsub hc
  rw [closure_Iio' (α := ℝ≥0) ⟨0, hpos⟩]
  exact (show t ≤ t from le_rfl)

/-- A finite exit from an initially interior state lands on one of the two endpoints. -/
theorem finite_exit_boundary {a b : ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    {t : ℝ≥0} {ω : Ω} (hinit : X 0 ω ∈ Ioo a b)
    (ht : exitTime a b X ω = (t : WithTop ℝ≥0)) : X t ω = a ∨ X t ω = b := by
  have hi := state_mem_Icc_until_exit hcont ⟨hinit.1.le, hinit.2.le⟩ (le_of_eq ht.symm)
  rcases finite_exit_mem hcont ht with hl | hr
  · exact Or.inl (le_antisymm hl hi.1)
  · exact Or.inr (le_antisymm hi.2 hr)

/-- The actual process stopped at its first exit. -/
def stoppedState (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess X (exitTime a b X)

theorem stoppedState_eq_of_exit_eq {a b : ℝ} {s : ℝ≥0} {ω : Ω}
    (hs : exitTime a b X ω = (s : WithTop ℝ≥0)) (T : ℝ≥0) :
    stoppedState a b X T ω = X (min T s) ω := by
  simp only [stoppedState, stoppedProcess, hs, ← WithTop.coe_min, WithTop.untopA,
    WithTop.untopD_coe]

theorem stoppedState_eq_of_exit_top {a b : ℝ} {ω : Ω}
    (hs : exitTime a b X ω = ⊤) (T : ℝ≥0) : stoppedState a b X T ω = X T ω := by
  simp only [stoppedState, stoppedProcess, hs, min_eq_left le_top, WithTop.untopA,
    WithTop.untopD_coe]

/-- The actual stopped process takes values in the compact localization interval. -/
theorem stoppedState_mem_Icc {a b : ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    {ω : Ω} (hinit : X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    stoppedState a b X T ω ∈ Icc a b := by
  by_cases ht : exitTime a b X ω = ⊤
  · rw [stoppedState_eq_of_exit_top ht]
    exact state_mem_Icc_until_exit hcont hinit (by rw [ht]; exact le_top)
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [stoppedState_eq_of_exit_eq hs.symm]
    apply state_mem_Icc_until_exit hcont hinit
    rw [← hs]
    exact WithTop.coe_le_coe.mpr (min_le_right _ _)

/-- On the finite-horizon exit event, the stopped state is exactly an endpoint. -/
theorem stoppedState_boundary_of_exit_le {a b : ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω ∈ Ioo a b) {T : ℝ≥0}
    (ht : exitTime a b X ω ≤ (T : WithTop ℝ≥0)) :
    stoppedState a b X T ω = a ∨ stoppedState a b X T ω = b := by
  have hn : exitTime a b X ω ≠ ⊤ := by
    intro h
    rw [h] at ht
    exact WithTop.not_top_le_coe T ht
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn
  have hst : s ≤ T := WithTop.coe_le_coe.mp (hs ▸ ht)
  rw [stoppedState_eq_of_exit_eq hs.symm, min_eq_right hst]
  exact finite_exit_boundary hcont hinit hs.symm

theorem stoppedState_pos {a b : ℝ} (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω ∈ Icc a b) (T : ℝ≥0) : 0 < stoppedState a b X T ω :=
  ha.trans_le (stoppedState_mem_Icc hcont hinit T).1

/-- Adaptedness is inherited by the actual stopped state. -/
theorem stoppedState_stronglyAdapted (a b : ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    StronglyAdapted 𝓕 (stoppedState a b X) :=
  hX.stoppedProcess hcont (exitTime_isStoppingTime a b hX hcont)

/-- Stopping a continuous path at the constructed exit preserves continuity. -/
theorem stoppedState_continuous (a b : ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    Continuous (fun t => stoppedState a b X t ω) := by
  by_cases ht : exitTime a b X ω = ⊤
  · have heq : (fun t => stoppedState a b X t ω) = (fun t => X t ω) :=
      funext (stoppedState_eq_of_exit_top ht)
    rw [heq]
    exact hcont ω
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
    have heq : (fun t => stoppedState a b X t ω) = (fun t => X (min t s) ω) :=
      funext (stoppedState_eq_of_exit_eq hs.symm)
    rw [heq]
    exact (hcont ω).comp (continuous_id.min continuous_const)

end ItoPort.CIRExitTimes

end
