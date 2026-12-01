import ItoPort.CIRBranchedCycleMarkedMoments
import ItoPort.CIRBranchedCycleShift

/-! # Exact translation of charged branch marks

The signed reward, absolute variation, branch count and duration all refer to
one literal cycle. Translating its finite start preserves each component. The
branch event is compared only after establishing its actual finite exit.
-/

noncomputable section
namespace ItoPort.CIRBranchedMarkShift
open MeasureTheory Set
open CIRBranchedCycleTimes CIRBranchedCycleShift CIRBranchedCycleRewards
open CIRBranchedCycleMarkedMoments CIRIntegrableRegenerativeMarks ThresholdCycleShift
open scoped NNReal Classical

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

private theorem shifted_finite (s : Ω → ℝ≥0) {U V : Ω → WithTop ℝ≥0} {ω : Ω}
    (he : U ω = (s ω : WithTop ℝ≥0) + V ω) (hu : U ω ≠ ⊤) : V ω ≠ ⊤ := by
  intro hv
  exact hu (by rw [he, hv, add_top])

theorem atStop_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (f : ℝ → ℝ) (hf : Continuous f) {U V : Ω → WithTop ℝ≥0} {ω : Ω}
    (he : U ω = (s ω : WithTop ℝ≥0) + V ω) (hv : V ω ≠ ⊤) :
    CIRCycleOccupation.atStop (rate X f) U ω = CIRCycleOccupation.primitive (rate X f) (s ω) ω +
      CIRCycleOccupation.atStop (rate (shift X s) f) V ω := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hv
  have hu : U ω = ((s ω + v : ℝ≥0) : WithTop ℝ≥0) := by rw [he, ← hv, WithTop.coe_add]
  rw [CIRCycleOccupation.atStop_eq_integral, CIRCycleOccupation.atStop_eq_integral,
    hu, ← hv, WithTop.untopD_coe, WithTop.untopD_coe]
  exact CIRCycleOccupation.primitive_add (rate_continuous hX f hf) (s ω) v ω

theorem increment_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (f : ℝ → ℝ) (hf : Continuous f) {U V U' V' : Ω → WithTop ℝ≥0} {ω : Ω}
    (hU : U ω = (s ω : WithTop ℝ≥0) + U' ω)
    (hV : V ω = (s ω : WithTop ℝ≥0) + V' ω) (hfU : U' ω ≠ ⊤) (hfV : V' ω ≠ ⊤) :
    increment X f U V ω = increment (shift X s) f U' V' ω := by
  change CIRCycleOccupation.atStop (rate X f) V ω - CIRCycleOccupation.atStop (rate X f) U ω =
    CIRCycleOccupation.atStop (rate (shift X s) f) V' ω - CIRCycleOccupation.atStop (rate (shift X s) f) U' ω
  rw [atStop_shift hX s f hf hV hfV, atStop_shift hX s f hf hU hfU]
  ring

theorem selectedIncrement_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (fL fU : ℝ → ℝ) (hfL : Continuous fL) (hfU : Continuous fU)
    {U V U' V' : Ω → WithTop ℝ≥0} {A A' : Set Ω} {ω : Ω}
    (hA : ω ∈ A ↔ ω ∈ A')
    (hU : U ω = (s ω : WithTop ℝ≥0) + U' ω)
    (hV : V ω = (s ω : WithTop ℝ≥0) + V' ω) (hfinU : U' ω ≠ ⊤) (hfinV : V' ω ≠ ⊤) :
    selectedIncrement X A fL fU U V ω = selectedIncrement (shift X s) A' fL fU U' V' ω := by
  by_cases h : ω ∈ A
  · simp only [selectedIncrement, indicator_of_mem h, indicator_of_mem (hA.mp h),
      indicator_of_notMem (show ω ∉ Aᶜ from fun hn => hn h),
      indicator_of_notMem (show ω ∉ A'ᶜ from fun hn => hn (hA.mp h)), add_zero]
    exact increment_shift hX s fL hfL hU hV hfinU hfinV
  · have h' : ω ∉ A' := fun hc => h (hA.mpr hc)
    simp only [selectedIncrement, indicator_of_notMem h, indicator_of_notMem h',
      indicator_of_mem (show ω ∈ Aᶜ from h), indicator_of_mem (show ω ∈ A'ᶜ from h'), zero_add]
    exact increment_shift hX s fU hfU hU hV hfinU hfinV

theorem exit_le_waypointFrom (gamma beta dL dU : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    exitFrom X gamma beta τ ω ≤ waypointFrom X gamma beta dL dU τ ω := by
  by_cases h : ω ∈ lowerEventFrom X gamma beta τ
  · rw [waypointFrom, piecewise_eq_of_mem _ _ _ h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  · rw [waypointFrom, piecewise_eq_of_notMem _ _ _ h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

/-- The selected endpoint is preserved on every finite completed cycle. -/
theorem branch_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma z beta dL dU : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : τ ω = (s ω : WithTop ℝ≥0)) (hR : returnFrom X gamma z beta dL dU τ ω ≠ ⊤) :
    ω ∈ lowerEventFrom X gamma beta τ ↔ ω ∈ lowerEvent (shift X s) gamma beta := by
  have hW := ne_top_of_le_ne_top hR
    (ThresholdHittingPolicy.start_le_hitAfterStopping {z} (waypointFrom X gamma beta dL dU τ) ω)
  have hE := ne_top_of_le_ne_top hW (exit_le_waypointFrom gamma beta dL dU τ ω)
  have he := exitFrom_shift hX s gamma beta hτ
  have hv := stoppedValue_shift (X := X) s he (shifted_finite s he hE)
  change stoppedValue X (exitFrom X gamma beta τ) ω = gamma ↔
    stoppedValue (shift X s) (exitTime (shift X s) gamma beta) ω = gamma
  rw [hv]

theorem fromReward_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma z beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hR : returnFrom X gamma z beta dL dU τ ω ≠ ⊤) :
    fromReward X gamma z beta dL dU f τ ω =
      fromReward (shift X s) gamma z beta dL dU f (fun _ => (0 : ℝ≥0)) ω := by
  have hW := ne_top_of_le_ne_top hR
    (ThresholdHittingPolicy.start_le_hitAfterStopping {z} (waypointFrom X gamma beta dL dU τ) ω)
  have hE := ne_top_of_le_ne_top hW (exit_le_waypointFrom gamma beta dL dU τ ω)
  have he := exitFrom_shift hX s gamma beta hτ
  have hw := waypointFrom_shift hX s gamma beta dL dU hτ
  have hr := returnFrom_shift hX s gamma z beta dL dU hτ
  have heF := shifted_finite s he hE
  have hwF := shifted_finite s hw hW
  have hrF := shifted_finite s hr hR
  have hzero : τ ω = (s ω : WithTop ℝ≥0) + ((0 : ℝ≥0) : WithTop ℝ≥0) := hτ.trans (add_zero _).symm
  have ha := branch_shift hX s gamma z beta dL dU hτ hR
  have h0 := increment_shift hX s (f 0) (hf 0)
    (U' := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) hzero he WithTop.coe_ne_top heF
  have h1 := selectedIncrement_shift hX s (f 1) (f 2) (hf 1) (hf 2) ha he hw heF hwF
  have h2 := selectedIncrement_shift hX s (f 3) (f 4) (hf 3) (hf 4) ha hw hr hwF hrF
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2

theorem fromMark_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma z beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    (cL cU : ℕ) (cost : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : τ ω = (s ω : WithTop ℝ≥0)) (hR : returnFrom X gamma z beta dL dU τ ω ≠ ⊤) :
    fromMark X gamma z beta dL dU f cL cU cost τ ω =
      fromMark (shift X s) gamma z beta dL dU f cL cU cost (fun _ => (0 : ℝ≥0)) ω := by
  have ha := branch_shift hX s gamma z beta dL dU hτ hR
  have hN : branchCount (lowerEventFrom X gamma beta τ) cL cU ω =
      branchCount (lowerEvent (shift X s) gamma beta) cL cU ω := by
    by_cases h : ω ∈ lowerEventFrom X gamma beta τ
    · simp [branchCount, h, ha.mp h]
    · have h' : ω ∉ lowerEvent (shift X s) gamma beta := fun hc => h (ha.mpr hc)
      simp [branchCount, h, h']
  have hY := fromReward_shift hX s gamma z beta dL dU f hf hτ hR
  have hV := fromReward_shift hX s gamma z beta dL dU (fun i y => |f i y|)
    (fun i => (hf i).abs) hτ hR
  have hL := return_duration_shift hX s gamma z beta dL dU hτ hR
  have hτr : StoppingTimeFiniteMean.realTime τ ω = (s ω : ℝ) :=
    congrArg (fun t : WithTop ℝ≥0 => ((t.untopD 0 : ℝ≥0) : ℝ)) hτ
  have h0 : StoppingTimeFiniteMean.realTime (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) ω = 0 := rfl
  apply Prod.ext
  · change StoppingTimeFiniteMean.realTime (returnFrom X gamma z beta dL dU τ) ω -
      StoppingTimeFiniteMean.realTime τ ω =
        StoppingTimeFiniteMean.realTime (returnTime (shift X s) gamma z beta dL dU) ω -
          StoppingTimeFiniteMean.realTime (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) ω
    rw [hτr, h0, sub_zero]
    exact hL
  · exact Prod.ext (congrArg₂ (fun y n => y - cost*n) hY hN)
      (congrArg₂ (fun v n => v + |cost| * n) hV hN)

end ItoPort.CIRBranchedMarkShift
