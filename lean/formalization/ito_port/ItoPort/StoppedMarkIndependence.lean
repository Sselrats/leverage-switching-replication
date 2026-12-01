import ItoPort.FilteredBrownianFuture
import Mathlib.Probability.Process.Stopping

/-!
# Independent marks completed at ordered stopping times

The first mark may encode an entry segment. Every subsequent mark is assumed
independent of the stopped past before that segment, and measurable in the
stopped past at its completion. These actual past/current independence facts
imply joint independence of the whole mark family, including the entry mark.
No independence condition on the entry mark itself is needed.
-/

noncomputable section
namespace ItoPort.StoppedMarkIndependence
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ}
    {R : ℕ → Ω → WithTop ℝ≥0} (hR : ∀ n, IsStoppingTime 𝓕 (R n))
    {X : ℕ → Ω → E}

/-- A mark measurable when it is completed is ambient measurable. -/
theorem measurable (hm : ∀ n, Measurable[(hR n).measurableSpace] (X n)) (n : ℕ) :
    Measurable (X n) :=
  (hm n).mono (hR n).measurableSpace_le le_rfl

/-- All earlier completed marks are measurable at the current stopping time. -/
theorem past_le (hmono : ∀ ω, Monotone (fun n => R n ω))
    (hm : ∀ n, Measurable[(hR n).measurableSpace] (X n)) (n : ℕ) :
    (⨆ j < n + 1, MeasurableSpace.comap (X j) inferInstance) ≤
      (hR n).measurableSpace := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact (hm j).comap_le.trans
    ((hR j).measurableSpace_mono (hR n) fun ω => hmono ω (Nat.le_of_lt_succ hj))

/-- Sequential independence from the actual stopped past gives joint
independence. Zero-duration segments and coincident stopping times are allowed. -/
theorem iIndepFun_of_indep_past
    (hmono : ∀ ω, Monotone (fun n => R n ω))
    (hm : ∀ n, Measurable[(hR n).measurableSpace] (X n))
    (hi : ∀ n, Indep (hR n).measurableSpace
      (MeasurableSpace.comap (X (n + 1)) inferInstance) μ) :
    iIndepFun X μ := by
  apply (iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).2
  apply FilteredBrownianFuture.iIndep_of_indep_past
  intro n
  cases n with
  | zero => simpa using (indep_bot_right (MeasurableSpace.comap (X 0) inferInstance) (μ := μ))
  | succ n =>
    apply (Indep_iff _ _ μ).2
    intro s t hs ht
    exact (Indep_iff _ _ μ).1 (hi n).symm s t hs (past_le hR hmono hm n _ ht)

end ItoPort.StoppedMarkIndependence
