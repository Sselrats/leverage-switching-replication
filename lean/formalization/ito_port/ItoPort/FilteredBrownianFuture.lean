import ItoPort.FilteredBrownianBridge
import Mathlib.Data.Finset.Max
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.Probability.Independence.BoundedContinuousFunction

/-!
# Whole future independence in a supplied Brownian filtration

The filtered Brownian record gives independence of one future increment.
Ordered finite increment families are first shown jointly independent of the
supplied past sigma-algebra. Summation and the cylinder sigma-algebra then
recover the entire future increment process, without reducing the filtration
to the natural Brownian filtration.
-/

noncomputable section
namespace ItoPort.FilteredBrownianFuture
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators BoundedContinuousFunction

/-- Sequential independence from all earlier sigma-algebras implies joint
independence. The finite intersection proof removes the largest index. -/
theorem iIndep_of_indep_past {ι Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ι → MeasurableSpace Ω)
    (h : ∀ i, Indep (m i) (⨆ j < i, m j) μ) : iIndep m μ := by
  classical
  apply (iIndep_iff m μ).2
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro f hf; simp
  | insert a S hmax ih =>
    intro f hf
    have hnot : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hfS : ∀ j ∈ S, MeasurableSet[m j] (f j) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hmS : MeasurableSet[⨆ j < a, m j] (⋂ j ∈ S, f j) := by
      apply S.measurableSet_biInter
      intro j hj
      have hle : m j ≤ ⨆ k < a, m k :=
        le_iSup_of_le j (le_iSup_of_le (hmax j hj) le_rfl)
      exact hle _ (hfS j hj)
    have he := (Indep_iff _ _ μ).1 (h a) (f a) (⋂ j ∈ S, f j)
      (hf a (Finset.mem_insert_self _ _)) hmS
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot, he, ih hfS]

section Deterministic
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)

private abbrev incrementSpaces {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) :
    Fin (n + 1) → MeasurableSpace Ω :=
  Fin.cases (𝓕 s) (fun i => MeasurableSpace.comap
    (fun ω => B (t i.succ) ω - B (t i.castSucc) ω) inferInstance)

include hB

omit [IsProbabilityMeasure μ] in
private theorem increment_measurable {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) (i : Fin n) :
    Measurable[𝓕 (t i.succ)] (fun ω => B (t i.succ) ω - B (t i.castSucc) ω) :=
  (hB.stronglyAdapted (t i.succ)).measurable.sub
    ((hB.stronglyAdapted (t i.castSucc)).mono (𝓕.mono (ht (Fin.castSucc_le_succ i)))).measurable

private theorem incrementSpaces_iIndep {n : ℕ} (s : ℝ≥0)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (hs : s ≤ t 0) :
    iIndep (incrementSpaces (B := B) (𝓕 := 𝓕) s t) μ := by
  apply iIndep_of_indep_past
  refine Fin.cases ?_ (fun i => ?_)
  · have he : (⨆ j < (0 : Fin (n + 1)), incrementSpaces (B := B) (𝓕 := 𝓕) s t j) = ⊥ := by simp
    rw [he]
    exact indep_bot_right _
  · apply indep_of_indep_of_le_right (hB.indep (t i.castSucc) (t i.succ)
      (ht (Fin.castSucc_le_succ i)))
    apply iSup₂_le
    intro j hj
    revert hj
    refine Fin.cases ?_ (fun l hl => ?_) j
    · intro _
      exact 𝓕.mono (hs.trans (ht (Fin.zero_le _)))
    · have hval : l.val < i.val := Fin.lt_def.mp (Fin.succ_lt_succ_iff.mp hl)
      have hli : l.succ ≤ i.castSucc := by
        simpa only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt hval
      exact (increment_measurable hB t ht l).comap_le.trans (𝓕.mono (ht hli))

/-- A whole finite vector of successive future increments is independent
of the original supplied filtration at the starting time. -/
theorem indep_increment_vector {n : ℕ} (s : ℝ≥0)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (hs : s ≤ t 0) :
    Indep (𝓕 s) (MeasurableSpace.comap
      (fun ω (i : Fin n) => B (t i.succ) ω - B (t i.castSucc) ω) inferInstance) μ := by
  let m := incrementSpaces (B := B) (𝓕 := 𝓕) s t
  have hm : ∀ i, m i ≤ mΩ := by
    refine Fin.cases (𝓕.le s) (fun i => ?_)
    exact (increment_measurable hB t ht i).comap_le.trans (𝓕.le _)
  have hi : iIndep m μ := incrementSpaces_iIndep hB s t ht hs
  have hd : Disjoint ({0} : Set (Fin (n + 1))) {i | 0 < i} := by
    rw [Set.disjoint_left]
    intro i hi0 hiPos
    exact (lt_irrefl (0 : Fin (n + 1))) (Set.mem_singleton_iff.mp hi0 ▸ hiPos)
  have hh := indep_iSup_of_disjoint hm hi hd
  apply indep_of_indep_of_le hh
  · exact le_iSup_of_le 0 (le_iSup_of_le (Set.mem_singleton 0) le_rfl)
  · rw [MeasurableSpace.comap_process_pi]
    apply iSup_le
    intro i
    exact le_iSup_of_le i.succ (le_iSup_of_le (by simp : (0 : Fin (n + 1)) < i.succ) le_rfl)



/-- The actual deterministic future increment process. -/
def future (s : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := B (s + t) ω - B s ω

omit [IsProbabilityMeasure μ] in
theorem future_measurable (s t : ℝ≥0) : Measurable (future (B := B) s t) :=
  (FilteredBrownianBridge.measurable hB (s + t)).sub (FilteredBrownianBridge.measurable hB s)

/-- Every finite evaluation vector of the future is independent of the
supplied past, obtained by summing the genuine independent increments. -/
theorem indep_future_vector (s : ℝ≥0) (I : Finset ℝ≥0) :
    Indep (𝓕 s) (MeasurableSpace.comap
      (fun ω (i : I) => future (B := B) s i ω) inferInstance) μ := by
  classical
  let t : Fin (I.card + 1) → ℝ≥0 := Fin.cases s (fun i => s + ↑(I.orderIsoOfFin rfl i))
  have ht : Monotone t := by
    intro i j hij
    revert j
    refine Fin.cases (fun j _ => ?_) (fun k j hkj => ?_) i
    · refine Fin.cases (le_refl s) (fun l => ?_) j
      exact le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ _)
    · revert hkj
      refine Fin.cases (fun h => False.elim (by simp at h)) (fun l h => ?_) j
      simpa only [t, Fin.cases_succ, add_comm] using
        add_le_add_left (show (↑(I.orderIsoOfFin rfl k) : ℝ≥0) ≤
          ↑(I.orderIsoOfFin rfl l) from (I.orderIsoOfFin rfl).monotone (Fin.succ_le_succ_iff.mp h)) s
  have hi := indep_increment_vector hB s t ht le_rfl
  let V : Ω → Fin I.card → ℝ := fun ω i => B (t i.succ) ω - B (t i.castSucc) ω
  let S : (Fin I.card → ℝ) → (I → ℝ) :=
    fun v i => ∑ j ≤ (I.orderIsoOfFin rfl).symm i, v j
  have hS : Measurable S := by unfold S; fun_prop
  have he : (fun ω (i : I) => future (B := B) s i ω) = S ∘ V := by
    funext ω i
    change B (s + i) ω - B s ω =
      ∑ j ≤ (I.orderIsoOfFin rfl).symm i, (B (t j.succ) ω - B (t j.castSucc) ω)
    rw [Fin.sum_Iic_sub _ (fun j => B (t j) ω)]
    change B (s + (i : ℝ≥0)) ω - B s ω =
      B (s + (↑((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm i)) : ℝ≥0)) ω - B s ω
    rw [(I.orderIsoOfFin rfl).apply_symm_apply i]
  rw [he]
  apply indep_of_indep_of_le_right hi
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hS.comap_le

/-- The whole future process is independent of the supplied past sigma-algebra. -/
theorem indep_future (s : ℝ≥0) :
    Indep (𝓕 s) (MeasurableSpace.comap (fun ω t => future (B := B) s t ω) inferInstance) μ := by
  apply indep_comap_process_of_bcf (𝓕.le s) (fun t => (future_measurable hB s t).aemeasurable)
  intro A hA I f
  exact (indep_future_vector hB s I).setIntegral_eq_mul (𝓕.le s)
    (Measurable.of_eval fun _ => future_measurable hB s _).aemeasurable hA
    f.continuous.measurable.aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
/-- The genuine whole-function future law, on the canonical path product space. -/
theorem future_hasLaw (s : ℝ≥0) :
    HasLaw (fun ω t => future (B := B) s t ω) gaussianLimit μ :=
  (hB.toIsPreBrownianReal.shift s).hasLaw_gaussianLimit
    (Measurable.of_eval fun t => future_measurable hB s t).aemeasurable

/-- Bounded continuous finite-vector tests factor against every supplied-past
measurable event, with a time-independent canonical Brownian expectation. -/
theorem setIntegral_future (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun i => future (B := B) s i ω) ∂μ) =
      μ.real A * ∫ w, f (fun i => w i) ∂gaussianLimit := by
  rw [(indep_future_vector hB s I).setIntegral_eq_mul (𝓕.le s)
    (Measurable.of_eval fun _ => future_measurable hB s _).aemeasurable hA
    f.continuous.measurable.aestronglyMeasurable]
  congr 1
  exact (future_hasLaw hB s).integral_comp (f := fun w => f (fun i => w i))
    (f.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (i : ℝ≥0))).aestronglyMeasurable

end Deterministic
end ItoPort.FilteredBrownianFuture
