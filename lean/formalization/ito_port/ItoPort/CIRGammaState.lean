import ItoPort.CIRFeller
import ItoPort.CIRGreenOccupation

/-!
# Gamma law and Green rewards on the positive state subtype

The law is the original Gamma measure transported to positive states. The
measurable projection changes no positive state. Its bounded test lift need
not be continuous at zero; continuity is asserted only after composition
with an actual continuous positive path. The two Green reward means add to
the actual reciprocal-flux duration times the Gamma test mean.
-/

noncomputable section
namespace ItoPort.CIRGammaState
open Switching MeasureTheory Set
open CIRFeller
open scoped Topology NNReal ENNReal BoundedContinuousFunction

def project (y : ℝ) : State :=
  ⟨if 0 < y then y else 1, by split_ifs with h <;> positivity⟩

theorem project_of_pos {y : ℝ} (hy : 0 < y) : project y = ⟨y, hy⟩ := by
  apply Subtype.ext
  exact ite_eq_left hy

theorem project_measurable : Measurable project := by
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_id measurable_const).subtype_mk

def lift (f : State →ᵇ ℝ) (y : ℝ) : ℝ := f (project y)

theorem lift_eq (f : State →ᵇ ℝ) (x : State) : lift f x = f x := by
  rw [lift, project_of_pos x.property]

theorem lift_measurable (f : State →ᵇ ℝ) : Measurable (lift f) :=
  f.continuous.measurable.comp project_measurable

theorem lift_norm_le (f : State →ᵇ ℝ) (y : ℝ) : ‖lift f y‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

theorem lift_comp_continuous {A : Type*} [TopologicalSpace A]
    (f : State →ᵇ ℝ) {X : A → ℝ} (hX : Continuous X) (hpos : ∀ a, 0 < X a) :
    Continuous (fun a => lift f (X a)) := by
  have he : (fun a => lift f (X a)) = fun a => f ⟨X a, hpos a⟩ := by
    funext a
    exact congrArg f (project_of_pos (hpos a))
  rw [he]
  exact f.continuous.comp (hX.subtype_mk hpos)

def law (F : ℝ) : Measure State := (GammaMeasure.law F).map project

theorem law_isProbabilityMeasure {F : ℝ} (hF : 1 < F) : IsProbabilityMeasure (law F) := by
  let := GammaMeasure.law_isProbabilityMeasure hF
  unfold law
  infer_instance

theorem integral_law (F : ℝ) (f : State →ᵇ ℝ) :
    (∫ x, f x ∂law F) = ∫ y, lift f y ∂GammaMeasure.law F := by
  exact integral_map project_measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable

/-- Mapping back to the real line recovers exactly the original Gamma law. -/
theorem map_coe_law (F : ℝ) : (law F).map (fun x : State => (x : ℝ)) = GammaMeasure.law F := by
  rw [law, Measure.map_map measurable_subtype_coe project_measurable]
  have hp : ∀ᵐ y ∂GammaMeasure.law F, 0 < y := by
    rw [ae_iff]
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F
  have he : (fun y => ((project y : State) : ℝ)) =ᵐ[GammaMeasure.law F] id := by
    filter_upwards [hp] with y hy
    simp only [project, ite_eq_left hy, id_eq]
  change (GammaMeasure.law F).map (fun y => (project y : ℝ)) = GammaMeasure.law F
  rw [Measure.map_congr he]
  exact Measure.map_id

theorem lift_integrable {F : ℝ} (hF : 1 < F) (f : State →ᵇ ℝ) :
    Integrable (lift f) (GammaMeasure.law F) := by
  let := GammaMeasure.law_isProbabilityMeasure hF
  apply (integrable_const ‖f‖).mono' (lift_measurable f).aestronglyMeasurable
  exact ae_of_all _ (lift_norm_le f)

/-- The scalar mean required by a genuine full up-down regeneration cycle.
The actual first-hit occupation theorem supplies these two Green integrals;
cycle independence is a separate stochastic result. -/
theorem green_cycle_mean {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a < b)
    (f : State →ᵇ ℝ) :
    (∫ y, lift f y ∂GreenOccupationKernel.upwardMeasure F a b) +
      (∫ y, lift f y ∂GreenOccupationKernel.downwardMeasure F a b) =
      CycleNumerator.duration F a b * ∫ x, f x ∂law F := by
  have hi := lift_integrable hF f
  rw [← integral_add_measure (GreenOccupationKernel.integrable_upward hF ha hab.le hi)
    (GreenOccupationKernel.integrable_downward hF ha hab.le hi),
    GreenOccupationKernel.upward_add_downward hF ha hab.le, integral_smul_measure,
    ENNReal.toReal_ofReal (CycleNumerator.duration_pos hF ha hab).le, integral_law]
  rfl

end ItoPort.CIRGammaState
