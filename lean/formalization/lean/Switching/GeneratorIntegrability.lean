import Switching.GeneratorIdentity

/-!
# Integrability of the actual bias generator under occupation measures

Finite measures with an integrable state coordinate and absolute continuity
with respect to Lebesgue measure on the positive half-line integrate the
actual derivative-based generator. The proof identifies that generator
almost everywhere with two affine branches. The exceptional pair crossing
is removed using absolute continuity, not by assuming a generator formula.

Constant shifts preserve the generator and the established C1 regularity.
No balance equation, SDE, Itô formula, or occupation-law characterization
is proved here.
-/

noncomputable section
namespace Switching.GeneratorIntegrability
open MeasureTheory Set Filter
open GeneratorIdentity

/-- On the clipped branch, the bias contributes no first or second derivative. -/
theorem generator_value_eq_of_neg {F eta a b x : ℝ} (hF : 1 < F)
    (hneg : BiasOscillation.edge F eta a b x < 0) :
    generator F (value F eta a b) x = -(a ^ 2 / 2) * (1 - x) := by
  unfold generator
  rw [(value_hasDerivAt hF eta a b x).deriv,
    (value_second_hasDerivAt_of_neg hF hneg).deriv]
  have hp : BiasOscillation.positiveEdge F eta a b x = 0 := max_eq_right hneg.le
  rw [hp]
  ring

/-- The anchor itself has the same affine generator without an exceptional point. -/
theorem generator_value_self_formula {F : ℝ} (hF : 1 < F) (eta a x : ℝ) :
    generator F (value F eta a a) x = -(a ^ 2 / 2) * (1 - x) := by
  have he := generator_value_self hF eta a x
  unfold reward PairCost.meanReward at he
  nlinarith

/-- Actual generator values agree almost everywhere with the displayed affine
branches; no first-moment or finiteness assumption is needed for this identity. -/
theorem generator_value_eq_branches_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    (fun x => generator F (value F eta a b) x) =ᵐ[μ]
      (fun x => if 0 < BiasOscillation.edge F eta a b x
        then PairCost.meanReward eta a - reward eta b x else -(a ^ 2 / 2) * (1 - x)) := by
  by_cases heq : a = b
  · subst b
    exact Eventually.of_forall (fun x => by simp [generator_value_self_formula hF])
  · have hab' : a < b := lt_of_le_of_ne hab heq
    have hm' := hm.resolve_left heq
    obtain ⟨z, _, hzero⟩ := exists_unique_positive_edge_zero hF heta hab' hm'
    apply hμ.ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (volume.restrict (Ioi (0 : ℝ))).ae_ne z] with x hx hxne
    have hne : BiasOscillation.edge F eta a b x ≠ 0 := fun he => hxne ((hzero x).mp he)
    by_cases hp : 0 < BiasOscillation.edge F eta a b x
    · rw [ite_eq_left hp]
      linarith [generator_value_eq_of_pos hF hx hp]
    · rw [ite_eq_right hp]
      exact generator_value_eq_of_neg hF (lt_of_le_of_ne (le_of_not_gt hp) hne)

/-- Finite mass and a finite first moment integrate every zero-fee running reward. -/
theorem reward_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun x : ℝ => x) μ) (eta label : ℝ) :
    Integrable (reward eta label) μ :=
  (integrable_const (eta * label)).sub ((hid.const_mul (label ^ 2)).div_const 2)

/-- Integrability of the actual generator follows from affine growth of its
almost-everywhere branches, rather than an externally assumed generator bound. -/
theorem generator_value_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (fun x => generator F (value F eta a b) x) μ := by
  classical
  have hactive : Integrable (fun x => PairCost.meanReward eta a - reward eta b x) μ :=
    (integrable_const _).sub (reward_integrable hid eta b)
  have hinactive : Integrable (fun x : ℝ => -(a ^ 2 / 2) * (1 - x)) μ :=
    ((integrable_const 1).sub hid).const_mul (-(a ^ 2 / 2))
  have hs : MeasurableSet {x | 0 < BiasOscillation.edge F eta a b x} :=
    (isOpen_lt continuous_const (BiasOscillation.edge_continuous hF eta a b)).measurableSet
  have hbranches : Integrable (fun x => if 0 < BiasOscillation.edge F eta a b x
      then PairCost.meanReward eta a - reward eta b x else -(a ^ 2 / 2) * (1 - x)) μ :=
    Integrable.piecewise hs hactive.integrableOn hinactive.integrableOn
  exact hbranches.congr (generator_value_eq_branches_ae hF heta hab hm hμ).symm

/-- The generator inequality transfers to every such absolutely continuous
occupation measure; finiteness and moments are only needed for integrability. -/
theorem generator_value_le_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, generator F (value F eta a b) x + reward eta b x ≤ PairCost.meanReward eta a :=
  hμ.ae_le (GeneratorIdentity.generator_value_le_ae_of_le hF heta hab hm)

/-- Adding a constant leaves the actual derivative-based generator unchanged. -/
theorem generator_add_const (F : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    generator F (fun y => u y + c) x = generator F u x := by
  simp only [generator, deriv_add_const']

/-- The same invariance for a constant written on the left. -/
theorem generator_const_add (F : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    generator F (fun y => c + u y) x = generator F u x := by
  simp only [generator, deriv_const_add']

/-- Constant shifts preserve differentiability and continuity of the derivative. -/
theorem C1_add_const {u : ℝ → ℝ}
    (hu : Differentiable ℝ u ∧ Continuous (deriv u)) (c : ℝ) :
    Differentiable ℝ (fun x => u x + c) ∧ Continuous (deriv (fun x => u x + c)) := by
  exact ⟨hu.1.add_const c, by simpa only [deriv_add_const'] using hu.2⟩

theorem shifted_value_C1 {F : ℝ} (hF : 1 < F) (eta a b c : ℝ) :
    Differentiable ℝ (fun x => value F eta a b x + c) ∧
      Continuous (deriv (fun x => value F eta a b x + c)) :=
  C1_add_const (value_C1 hF eta a b) c

theorem shifted_value_continuous {F : ℝ} (hF : 1 < F) (eta a b c : ℝ) :
    Continuous (fun x => value F eta a b x + c) :=
  (shifted_value_C1 hF eta a b c).1.continuous

/-- The shifted biases used by the finite-menu recurrence also have an integrable generator. -/
theorem shifted_value_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta a b : ℝ} (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hid : Integrable (fun x : ℝ => x) μ)
    (hμ : μ ≪ volume.restrict (Ioi 0)) (c : ℝ) :
    Integrable (fun x => generator F (fun y => value F eta a b y + c) x) μ := by
  simpa only [generator_add_const] using generator_value_integrable hF heta hab hm hid hμ

theorem shifted_value_generator_le_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2)
    (hμ : μ ≪ volume.restrict (Ioi 0)) (c : ℝ) :
    ∀ᵐ x ∂μ, generator F (fun y => value F eta a b y + c) x + reward eta b x ≤
      PairCost.meanReward eta a := by
  simpa only [generator_add_const] using generator_value_le_ae hF heta hab hm hμ

end Switching.GeneratorIntegrability
