import Switching.SmoothCutoff
import Switching.GeneratorIntegrability

/-!
# Product rule for the actual cutoff generator

The second derivative of a clipped bias need not exist at its crossing.
The product identity is proved pointwise where both second derivatives
exist and then transferred almost everywhere by absolute continuity.
No generalized Itô formula or compact-test balance is assumed or proved.
-/

noncomputable section
namespace Switching.CutoffGenerator
open Set MeasureTheory Filter
open GeneratorIdentity

theorem generator_mul (F : ℝ) {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {x : ℝ}
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    generator F (fun y => f y * g y) x =
      f x * generator F g x + g x * generator F f x +
        2 * (x / F) * deriv f x * deriv g x := by
  have hd : deriv (fun y => f y * g y) =
      fun y => deriv f y * g y + f y * deriv g y := by
    funext y
    exact deriv_mul (hf y) (hg y)
  have hdd := (hf'.hasDerivAt.mul (hg x).hasDerivAt).add
    ((hf x).hasDerivAt.mul hg'.hasDerivAt)
  have hdd' : deriv (fun y => deriv f y * g y + f y * deriv g y) x =
      deriv (deriv f) x * g x + deriv f x * deriv g x +
        (deriv f x * deriv g x + f x * deriv (deriv g) x) := hdd.deriv
  unfold generator
  rw [hd, hdd']
  ring

/-- The single clipping point is the only possible obstruction; the anchor
bias has a constant first derivative and needs no exceptional point. -/
theorem value_twice_differentiable_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (value F eta a b)) x := by
  by_cases heq : a = b
  · subst b
    apply Eventually.of_forall
    intro x
    rw [value_deriv hF]
    simpa only [BiasOscillation.positiveEdge_self, sub_zero] using
      (differentiableAt_const (c := -(a ^ 2 / 2)))
  · obtain ⟨z, _, hz⟩ := exists_unique_positive_edge_zero hF heta
      (lt_of_le_of_ne hab heq) (hm.resolve_left heq)
    apply hμ.ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (volume.restrict (Ioi (0 : ℝ))).ae_ne z] with x hx hne
    exact (value_twice_differentiable_away hF hx (fun he => hne ((hz x).mp he))).2

theorem shifted_value_twice_differentiable_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≪ volume.restrict (Ioi 0)) (c : ℝ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (fun y => value F eta a b y + c)) x := by
  simpa only [deriv_add_const'] using value_twice_differentiable_ae hF heta hab hm hμ

/-- A concrete cutoff has the required classical derivatives everywhere. -/
theorem cutoff_generator_mul_ae {μ : Measure ℝ} {F : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u)
    (hu' : ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv u) x) (N : ℕ) :
    (fun x => generator F (fun y => SmoothCutoff.cutoff N y * u y) x) =ᵐ[μ]
      (fun x => SmoothCutoff.cutoff N x * generator F u x +
        (u x * generator F (SmoothCutoff.cutoff N) x +
          2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv u x)) := by
  filter_upwards [hu'] with x hx
  have h := generator_mul F
    ((SmoothCutoff.cutoff_smooth N (n := 1)).differentiable (by norm_num)) hu
    (SmoothCutoff.cutoff_second_hasDerivAt N x).differentiableAt hx
  linarith

theorem cutoff_shifted_value_generator_ae {μ : Measure ℝ} {F eta a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≪ volume.restrict (Ioi 0))
    (c : ℝ) (N : ℕ) :
    (fun x => generator F (fun y => SmoothCutoff.cutoff N y *
      (value F eta a b y + c)) x) =ᵐ[μ]
      (fun x => SmoothCutoff.cutoff N x * generator F (fun y => value F eta a b y + c) x +
        ((value F eta a b x + c) * generator F (SmoothCutoff.cutoff N) x +
          2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv (fun y => value F eta a b y + c) x)) :=
  cutoff_generator_mul_ae (GeneratorIntegrability.shifted_value_C1 hF eta a b c).1
    (shifted_value_twice_differentiable_ae hF heta hab hm hμ c) N

end Switching.CutoffGenerator
end
