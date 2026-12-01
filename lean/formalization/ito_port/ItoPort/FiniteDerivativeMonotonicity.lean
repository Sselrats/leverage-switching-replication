import Mathlib.Analysis.Convex.Deriv

/-!
# Derivative signs with finitely many exceptional points

Continuity permits the ordinary mean-value argument to be pasted across a
finite exceptional set. No derivative or one-sided derivative at a knot is
assumed. This applies to the continuous first derivative of a C1 function
which is C2 away from finitely many points.
-/

noncomputable section
namespace ItoPort.FiniteDerivativeMonotonicity
open Set

theorem endpoint_le (K : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ K → DifferentiableAt ℝ f x ∧ deriv f x ≤ 0) :
    f b ≤ f a := by
  classical
  induction K using Finset.induction_on generalizing a b with
  | empty =>
    have hm : AntitoneOn f (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x hx (by simp)).1.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x hx (by simp)).2
    exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  | @insert z K _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have hleft : f z ≤ f a := by
        apply ih hz.1.le (hf.mono (Icc_subset_Icc le_rfl hz.2.le))
        intro x hx hk
        apply hd x ⟨hx.1, hx.2.trans hz.2⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hx.2.ne, hk⟩
      have hright : f b ≤ f z := by
        apply ih hz.2.le (hf.mono (Icc_subset_Icc hz.1.le le_rfl))
        intro x hx hk
        apply hd x ⟨hz.1.trans hx.1, hx.2⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hx.1.ne', hk⟩
      exact hright.trans hleft
    · apply ih hab hf
      intro x hx hk
      apply hd x hx
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hz (h ▸ hx), hk⟩

/-- A continuous function with nonpositive derivative off finitely many
points is antitone on the whole real line. -/
theorem antitone (K : Finset ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, x ∉ K → DifferentiableAt ℝ f x ∧ deriv f x ≤ 0) : Antitone f := by
  intro a b hab
  exact endpoint_le K hab hf.continuousOn (fun x _ hx => hd x hx)

/-- C1 regularity makes the derivative continuous across every knot, so
nonpositive classical second derivatives off those knots imply concavity. -/
theorem concave_of_deriv2_nonpos (K : Finset ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hcontinuous : Continuous (deriv f))
    (hsecond : ∀ x, x ∉ K → DifferentiableAt ℝ (deriv f) x ∧ deriv (deriv f) x ≤ 0) :
    ConcaveOn ℝ univ f :=
  (antitone K hcontinuous hsecond).concaveOn_univ_of_deriv hf

end ItoPort.FiniteDerivativeMonotonicity
