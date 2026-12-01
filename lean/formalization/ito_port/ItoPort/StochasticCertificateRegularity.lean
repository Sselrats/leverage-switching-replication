import Switching.MenuOccupationCertificate
import Switching.SmoothBiasApproximation

/-!
# Actual certificate regularity for stochastic change of variables

The finite-menu threshold certificate is globally C1, genuinely C2 outside
a finite set of actual edge zeros, and has uniformly bounded second
derivatives on each positive compact interval away from those zeros.

The second derivative bound follows from the explicitly constructed smooth
approximants and their eventual exact second derivatives. It does not follow
from a one-sided generator inequality, and no regularity of the final
certificate is assumed. This file asserts analytic regularity only.
-/

noncomputable section
namespace ItoPort.StochasticCertificateRegularity
open Switching Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

/-- Local C1 regularity of the derivative, together with actual differentiability,
gives C2 regularity of the original function. -/
theorem contDiffAt_two_of_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : Differentiable ℝ f) (hd : ContDiffAt ℝ 1 (deriv f) x) :
    ContDiffAt ℝ 2 f x := by
  obtain ⟨s, hs, hds⟩ := hd.contDiffOn le_rfl (by norm_num)
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have hc : ContDiffOn ℝ 2 f u := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hu]
    exact ⟨hf.differentiableOn, by norm_num, hds.mono hus⟩
  exact hc.contDiffAt (hu.mem_nhds hxu)

/-- Off a clipping zero, the actual derivative locally agrees with one of the
explicit C2 approximants, giving genuine C2 regularity of the actual bias. -/
theorem shifted_value_C2At {F eta anchor label x : ℝ} (hF : 1 < F)
    (hx : 0 < x) (hne : BiasOscillation.edge F eta anchor label x ≠ 0) (c : ℝ) :
    ContDiffAt ℝ 2 (fun y => GeneratorIdentity.value F eta anchor label y + c) x := by
  obtain ⟨M, hM⟩ := (SmoothBiasApproximation.eventually_deriv_locally_eq hF hne c).exists
  have hMa : ContDiffAt ℝ 2 (SmoothBiasApproximation.value M F eta anchor label c) x :=
    (SmoothBiasApproximation.value_contDiffOn_two hF M eta anchor label c).contDiffAt (Ioi_mem_nhds hx)
  exact contDiffAt_two_of_deriv
    (GeneratorIntegrability.shifted_value_C1 hF eta anchor label c).1
    ((hMa.derivWithin (by norm_num)).congr_of_eventuallyEq hM.symm)

/-- Compact second derivative control is transferred from the concrete smooth
approximants at every non-clipping point. -/
theorem shifted_value_second_bound {F a : ℝ} (hF : 1 < F) (ha : 0 < a)
    (eta anchor label c b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, x ∈ Icc a b → BiasOscillation.edge F eta anchor label x ≠ 0 →
      |deriv (deriv (fun y => GeneratorIdentity.value F eta anchor label y + c)) x| ≤ K := by
  obtain ⟨K, hK, hbound⟩ := SmoothBiasApproximation.exists_second_deriv_bound hF ha eta anchor label c b
  refine ⟨K, hK, fun x hx hne => ?_⟩
  obtain ⟨M, hM⟩ := (SmoothBiasApproximation.eventually_second_deriv_eq hF hne c).exists
  rw [← hM]
  exact hbound M x hx

/-- The actual possible seams, excluding the identical anchor edge whose
zero set is the entire line but whose bias is linear. -/
def thresholdExceptions (F eta : ℝ) (level : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  ⋃ i : Fin (N + 1), if level 0 = level i then ∅ else
    {x | BiasOscillation.edge F eta (level 0) (level i) x = 0}

theorem thresholdExceptions_finite {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    (thresholdExceptions F eta level N).Finite := by
  apply Set.finite_iUnion
  intro i
  split_ifs with hi
  · exact finite_empty
  · obtain ⟨hab, hm⟩ := MenuOccupationCertificate.anchor_conditions horder hpremium i
    obtain ⟨z, _, hz⟩ := GeneratorIdentity.exists_unique_positive_edge_zero hF heta
      (lt_of_le_of_ne hab hi) (hm.resolve_left hi)
    have heq : {x | BiasOscillation.edge F eta (level 0) (level i) x = 0} = {z} := by
      ext x
      exact hz x
    rw [heq]
    exact finite_singleton _

theorem edge_ne_zero_of_outside {F eta x : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hx : x ∉ thresholdExceptions F eta level N) (i : Fin (N + 1))
    (hi : level 0 ≠ level i) : BiasOscillation.edge F eta (level 0) (level i) x ≠ 0 := by
  intro hz
  apply hx
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  simp only [ite_eq_right hi]
  exact hz

theorem threshold_C1 {F : ℝ} (hF : 1 < F) (eta cost : ℝ) (level : ℕ → ℝ) (i : ℕ) :
    ContDiff ℝ 1 (MenuOccupationCertificate.certificate F eta cost level i) := by
  exact contDiff_one_iff_deriv.mpr
    (GeneratorIntegrability.shifted_value_C1 hF eta (level 0) (level i) _)

theorem threshold_C2At {F eta x : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (hx : 0 < x) (hne : x ∉ thresholdExceptions F eta level N)
    (cost : ℝ) (i : Fin (N + 1)) :
    ContDiffAt ℝ 2 (MenuOccupationCertificate.certificate F eta cost level i) x := by
  by_cases hi : level 0 = level i
  · simp +unfoldPartialApp only [MenuOccupationCertificate.certificate, ← hi, GeneratorIdentity.value,
      BiasOscillation.bias_self, add_zero]
    exact (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  · exact shifted_value_C2At hF hx (edge_ne_zero_of_outside hne i hi) _

/-- A common second derivative bound for all labels, on every positive
compact interval. The exceptional set is the actual finite union above. -/
theorem threshold_second_bound {F eta a : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (ha : 0 < a) (cost b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin (N + 1)) x, x ∈ Icc a b →
      x ∉ thresholdExceptions F eta level N →
      |deriv (deriv (MenuOccupationCertificate.certificate F eta cost level i)) x| ≤ K := by
  have hlocal (i : Fin (N + 1)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, x ∈ Icc a b →
      x ∉ thresholdExceptions F eta level N →
      |deriv (deriv (MenuOccupationCertificate.certificate F eta cost level i)) x| ≤ K := by
    by_cases hi : level 0 = level i
    · refine ⟨0, le_rfl, fun x _ _ => ?_⟩
      simp +unfoldPartialApp only [MenuOccupationCertificate.certificate, ← hi, GeneratorIdentity.value,
        BiasOscillation.bias_self, add_zero]
      simp [deriv_add_const', deriv_const_mul_id]
    · obtain ⟨K, hK, hb⟩ := shifted_value_second_bound hF ha eta (level 0) (level i)
        (2 * PathCertificate.potential (FiniteMenuThreshold.costs F eta level) (cost / 2) i) b
      exact ⟨K, hK, fun x hx hne => hb x hx (edge_ne_zero_of_outside hne i hi)⟩
  choose K hK hb using hlocal
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x hx hne => ?_⟩
  exact (hb i x hx hne).trans (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i))

/-- End-to-end regularity for the original threshold certificate, with an
actual finite exceptional set. The intervention-cost threshold is not needed
for regularity; it enters the separate common-strip theorem. -/
theorem threshold_regularity {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (cost : ℝ) :
    ∃ S : Finset ℝ,
      (∀ i : Fin (N + 1), ContDiff ℝ 1 (MenuOccupationCertificate.certificate F eta cost level i)) ∧
      (∀ (i : Fin (N + 1)) x, 0 < x → x ∉ S →
        ContDiffAt ℝ 2 (MenuOccupationCertificate.certificate F eta cost level i) x) ∧
      (∀ a : ℝ, 0 < a → ∀ b : ℝ, ∃ K : ℝ, 0 ≤ K ∧
        ∀ (i : Fin (N + 1)) x, x ∈ Icc a b → x ∉ S →
          |deriv (deriv (MenuOccupationCertificate.certificate F eta cost level i)) x| ≤ K) := by
  classical
  let hs := thresholdExceptions_finite hF heta horder hpremium
  refine ⟨hs.toFinset, fun i => threshold_C1 hF eta cost level i, ?_, ?_⟩
  · intro i x hx hne
    exact threshold_C2At hF hx (by simpa only [Set.Finite.mem_toFinset] using hne) cost i
  · intro a ha b
    obtain ⟨K, hK, hb⟩ := threshold_second_bound (N := N) (eta := eta) (level := level) hF ha cost b
    exact ⟨K, hK, fun i x hx hne => hb i x hx (by simpa only [Set.Finite.mem_toFinset] using hne)⟩

end ItoPort.StochasticCertificateRegularity
