import ItoPort.AdjacentBiasGrowth
import Switching.AdjacentHuberGenerator
import Switching.SmoothGlueBounds
import Switching.SmoothHuberApproximation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Actual regularity of the adjacent Huber verification bias

The exceptional set consists of the actual primitive contacts and the
finite preimages of the two Huber knots. Compact second-derivative bounds
come from matched-slope smoothing and the ordinary chain rule, not from a
one-sided generator estimate.
-/

noncomputable section
namespace ItoPort.AdjacentStochasticRegularity
open Switching Set Filter
open scoped BigOperators Topology ContDiff NNReal

variable {N : ℕ} {F eta cost : ℝ}
variable {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}

def exceptions (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) : Set ℝ :=
  AdjacentBiasGrowth.knots u w ∪ ⋃ r : Fin N,
    ActivePairHuber.knots F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r)

theorem exceptions_finite (hb : AdjacentHuberFamily.Bands F eta cost level g u w) :
    (exceptions F eta cost level g u w).Finite :=
  (AdjacentBiasGrowth.finite_knots u w).union
    (Set.finite_iUnion fun r => ActivePairHuber.knots_finite (hb r))

theorem not_mem_exceptions {x : ℝ} (hx : x ∉ exceptions F eta cost level g u w) :
    x ∉ AdjacentBiasGrowth.knots u w ∧ ∀ r,
      AdjacentHuberFamily.pairDifference F eta cost level g u w r x ≠
        -HuberPositivePart.epsilon cost ∧
      AdjacentHuberFamily.pairDifference F eta cost level g u w r x ≠
        HuberPositivePart.epsilon cost := by
  simpa only [exceptions, Set.mem_union, Set.mem_iUnion, not_or, not_exists,
    ActivePairHuber.knots, Set.mem_ofPred_eq, AdjacentHuberFamily.pairDifference] using hx

theorem pairDifference_C2 (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    {x : ℝ} (r : Fin N) (hxu : x ≠ u r) (hxw : x ≠ w r) :
    ContDiffAt ℝ 2 (AdjacentHuberFamily.pairDifference F eta cost level g u w r) x :=
  (AdjacentBiasGrowth.primitive_C2_away hF (hr.upper_pos r) (hr.upper_root r) hxw).sub
    (contDiffAt_const.add
      (AdjacentBiasGrowth.primitive_C2_away hF (hr.lower_pos r) (hr.lower_root r) hxu))

theorem term_C2 {d : Fin N → ℝ → ℝ} {x : ℝ} (hc : 0 < cost)
    (hd : ∀ r, ContDiffAt ℝ 2 (d r) x)
    (hk : ∀ r, d r x ≠ -HuberPositivePart.epsilon cost ∧
      d r x ≠ HuberPositivePart.epsilon cost) (k : Fin (N + 1)) (r : Fin N) :
    ContDiffAt ℝ 2 (AdjacentHuberFamily.term cost d k r) x := by
  unfold AdjacentHuberFamily.term
  split_ifs
  · exact contDiffAt_const
  · exact hd r
  · exact ((SmoothHuberApproximation.psi_contDiffAt_of_ne hc (hk r).1 (hk r).2).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp x (hd r)

theorem bias_C2 (hF : 1 < F) (hc : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) {x : ℝ}
    (hx : x ∉ exceptions F eta cost level g u w) (k : Fin (N + 1)) :
    ContDiffAt ℝ 2 (AdjacentHuberFamily.bias F eta cost level g u w k) x := by
  obtain ⟨hroot, hk⟩ := not_mem_exceptions hx
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hroot
  exact (AdjacentBiasGrowth.barBias_C2_away (cost := cost) hF hr hroot 0).add
    (ContDiffAt.sum fun r _ => term_C2 hc (fun s => pairDifference_C2 hF hr s (hu s) (hw s)) hk k r)

theorem positive_piecewise_C2 (hF : 1 < F) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w) :
    (exceptions F eta cost level g u w).Finite ∧ ∀ k : Fin (N + 1),
      ContDiffOn ℝ 1 (AdjacentHuberFamily.bias F eta cost level g u w k) (Ioi 0) ∧
      ContDiffOn ℝ 2 (AdjacentHuberFamily.bias F eta cost level g u w k)
        (Ioi 0 \ exceptions F eta cost level g u w) := by
  refine ⟨exceptions_finite hb, fun k => ⟨(AdjacentHuberFamily.bias_C1 hF hc hb.roots k).contDiffOn, ?_⟩⟩
  exact fun x hx => (bias_C2 hF hc hb.roots hx.2 k).contDiffWithinAt

private theorem second_differentiable {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- The matched-slope approximants uniformly control the actual second
    derivative wherever the original primitive is C2. -/
theorem primitive_second_bound {i j gain r a : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = gain) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, x ≠ r →
      |deriv (deriv (ActivePairBias.primitive F eta i j gain r)) x| ≤ C := by
  have hA := ActivePairBias.entranceSlope_contDiff_one hF eta j gain
  have hB := ActivePairBias.tailSlope_contDiffOn_one hF eta i gain
  have hm := ActivePairBias.slopes_match hF hr hroot
  obtain ⟨C, hC, hb⟩ := SmoothGlueBounds.exists_second_deriv_bound hA hB hr hm ha b
  refine ⟨C, hC, fun x hx hxr => ?_⟩
  obtain ⟨M, hM⟩ := (SmoothGlue.eventually_second_deriv_eq hA hB hr hm hxr).exists
  have h := hb M x hx
  rw [hM] at h
  exact h

theorem component_second_bound (hF : 1 < F)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (r : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x ∈ Icc a b,
      x ≠ u r → x ≠ w r →
      |deriv (deriv (AdjacentBias.component F eta cost level g u w k r)) x| ≤ C := by
  obtain ⟨L, hL, hl⟩ := primitive_second_bound hF (hr.lower_pos r) (hr.lower_root r) ha b
  obtain ⟨U, hU, hu⟩ := primitive_second_bound hF (hr.upper_pos r) (hr.upper_root r) ha b
  refine ⟨L + U, add_nonneg hL hU, fun k x hx hxu hxw => ?_⟩
  unfold AdjacentBias.component
  split_ifs
  · exact (hu x hx hxw).trans (le_add_of_nonneg_left hL)
  · simpa only [ActivePairBias.lowerBias, deriv_const_add'] using
      (hl x hx hxu).trans (le_add_of_nonneg_right hU)

theorem barBias_second_bound (hF : 1 < F)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x ∈ Icc a b,
      x ∉ AdjacentBiasGrowth.knots u w →
      |deriv (deriv (AdjacentBias.barBias F eta cost level g u w k)) x| ≤ C := by
  classical
  choose C hC hb using component_second_bound (cost := cost) hF hr ha b
  refine ⟨∑ r, C r, Finset.sum_nonneg fun r _ => hC r, fun k x hx hk => ?_⟩
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hk
  rw [AdjacentBias.barBias_deriv hF hr cost k]
  have he := ((AdjacentBias.chi_second_differentiable (level 0) x).hasDerivAt.add
    (HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
      (second_differentiable (AdjacentBiasGrowth.component_C2_away (cost := cost) hF hr k r (hu r) (hw r))).hasDerivAt.sub
        (AdjacentBias.chi_second_differentiable (level r.castSucc) x).hasDerivAt)).deriv
  simp only [Pi.add_def, Pi.sub_def] at he
  rw [he]
  simp only [AdjacentBias.chi_deriv, deriv_const, zero_add, sub_zero]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ => hb r k x hx (hu r) (hw r))

theorem pairDifference_second_bound (hF : 1 < F)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (r : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, x ≠ u r → x ≠ w r →
      |deriv (deriv (AdjacentHuberFamily.pairDifference F eta cost level g u w r)) x| ≤ C := by
  obtain ⟨L, hL, hl⟩ := primitive_second_bound hF (hr.lower_pos r) (hr.lower_root r) ha b
  obtain ⟨U, hU, hu⟩ := primitive_second_bound hF (hr.upper_pos r) (hr.upper_root r) ha b
  refine ⟨U + L, add_nonneg hU hL, fun x hx hxu hxw => ?_⟩
  have hd : deriv (AdjacentHuberFamily.pairDifference F eta cost level g u w r) = fun y =>
      deriv (ActivePairBias.primitive F eta (level r.castSucc) (level r.succ) (g r) (w r)) y -
      deriv (ActivePairBias.primitive F eta (level r.castSucc) (level r.succ) (g r) (u r)) y := by
    funext y
    change deriv (fun z =>
      ActivePairBias.primitive F eta (level r.castSucc) (level r.succ) (g r) (w r) z -
      (-cost + ActivePairBias.primitive F eta (level r.castSucc) (level r.succ) (g r) (u r) z)) y = _
    have hlower : DifferentiableAt ℝ
        (fun z => -cost + ActivePairBias.primitive F eta
          (level r.castSucc) (level r.succ) (g r) (u r) z) y :=
      (hasDerivAt_const y (-cost)).differentiableAt.add
        ((ActivePairBias.primitive_C1 hF (hr.lower_pos r) (hr.lower_root r)).differentiable one_ne_zero y)
    rw [deriv_fun_sub
      ((ActivePairBias.primitive_C1 hF (hr.upper_pos r) (hr.upper_root r)).differentiable one_ne_zero y)
      hlower, deriv_const_add]
  rw [hd, deriv_fun_sub
    (second_differentiable (AdjacentBiasGrowth.primitive_C2_away hF (hr.upper_pos r) (hr.upper_root r) hxw))
    (second_differentiable (AdjacentBiasGrowth.primitive_C2_away hF (hr.lower_pos r) (hr.lower_root r) hxu))]
  exact (abs_sub _ _).trans (add_le_add (hu x hx hxw) (hl x hx hxu))

/-- Ordinary second chain rule with an explicit two-sided bound. -/
theorem huber_comp_second_bound {d : ℝ → ℝ} {x D E : ℝ}
    (hc : 0 < cost) (hd : ContDiff ℝ 1 d) (hd2 : ContDiffAt ℝ 2 d x)
    (hkleft : d x ≠ -HuberPositivePart.epsilon cost)
    (hkright : d x ≠ HuberPositivePart.epsilon cost)
    (hD : 0 ≤ D)
    (hd1bound : |deriv d x| ≤ D) (hd2bound : |deriv (deriv d) x| ≤ E) :
    |deriv (deriv (fun y => HuberPositivePart.psi cost (d y))) x| ≤
      (1 / cost) * D ^ 2 + E := by
  have hpsi := (SmoothHuberApproximation.psi_contDiffAt_of_ne hc hkleft hkright).of_le
    (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have he : deriv (fun y => HuberPositivePart.psi cost (d y)) = fun y =>
      deriv (HuberPositivePart.psi cost) (d y) * deriv d y := by
    funext y
    exact (((HuberPositivePart.psi_contDiff_one hc).differentiable one_ne_zero (d y)).hasDerivAt.comp y
      ((hd.differentiable one_ne_zero y).hasDerivAt)).deriv
  rw [he]
  have hsecond := (((second_differentiable hpsi).hasDerivAt.comp x
    (hd.differentiable one_ne_zero x).hasDerivAt).mul
      (second_differentiable hd2).hasDerivAt).deriv
  simp only [Pi.mul_def, Function.comp_def] at hsecond
  rw [hsecond]
  have hp1 := HuberPositivePart.psi_deriv_mem_Icc hc (d x)
  have hp2 := HuberPositivePart.psi_second_deriv_mem_Icc_of_ne hc hkleft hkright
  have ht1 : |deriv (deriv (HuberPositivePart.psi cost)) (d x) * deriv d x * deriv d x| ≤
      (1 / cost) * D ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp2.1]
    calc
      _ ≤ ((1 / cost) * D) * D :=
        mul_le_mul (mul_le_mul hp2.2 hd1bound (abs_nonneg _) (by positivity))
          hd1bound (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht2 : |deriv (HuberPositivePart.psi cost) (d x) * deriv (deriv d) x| ≤ E := by
    rw [abs_mul, abs_of_nonneg hp1.1]
    exact (mul_le_mul hp1.2 hd2bound (abs_nonneg _) (by norm_num)).trans_eq (one_mul E)
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

theorem term_second_bound (hF : 1 < F) (hc : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (r : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x ∈ Icc a b,
      x ∉ exceptions F eta cost level g u w →
      |deriv (deriv (AdjacentHuberFamily.term cost
        (AdjacentHuberFamily.pairDifference F eta cost level g u w) k r)) x| ≤ C := by
  obtain ⟨D, hD, hd⟩ := AdjacentHuberFamily.pairDifference_deriv_bounded (cost := cost) hF hr r
  obtain ⟨E, hE, he⟩ := pairDifference_second_bound (cost := cost) hF hr ha b r
  refine ⟨(1 / cost) * D ^ 2 + E, by positivity, fun k x hx hk => ?_⟩
  obtain ⟨hroot, hknots⟩ := not_mem_exceptions hk
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hroot
  unfold AdjacentHuberFamily.term
  split_ifs
  · simpa only [deriv_const', deriv_const, abs_zero] using
      (show 0 ≤ (1 / cost) * D ^ 2 + E by positivity)
  · exact (he x hx (hu r) (hw r)).trans (le_add_of_nonneg_left (by positivity))
  · exact huber_comp_second_bound hc (AdjacentHuberFamily.pairDifference_C1 hF hr r)
      (pairDifference_C2 hF hr r (hu r) (hw r)) (hknots r).1 (hknots r).2
      hD (hd x (ha.le.trans hx.1)) (he x hx (hu r) (hw r))

/-- A single compact second-derivative constant works for the actual
    Huber bias at every label and every nonexceptional state. -/
theorem uniform_second_bound (hF : 1 < F) (hc : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x ∈ Icc a b,
      x ∉ exceptions F eta cost level g u w →
      |deriv (deriv (AdjacentHuberFamily.bias F eta cost level g u w k)) x| ≤ C := by
  classical
  obtain ⟨B, hB, hb⟩ := barBias_second_bound (cost := cost) hF hr ha b
  choose C hC ht using term_second_bound hF hc hr ha b
  refine ⟨B + ∑ r, C r, add_nonneg hB (Finset.sum_nonneg fun r _ => hC r),
    fun k x hx hk => ?_⟩
  obtain ⟨hroot, hknots⟩ := not_mem_exceptions hk
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hroot
  rw [AdjacentHuberFamily.bias_deriv hF hc hr k]
  have he := ((second_differentiable (AdjacentBiasGrowth.barBias_C2_away (cost := cost) hF hr hroot 0)).hasDerivAt.add
    (HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
      (second_differentiable (term_C2 hc
        (fun s => pairDifference_C2 hF hr s (hu s) (hw s)) hknots k r)).hasDerivAt)).deriv
  simp only [Pi.add_def] at he
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))).trans
    (add_le_add (hb 0 x hx hroot) (Finset.sum_le_sum fun r _ => ht r k x hx hk))

/-- The form consumed by the finite-exception Itô formula. -/
theorem uniform_iteratedDeriv_two_bound (hF : 1 < F) (hc : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x ∈ Icc a b,
      x ∉ exceptions F eta cost level g u w →
      |iteratedDeriv 2 (AdjacentHuberFamily.bias F eta cost level g u w k) x| ≤ C := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using uniform_second_bound hF hc hr ha b

/-- Actual function hypotheses in the finite-set format of the stochastic
    piecewise Itô theorem. No regularity or derivative bound is assumed. -/
theorem finite_exception_certificate (hF : 1 < F) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w) :
    ∃ S : Finset ℝ,
      (∀ k : Fin (N + 1),
        ContDiffOn ℝ 1 (AdjacentHuberFamily.bias F eta cost level g u w k) (Ioi 0) ∧
        ContDiffOn ℝ 2 (AdjacentHuberFamily.bias F eta cost level g u w k)
          (Ioi 0 \ (S : Set ℝ))) ∧
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, ∃ K : ℝ≥0,
        ∀ k : Fin (N + 1), ∀ x ∈ Icc a b, x ∉ S →
          |iteratedDeriv 2 (AdjacentHuberFamily.bias F eta cost level g u w k) x| ≤ K := by
  classical
  let S := (exceptions_finite hb).toFinset
  have hS : (S : Set ℝ) = exceptions F eta cost level g u w := Set.Finite.coe_toFinset _
  refine ⟨S, ?_, ?_⟩
  · simpa only [hS] using (positive_piecewise_C2 hF hc hb).2
  · intro a ha b
    obtain ⟨K, hK, hk⟩ := uniform_iteratedDeriv_two_bound hF hc hb.roots ha b
    refine ⟨⟨K, hK⟩, fun k x hx hs => hk k x hx ?_⟩
    simpa only [← hS, Finset.mem_coe] using hs

end ItoPort.AdjacentStochasticRegularity
