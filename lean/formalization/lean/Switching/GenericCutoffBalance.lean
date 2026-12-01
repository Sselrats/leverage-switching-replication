import Switching.BalancedOccupation
import Switching.CutoffOccupation

/-!
# Removing the common cutoff for a finite family of actual biases

Original feasibility supplies the Gamma marginal and finite positive-state
switching measures. Bounded first derivatives, linear growth, integrable
generators, and bounded bias differences suffice to pass from the actual
cutoff test balances to the summed balance. The cutoff balances remain
an explicit hypothesis here and are supplied for matched primitives by
`SmoothGlueBalance`.
-/

noncomputable section
namespace Switching.GenericCutoffBalance
open MeasureTheory Set Filter
open scoped BigOperators Topology

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

theorem summed_balance {F : ℝ} (hF : 1 < F)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n) (h : Label → ℝ → ℝ)
    (hh : ∀ i, Differentiable ℝ (h i)) (hd : ∀ i, Continuous (deriv (h i)))
    (hsecond : ∀ i, ∀ᵐ x ∂GammaMeasure.law F, DifferentiableAt ℝ (deriv (h i)) x)
    (hA : ∀ i, Integrable (GeneratorIdentity.generator F (h i)) (GammaMeasure.law F))
    (hbounds : ∀ i, ∃ K : ℝ, 0 ≤ K ∧
      (∀ x, 0 < x → |h i x| ≤ K * (1 + x)) ∧
      (∀ x, 0 < x → |deriv (h i) x| ≤ K))
    (bound : ℝ)
    (hstrip : ∀ e : OccupationGap.Edge Label, ∀ x, 0 < x →
      |OccupationGap.biasDifference h e x| ≤ bound)
    (htests : ∀ N i, CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * h i x) = 0) :
    (∑ i, ∫ x, GeneratorIdentity.generator F (h i) x ∂m i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂n e) = 0 := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  have hm := hf.marginal hF
  have hmle : ∀ i, m i ≤ GammaMeasure.law F := GammaOccupation.occupation_le_law m hm
  have hr : ∀ i, Tendsto (fun N => ∫ x, GeneratorIdentity.generator F
      (fun y => SmoothCutoff.cutoff N y * h i y) x ∂m i) atTop
      (𝓝 (∫ x, GeneratorIdentity.generator F (h i) x ∂m i)) := by
    intro i
    obtain ⟨K, hK, hg, hder⟩ := hbounds i
    exact (CutoffOccupation.generator_cutoff_convergence (h i) hF hK (hmle i)
      (hh i) (hd i) (ae_mono (hmle i) (hsecond i)) ((hA i).mono_measure (hmle i)) hg hder).2
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hr i)
  have hs := SwitchingCutoff.tendsto_truncatedSwitching n h bound
    (fun e => ((hh e.val.2).continuous.sub (hh e.val.1).continuous).aestronglyMeasurable)
    (fun e => (hf.switching_positive e).mono fun x hx => hstrip e x hx)
    SmoothCutoff.cutoff
    (fun _ N => (SmoothCutoff.cutoff_smooth N (n := 0)).continuous.aestronglyMeasurable)
    (fun _ N => Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N))
    (fun e => (hf.switching_positive e).mono fun _ hx => SmoothCutoff.tendsto_cutoff hx)
  have hz N : (∑ i, ∫ x, GeneratorIdentity.generator F
      (fun y => SmoothCutoff.cutoff N y * h i y) x ∂m i) +
      SwitchingCutoff.truncatedSwitching n h SmoothCutoff.cutoff N = 0 := by
    unfold SwitchingCutoff.truncatedSwitching
    rw [← CompactBalance.sum_labelBalance F m n
      (fun i x => SmoothCutoff.cutoff N x * h i x)]
    · exact Finset.sum_eq_zero fun i _ => htests N i
    · intro e i
      exact ((SmoothCutoff.cutoff_smooth N (n := 0)).continuous.mul
        (hh i).continuous).integrable_of_hasCompactSupport
        (SmoothCutoff.cutoff_hasCompactSupport N).mul_right
  have hzero : Tendsto (fun N => (∑ i, ∫ x, GeneratorIdentity.generator F
      (fun y => SmoothCutoff.cutoff N y * h i y) x ∂m i) +
      SwitchingCutoff.truncatedSwitching n h SmoothCutoff.cutoff N) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  exact tendsto_nhds_unique (hsum.add hs) hzero

end Switching.GenericCutoffBalance
end
