import Switching.MenuOccupationCertificate
import Switching.MeasurableFeedback
import Switching.BiasRegularity

/-!
# A concrete Borel selector from the Gamma-menu certificate

The actual finite-menu biases are extended constantly to negative states
by evaluating at `max x 0`. On the physical positive state space these are
exactly the previously constructed biases. This extension permits use of
the existing real-state deterministic feedback lemmas.

The selector is the least saturated target. No CIR sample path, stopping
time, expected switching count, or optimal-policy attainment is constructed.
-/

noncomputable section

namespace Switching.FiniteMenuFeedback

open Set MeasureTheory Filter CalibratedFeedback

def bias {N : ℕ} (F eta cost : ℝ) (level : ℕ → ℝ)
    (i : Fin (N + 1)) (x : ℝ) : ℝ :=
  MenuOccupationCertificate.certificate F eta cost level i (max x 0)

theorem bias_eq_on_nonnegative {N : ℕ} (F eta cost : ℝ) (level : ℕ → ℝ)
    (i : Fin (N + 1)) {x : ℝ} (hx : 0 ≤ x) :
    bias F eta cost level i x = MenuOccupationCertificate.certificate F eta cost level i x := by
  simp only [bias, max_eq_left hx]

theorem bias_continuous {N : ℕ} {F : ℝ} (hF : 1 < F) (eta cost : ℝ)
    (level : ℕ → ℝ) (i : Fin (N + 1)) : Continuous (bias F eta cost level i) :=
  (MenuOccupationCertificate.certificate_continuous hF eta cost level i).comp
    (continuous_id.max continuous_const)

theorem threshold_pos {level : ℕ → ℝ} {N : ℕ} {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    0 < FiniteMenuThreshold.gammaThreshold F eta level N := by
  have hc : 0 < FiniteMenuThreshold.costs F eta level 0 1 :=
    PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      hF heta (horder 0 1 (by omega) hN) hpremium
  have hp : PathCertificate.CostPath (FiniteMenuThreshold.costs F eta level) 1 1
      (FiniteMenuThreshold.costs F eta level 0 1) := by
    simpa using PathCertificate.CostPath.step (c := FiniteMenuThreshold.costs F eta level)
      (by omega : 0 < 1) PathCertificate.CostPath.zero
  have hs := FiniteMenuThreshold.score_le_threshold hN hp
  norm_num at hs
  exact hc.trans_le hs

theorem bias_strip {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) (x : ℝ) :
    Strip (bias (N := N) F eta cost level) cost x := by
  intro i j
  exact MenuOccupationCertificate.certificate_strip hF heta horder hpremium hcost
    (by have := i.isLt; omega) (by have := j.isLt; omega) (le_max_right x 0)

def selector {N : ℕ} (F eta cost : ℝ) (level : ℕ → ℝ)
    (x : ℝ) (i : Fin (N + 1)) : Fin (N + 1) :=
  MeasurableFeedback.leastSelector (bias F eta cost level) cost x i

theorem selector_measurable {N : ℕ} {F : ℝ} (hF : 1 < F)
    (eta cost : ℝ) (level : ℕ → ℝ) :
    Measurable (fun p : ℝ × Fin (N + 1) => selector F eta cost level p.1 p.2) :=
  MeasurableFeedback.leastSelector_measurable _ _ (bias_continuous hF eta cost level)

theorem selector_calibrated {N : ℕ} (F eta cost : ℝ) (level : ℕ → ℝ)
    (x : ℝ) (i : Fin (N + 1)) (hne : selector F eta cost level x i ≠ i) :
    bias F eta cost level (selector F eta cost level x i) x =
      bias F eta cost level i x + cost :=
  MeasurableFeedback.leastSelector_calibrated_when_changed _ _ _ _ hne

theorem selector_in_continuation {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (x : ℝ) (i : Fin (N + 1)) :
    InContinuation (bias F eta cost level) cost x (selector F eta cost level x i) :=
  MeasurableFeedback.leastSelector_in_continuation _ _ _ _
    ((threshold_pos hF heta hN horder hpremium).trans_le hcost)
    (bias_strip hF heta horder hpremium hcost x)

theorem selector_idempotent {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (x : ℝ) (i : Fin (N + 1)) :
    selector F eta cost level x (selector F eta cost level x i) = selector F eta cost level x i :=
  MeasurableFeedback.leastSelector_idempotent _ _ _ _
    ((threshold_pos hF heta hN horder hpremium).trans_le hcost)
    (bias_strip hF heta horder hpremium hcost x)

theorem switching_set_isClosed {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) (i : Fin (N + 1)) :
    IsClosed {x : ℝ | selector F eta cost level x i ≠ i} :=
  MeasurableFeedback.leastSelector_switching_set_isClosed _ _ _
    ((threshold_pos hF heta hN horder hpremium).trans_le hcost)
    (bias_strip hF heta horder hpremium hcost) (bias_continuous hF eta cost level)

/-- One explicit Lipschitz constant for every label in the ordered menu. -/
def commonSlope (eta : ℝ) (level : ℕ → ℝ) (N : ℕ) : ℝ :=
  BiasRegularity.slopeBound eta (level 0) (level N)

theorem commonSlope_nonneg {level : ℕ → ℝ} {N : ℕ} {eta : ℝ} (heta : 0 ≤ eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b) :
    0 ≤ commonSlope eta level N := by
  apply BiasRegularity.slopeBound_nonneg heta
  by_cases hN : N = 0
  · simp [hN]
  · exact (horder 0 N (by omega) le_rfl).le

theorem bias_commonLipschitz {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    CommonLipschitz (bias (N := N) F eta cost level) (commonSlope eta level N) := by
  intro i x y
  obtain ⟨hab, hm⟩ := MenuOccupationCertificate.anchor_conditions horder hpremium i
  have hi := BiasRegularity.clampedValue_abs_sub_le hF heta.le hab
    (hm.imp id le_of_lt)
    (2 * PathCertificate.potential (FiniteMenuThreshold.costs F eta level) (cost / 2) i) x y
  have hb : level i ≤ level N := by
    by_cases heq : i.val = N
    · simp [heq]
    · exact (horder i N (by have := i.isLt; omega) le_rfl).le
  have hK : BiasRegularity.slopeBound eta (level 0) (level i) ≤ commonSlope eta level N := by
    unfold commonSlope BiasRegularity.slopeBound
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right hb _) heta.le)
  exact hi.trans (mul_le_mul_of_nonneg_right hK (abs_nonneg (x - y)))

/-- Every changed least-selector step is calibrated, so any continuous path
following such steps has no finite accumulation of its switching sequence.
This does not assert that these times are stochastic stopping times. -/
theorem selector_times_tendsto_atTop
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    {X : ℝ → ℝ} {t : ℕ → ℝ} {labels : ℕ → Fin (N + 1)}
    (hX : Continuous X) (hmono : Monotone t)
    (hchosen : ∀ n, labels (n + 1) = selector F eta cost level (X (t (n + 1))) (labels n))
    (hchanged : ∀ n, labels (n + 1) ≠ labels n) :
    Tendsto t atTop atTop := by
  apply CalibratedFeedback.calibrated_times_tendsto_atTop
    ((threshold_pos hF heta hN horder hpremium).trans_le hcost)
    (commonSlope_nonneg heta.le horder) (bias_commonLipschitz hF heta horder hpremium)
    (bias_strip hF heta horder hpremium hcost) hX hmono
  intro n
  have hc := selector_calibrated F eta cost level (X (t (n + 1))) (labels n)
    (by rw [← hchosen n]; exact hchanged n)
  rw [← hchosen n] at hc
  exact hc

theorem selector_finite_indices_before
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    {X : ℝ → ℝ} {t : ℕ → ℝ} {labels : ℕ → Fin (N + 1)}
    (hX : Continuous X) (hmono : Monotone t)
    (hchosen : ∀ n, labels (n + 1) = selector F eta cost level (X (t (n + 1))) (labels n))
    (hchanged : ∀ n, labels (n + 1) ≠ labels n) (T : ℝ) :
    Set.Finite {n | t n ≤ T} :=
  CalibratedFeedback.finite_indices_before_of_tendsto
    (selector_times_tendsto_atTop hF heta hN horder hpremium hcost hX hmono hchosen hchanged) T

end Switching.FiniteMenuFeedback
