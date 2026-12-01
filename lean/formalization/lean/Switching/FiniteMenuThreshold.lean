import Switching.GeometricMenu
import Switching.AnalyticMenuCertificate

/-!
# The exact finite-path threshold and a concrete bias strip

The threshold is the actual maximum over the finite enumeration of all
anchored increasing cost paths. The zero-edge path enforces nonnegative
thresholds. The maximum is equivalent to the normalized inequality for
every path, and any nonnegative cost below it has a nonempty strict-surplus
path. For an ordered low-premium menu of actual Gamma-density pair costs,
the threshold directly supplies the concrete bias-plus-potential strip.

No size bound, first-edge bound, assumed oscillation estimate, or assumed
path enumeration is used by the concrete strip theorem. These statements
are deterministic integral and finite-path results. They do not identify
the threshold with a stochastic-control gain or inactivity threshold.
-/

noncomputable section

namespace Switching.FiniteMenuThreshold

open Set PathCertificate

/-- The finite maximum includes the zero-edge path, whose score is zero. -/
def threshold (c : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (GeometricMenu.allPaths c N).sup' (GeometricMenu.allPaths_nonempty c N)
    GeometricMenu.recordScore

theorem score_le_threshold {c : ℕ → ℕ → ℝ} {N b k : ℕ} {s : ℝ}
    (hb : b ≤ N) (hp : CostPath c b k s) :
    2 * s / ((k : ℝ) + 1) ≤ threshold c N :=
  Finset.le_sup' GeometricMenu.recordScore ((GeometricMenu.mem_allPaths_iff c N b k s).2 ⟨hb, hp⟩)

theorem threshold_nonneg (c : ℕ → ℕ → ℝ) (N : ℕ) : 0 ≤ threshold c N := by
  simpa using score_le_threshold (Nat.zero_le N) (CostPath.zero (c := c))

/-- A maximizing record is a genuine path, not merely a supremum bound. -/
theorem threshold_attained (c : ℕ → ℕ → ℝ) (N : ℕ) :
    ∃ b k s, b ≤ N ∧ CostPath c b k s ∧
      2 * s / ((k : ℝ) + 1) = threshold c N := by
  obtain ⟨⟨b, k, s⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup'
    (GeometricMenu.allPaths_nonempty c N) GeometricMenu.recordScore
  obtain ⟨hb, hp⟩ := (GeometricMenu.mem_allPaths_iff c N b k s).1 hmem
  exact ⟨b, k, s, hb, hp, heq.symm⟩

/-- The zero path handles `lambda >= 0` inside the equivalence itself. -/
theorem threshold_le_iff {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ} :
    threshold c N ≤ lambda ↔
      ∀ b k s, b ≤ N → CostPath c b k s → 2 * s ≤ ((k : ℝ) + 1) * lambda := by
  constructor
  · intro ht b k s hb hp
    have hs := (score_le_threshold hb hp).trans ht
    have hd : 0 < (k : ℝ) + 1 := by positivity
    have hh := (div_le_iff₀ hd).1 hs
    simpa only [mul_comm] using hh
  · intro hpath
    apply Finset.sup'_le
    rintro ⟨b, k, s⟩ hmem
    obtain ⟨hb, hp⟩ := (GeometricMenu.mem_allPaths_iff c N b k s).1 hmem
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    simpa only [mul_comm] using hpath b k s hb hp

theorem threshold_le_iff_nonempty_paths {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ} :
    threshold c N ≤ lambda ↔ 0 ≤ lambda ∧
      ∀ b k s, b ≤ N → CostPath c b k s → 0 < k →
        2 * s ≤ ((k : ℝ) + 1) * lambda := by
  constructor
  · intro ht
    exact ⟨(threshold_nonneg c N).trans ht, fun b k s hb hp _ =>
      threshold_le_iff.mp ht b k s hb hp⟩
  · rintro ⟨hlambda, hpath⟩
    apply threshold_le_iff.mpr
    intro b k s hb hp
    cases hp with
    | zero => simpa using hlambda
    | step hab hp => exact hpath _ _ _ hb (CostPath.step hab hp) (by omega)

/-- Below the threshold, a nonnegative intervention cost has a nonempty
path with strictly positive surplus. The maximizer supplies the witness. -/
theorem exists_strict_surplus {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hbelow : lambda < threshold c N) :
    ∃ b k s, b ≤ N ∧ CostPath c b k s ∧ 0 < k ∧
      ((k : ℝ) + 1) * lambda < 2 * s := by
  obtain ⟨b, k, s, hb, hp, heq⟩ := threshold_attained c N
  have hs : lambda < 2 * s / ((k : ℝ) + 1) := by rwa [heq]
  have hk : 0 < k := by
    cases hp with
    | zero => simp only [Nat.cast_zero, zero_add, mul_zero, zero_div] at hs; linarith
    | step _ _ => omega
  refine ⟨b, k, s, hb, hp, hk, ?_⟩
  have h := (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).1 hs
  simpa only [mul_comm] using h

theorem strict_surplus_iff_below {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda) :
    (∃ b k s, b ≤ N ∧ CostPath c b k s ∧ 0 < k ∧
      ((k : ℝ) + 1) * lambda < 2 * s) ↔ lambda < threshold c N := by
  constructor
  · rintro ⟨b, k, s, hb, hp, _, hsurplus⟩
    have hscore : lambda < 2 * s / ((k : ℝ) + 1) :=
      (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 (by
        simpa only [mul_comm] using hsurplus)
    exact hscore.trans_le (score_le_threshold hb hp)
  · exact exists_strict_surplus hlambda

/-- `lambda` is the original cost; the path potential uses `L=lambda/2`. -/
theorem anchored_bound_of_threshold {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hcost : threshold c N ≤ lambda) :
    ∀ b w, b ≤ N → AnchoredPath c (lambda / 2) b w → w ≤ lambda / 2 := by
  apply normalized_path_bound_iff.mp
  intro b k s hb hp
  have hs := threshold_le_iff.mp hcost b k s hb hp
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hs

theorem threshold_le_iff_potential_bound {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b) :
    threshold c N ≤ lambda ↔ ∀ b, b ≤ N → potential c (lambda / 2) b ≤ lambda / 2 := by
  constructor
  · intro hcost
    have hlambda := (threshold_nonneg c N).trans hcost
    exact (anchored_bound_iff_potential_bound (by linarith) hdom).mp
      (anchored_bound_of_threshold hcost)
  · intro hpotential
    have hlambda : 0 ≤ lambda := by
      have hzero := hpotential 0 (Nat.zero_le N)
      simp only [potential_zero] at hzero
      linarith
    have hpath := (anchored_bound_iff_potential_bound (by linarith) hdom).mpr hpotential
    have hs := normalized_path_bound_iff.mpr hpath
    apply threshold_le_iff.mpr
    intro b k s hb hp
    have hh := hs b k s hb hp
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh

/-- Raw pair costs on any supplied menu; ordering is required by analytic
theorems below, not by the definition of the finite maximum. -/
def costs (F eta : ℝ) (level : ℕ → ℝ) (a b : ℕ) : ℝ :=
  PairCost.gammaCost F eta (level a) (level b)

def gammaThreshold (F eta : ℝ) (level : ℕ → ℝ) (N : ℕ) : ℝ :=
  threshold (costs F eta level) N

theorem gammaThreshold_le_iff {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ} {lambda : ℝ} :
    gammaThreshold F eta level N ≤ lambda ↔
      ∀ b k s, b ≤ N → CostPath (costs F eta level) b k s →
        2 * s ≤ ((k : ℝ) + 1) * lambda := threshold_le_iff

theorem gamma_exists_strict_surplus {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hbelow : lambda < gammaThreshold F eta level N) :
    ∃ b k s, b ≤ N ∧ CostPath (costs F eta level) b k s ∧ 0 < k ∧
      ((k : ℝ) + 1) * lambda < 2 * s :=
  exists_strict_surplus hlambda hbelow

/-- The exact finite-path threshold directly supplies every intervention
inequality for the concrete integral bias. No size or first-edge bound is
needed, and both bias oscillation estimates are derived analytically. -/
theorem concrete_bias_strip_of_threshold
    {level : ℕ → ℝ} {N : ℕ} {lambda F eta : ℝ}
    (baseline : ℝ → ℝ) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : gammaThreshold F eta level N ≤ lambda)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (baseline x + BiasOscillation.bias F eta (level 0) (level b) x +
      2 * potential (costs F eta level) (lambda / 2) b) -
    (baseline x + BiasOscillation.bias F eta (level 0) (level a) x +
      2 * potential (costs F eta level) (lambda / 2) a) ≤ lambda := by
  have hlambda : 0 ≤ lambda := (threshold_nonneg _ _).trans hcost
  have hself : costs F eta level 0 0 = 0 := by
    simp [costs, PairCost.gammaCost, PairCost.cost, PairCost.integrand, PairCost.pairCurve]
  let bias : ℕ → Ici (0 : ℝ) → ℝ :=
    fun j y => BiasOscillation.bias F eta (level 0) (level j) y
  have hstrip := all_direct_interventions (c := costs F eta level)
    (L := lambda / 2) (N := N) bias (fun y => baseline y)
    (by linarith) hself
  have hnonneg : ∀ j, j ≤ N → 0 ≤ costs F eta level 0 j := by
    intro j hj
    by_cases hj0 : j = 0
    · simpa [hj0] using hself.ge
    · exact (PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
        hF heta (horder 0 j (by omega) hj)
        (AnalyticMenuCertificate.midpoint_above_eta horder hpremium (a := 0) (b := j)
          (by omega) hj)).le
  have hdom : ∀ i j, i < j → j ≤ N → costs F eta level i j ≤ costs F eta level 0 j := by
    intro i j hij hj
    exact AnalyticMenuCertificate.gamma_cost_anchor_dominance hF heta horder hpremium hij hj
  have hforward : ∀ i j y, i < j → j ≤ N → bias j y - bias i y ≤
      2 * max (costs F eta level 0 i - costs F eta level 0 j) 0 := by
    intro i j y hij hj
    have h0i : level 0 ≤ level i := by
      by_cases hi : i = 0
      · simp [hi]
      · exact (horder 0 i (by omega) ((Nat.le_of_lt hij).trans hj)).le
    have hmi : level 0 = level i ∨ eta < (level 0 + level i) / 2 := by
      by_cases hi : i = 0
      · simp [hi]
      · exact Or.inr (AnalyticMenuCertificate.midpoint_above_eta horder hpremium
          (by omega) ((Nat.le_of_lt hij).trans hj))
    exact BiasOscillation.bias_forward_le hF heta h0i (horder i j hij hj) hmi
      (AnalyticMenuCertificate.midpoint_above_eta horder hpremium (by omega) hj) y.property
  have hreverse : ∀ i j y, i < j → j ≤ N → bias i y - bias j y ≤
      2 * costs F eta level i j := by
    intro i j y hij hj
    exact BiasOscillation.bias_reverse_le hF heta (horder i j hij hj)
      (AnalyticMenuCertificate.midpoint_above_eta horder hpremium hij hj) y.property
  have h := hstrip hnonneg hdom (anchored_bound_of_threshold hcost) hforward hreverse ha hb ⟨x, hx⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

end Switching.FiniteMenuThreshold
