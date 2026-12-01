import Switching.EdgeCeiling
import Switching.MenuCertificate
import Switching.PairCost
import Switching.BiasOscillation

/-!
# From a positive-part integral to the finite-menu strip

The strict tangent inequality for `Theta` now supplies the later-edge
ceiling used by `MenuCertificate`. The low-premium condition and ordered
labels supply the required lower endpoint inequality.

The first theorem accepts an abstract Theta and explicit pair representation.
The final concrete theorem uses the raw Gamma-normalized pair-cost integral:
Theta properties, pair representation, positivity, and anchor domination are
then discharged by the analytic modules. The final theorem also constructs
the integral bias and discharges its oscillation bounds. The first-edge bound
remains an input. No stochastic verification theorem is asserted.
-/

namespace Switching.AnalyticMenuCertificate

open Set PathCertificate

theorem later_endpoint_ge_eta {level : ℕ → ℝ} {N : ℕ} {eta : ℝ}
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    {a : ℕ} (ha : 0 < a) (hN : a ≤ N) : eta ≤ level a := by
  have h1 : 1 ≤ N := (Nat.succ_le_iff.mpr ha).trans hN
  have h01 := horder 0 1 (by omega) h1
  have he : eta < level 1 := by linarith
  by_cases ha1 : a = 1
  · simpa [ha1] using he.le
  · exact he.le.trans (horder 1 a (by omega) hN).le

/-- The exact later-edge hypothesis formerly supplied to the combinatorial
certificate follows from the analytic integral theorem. -/
theorem later_edge_lt_ceiling {c : ℕ → ℕ → ℝ} {level : ℕ → ℝ}
    {N : ℕ} (Theta : ℝ → ℝ) (eta k : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ t : ℝ, 0 < t → 1 + k * t < Theta t)
    (hrepresentation : ∀ a b, 0 < a → a < b → b ≤ N →
      2 * c a b = (level b - level a) *
        EdgeCeiling.sigma Theta eta ((level a + level b) / 2))
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    2 * c a b < eta ^ 2 / k := by
  rw [hrepresentation a b ha hab hb]
  exact EdgeCeiling.edge_lt_ceiling Theta eta k (level a) (level b) heta hk
    (later_endpoint_ge_eta horder hpremium ha ((Nat.le_of_lt hab).trans hb))
    (horder a b hab hb) hcont hzero hmono htangent

/-- Analytic integral assumptions, a first-edge bound, and bias oscillation
give all direct intervention inequalities at the size-based cost. -/
theorem all_direct_interventions_of_analytic_ceiling
    {X : Type*} {c : ℕ → ℕ → ℝ} {level : ℕ → ℝ} {N : ℕ} {C L : ℝ}
    (Theta : ℝ → ℝ) (eta k : ℝ)
    (F : ℕ → X → ℝ) (baseline : X → ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ t : ℝ, 0 < t → 1 + k * t < Theta t)
    (hrepresentation : ∀ a b, 0 < a → a < b → b ≤ N →
      2 * c a b = (level b - level a) *
        EdgeCeiling.sigma Theta eta ((level a + level b) / 2))
    (hL : 0 ≤ L) (hc0 : c 0 0 = 0)
    (hc : ∀ b, b ≤ N → 0 ≤ c 0 b)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hcost : SizeBound.sizeBound N C (eta ^ 2 / k) ≤ 2 * L)
    (hforward : ∀ a b x, a < b → b ≤ N →
      F b x - F a x ≤ 2 * max (c 0 a - c 0 b) 0)
    (hreverse : ∀ a b x, a < b → b ≤ N → F a x - F b x ≤ 2 * c a b)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : X) :
    (baseline x + F b x + 2 * potential c L b) -
      (baseline x + F a x + 2 * potential c L a) ≤ 2 * L := by
  apply MenuCertificate.all_direct_interventions_of_sizeBound F baseline hL hc0 hc hdom
    hfirst ?_ hcost hforward hreverse ha hb x
  intro i j hi hij hj
  exact (later_edge_lt_ceiling Theta eta k heta hk horder hpremium hcont hzero hmono
    htangent hrepresentation hi hij hj).le

theorem midpoint_above_eta {level : ℕ → ℝ} {N : ℕ} {eta : ℝ}
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) : eta < (level a + level b) / 2 := by
  have h0a : level 0 ≤ level a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (horder 0 a (by omega) ((Nat.le_of_lt hab).trans hb)).le
  have h1b : level 1 ≤ level b := by
    by_cases hb1 : b = 1
    · simp [hb1]
    · exact (horder 1 b (by omega) hb).le
  linarith

/-- Anchor domination is now a theorem for the actual pair-cost integral. -/
theorem gamma_cost_anchor_dominance {level : ℕ → ℝ} {N : ℕ} {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    PairCost.gammaCost F eta (level a) (level b) ≤
      PairCost.gammaCost F eta (level 0) (level b) := by
  by_cases ha : a = 0
  · simp [ha]
  have h0a := horder 0 a (by omega) ((Nat.le_of_lt hab).trans hb)
  have hab' := horder a b hab hb
  have h0b := horder 0 b (by omega) hb
  have hmab := midpoint_above_eta horder hpremium hab hb
  have hm0b := midpoint_above_eta horder hpremium (a := 0) (b := b) (by omega) hb
  have hs := SigmaGeometry.sigma_strictAntiOn (ThetaKernel.theta F) eta (F / (F + 1))
    heta (ThetaKernel.tangent_coefficient_pos hF) (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (ThetaKernel.theta_monotoneOn hF)
    (fun _ hx => ThetaKernel.theta_strict_tangent hF hx) hm0b hmab
    (by linarith : (level 0 + level b) / 2 < (level a + level b) / 2)
  have hpos := EdgeCeiling.sigma_pos (ThetaKernel.theta F) eta (F / (F + 1))
    ((level a + level b) / 2) heta (ThetaKernel.tangent_coefficient_pos hF) hmab
    (ThetaKernel.theta_continuousOn hF) (ThetaKernel.theta_zero hF)
    (ThetaKernel.theta_monotoneOn hF) (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)
  have hp := mul_le_mul (by linarith : level b - level a ≤ level b - level 0)
    hs.le hpos.le (sub_pos.mpr h0b).le
  rw [← PairCost.twice_gammaCost_eq_sigma hF hab' hmab,
    ← PairCost.twice_gammaCost_eq_sigma hF h0b hm0b] at hp
  linarith

/-- A concrete end-to-end analytic/finite-path strip certificate. Only the
first-edge bound and bias oscillation estimates remain to be supplied;
Theta properties, pair representation, positivity, and anchor domination
are proved for the raw Gamma-normalized pair-cost integrals. -/
theorem all_direct_interventions_of_gamma_cost
    {X : Type*} {level : ℕ → ℝ} {N : ℕ} {C L F eta : ℝ}
    (bias : ℕ → X → ℝ) (baseline : X → ℝ)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hL : 0 ≤ L)
    (hfirst : ∀ b, 0 < b → b ≤ N → PairCost.gammaCost F eta (level 0) (level b) ≤ C)
    (hcost : SizeBound.sizeBound N C ((1 + 1 / F) * eta ^ 2) ≤ 2 * L)
    (hforward : ∀ a b x, a < b → b ≤ N → bias b x - bias a x ≤
      2 * max (PairCost.gammaCost F eta (level 0) (level a) -
        PairCost.gammaCost F eta (level 0) (level b)) 0)
    (hreverse : ∀ a b x, a < b → b ≤ N → bias a x - bias b x ≤
      2 * PairCost.gammaCost F eta (level a) (level b))
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : X) :
    (baseline x + bias b x + 2 * potential (fun i j =>
      PairCost.gammaCost F eta (level i) (level j)) L b) -
    (baseline x + bias a x + 2 * potential (fun i j =>
      PairCost.gammaCost F eta (level i) (level j)) L a) ≤ 2 * L := by
  have hself : PairCost.gammaCost F eta (level 0) (level 0) = 0 := by
    simp [PairCost.gammaCost, PairCost.cost, PairCost.integrand, PairCost.pairCurve]
  apply MenuCertificate.all_direct_interventions_of_sizeBound bias baseline hL hself ?_ ?_
    hfirst ?_ hcost hforward hreverse ha hb x
  · intro j hj
    by_cases hj0 : j = 0
    · simp [hj0, hself]
    · exact (PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
        hF heta (horder 0 j (by omega) hj)
        (midpoint_above_eta horder hpremium (a := 0) (b := j) (by omega) hj)).le
  · intro i j hij hj
    exact gamma_cost_anchor_dominance hF heta horder hpremium hij hj
  · intro i j hi hij hj
    exact (PairCost.twice_gammaCost_lt_paperW hF heta
      (later_endpoint_ge_eta horder hpremium hi ((Nat.le_of_lt hij).trans hj))
      (horder i j hij hj)).le

/-- The concrete integral biases satisfy every direct-intervention inequality
on the nonnegative state space. Neither oscillation direction is assumed. -/
theorem concrete_bias_strip
    {level : ℕ → ℝ} {N : ℕ} {C L F eta : ℝ}
    (baseline : ℝ → ℝ) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hL : 0 ≤ L)
    (hfirst : ∀ b, 0 < b → b ≤ N → PairCost.gammaCost F eta (level 0) (level b) ≤ C)
    (hcost : SizeBound.sizeBound N C ((1 + 1 / F) * eta ^ 2) ≤ 2 * L)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (baseline x + BiasOscillation.bias F eta (level 0) (level b) x +
      2 * potential (fun i j => PairCost.gammaCost F eta (level i) (level j)) L b) -
    (baseline x + BiasOscillation.bias F eta (level 0) (level a) x +
      2 * potential (fun i j => PairCost.gammaCost F eta (level i) (level j)) L a) ≤
      2 * L := by
  let bias : ℕ → Ici (0 : ℝ) → ℝ :=
    fun b x => BiasOscillation.bias F eta (level 0) (level b) x
  apply all_direct_interventions_of_gamma_cost bias (fun x => baseline x) hF heta
    horder hpremium hL hfirst hcost ?_ ?_ ha hb ⟨x, hx⟩
  · intro i j y hij hj
    have h0i : level 0 ≤ level i := by
      by_cases hi : i = 0
      · simp [hi]
      · exact (horder 0 i (by omega) ((Nat.le_of_lt hij).trans hj)).le
    have hmi : level 0 = level i ∨ eta < (level 0 + level i) / 2 := by
      by_cases hi : i = 0
      · simp [hi]
      · exact Or.inr (midpoint_above_eta horder hpremium (by omega)
          ((Nat.le_of_lt hij).trans hj))
    exact BiasOscillation.bias_forward_le hF heta h0i (horder i j hij hj) hmi
      (midpoint_above_eta horder hpremium (by omega) hj) y.property
  · intro i j y hij hj
    exact BiasOscillation.bias_reverse_le hF heta (horder i j hij hj)
      (midpoint_above_eta horder hpremium hij hj) y.property

end Switching.AnalyticMenuCertificate
