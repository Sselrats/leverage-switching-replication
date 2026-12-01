import ItoPort.ActualCIRControl
import Switching.GeometricMeasureMenus

/-!
# The sharp menu-size threshold and actual CIR inactivity

The first-edge maximum below uses actual Gamma-normalized pair integrals.
The strict later-edge ceiling is proved analytically, not assumed. Combining
these facts with the finite-path maximum gives the size bound, including its
strict case. The actual stopping-time control theorem then supplies inactivity
for every initial label on an a.e.-continuous supplied Brownian basis.
-/

noncomputable section
namespace ItoPort.ActualMenuSize
open Switching MeasureTheory ProbabilityTheory Filter Set PathCertificate
open scoped NNReal ENNReal Topology

/-- The manuscript's maximum anchor pair cost. -/
def anchorMax (F eta : ℝ) (level : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) : ℝ :=
  (Finset.Icc 1 N).sup' ⟨1, by simp [hN]⟩ (fun b => FiniteMenuThreshold.costs F eta level 0 b)

theorem first_le_anchorMax (F eta : ℝ) (level : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    {b : ℕ} (hb : 0 < b) (hbN : b ≤ N) :
    FiniteMenuThreshold.costs F eta level 0 b ≤ anchorMax F eta level N hN :=
  Finset.le_sup' _ (Finset.mem_Icc.mpr ⟨hb, hbN⟩)

/-- A strict version of the weighted-path representation. -/
theorem strict_representation {c : ℕ → ℕ → ℝ} {N : ℕ} {C W : ℝ}
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hlater : ∀ a b, 0 < a → a < b → b ≤ N → 2 * c a b < W)
    {b k : ℕ} {s : ℝ} (hp : CostPath c b k s) :
    b ≤ N → (b = 0 ∧ k = 0 ∧ s = 0) ∨
      ∃ p : SizeBound.WeightedPath, p.edgeCount = k ∧ p.first + p.later.sum = 2 * s ∧
        p.first ≤ 2 * C ∧ ∀ z ∈ p.later, z < W := by
  induction hp with
  | zero => exact fun _ => Or.inl ⟨rfl, rfl, rfl⟩
  | @step a b k s hab hp ih =>
    intro hb
    rcases ih (hab.le.trans hb) with ⟨ha, hk, hs⟩ | ⟨p, hk, hs, hf, ht⟩
    · subst a; subst k; subst s
      exact Or.inr ⟨⟨2 * c 0 b, []⟩, rfl, by simp,
        mul_le_mul_of_nonneg_left (hfirst b hab hb) (by norm_num), by simp⟩
    · let q : SizeBound.WeightedPath := ⟨p.first, p.later ++ [2 * c a b]⟩
      have ha : 0 < a := by
        have := SizeBound.edgeCount_pos p
        have := hp.length_le_end
        omega
      refine Or.inr ⟨q, ?_, ?_, hf, ?_⟩
      · dsimp [q, SizeBound.WeightedPath.edgeCount] at hk ⊢
        simp only [List.length_append, List.length_singleton]
        omega
      · dsimp [q]
        simp only [List.sum_append, List.sum_singleton]
        linarith
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact ht z hz
        · have he : z = 2 * c a b := by simpa using hz
          rw [he]
          exact hlater a b ha hab hb

section Analytic
variable {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
  (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
  (horder : ∀ a b, a < b → b ≤ N → level a < level b)
  (hpremium : eta < (level 0 + level 1) / 2)

include hF heta horder hpremium in
theorem anchorMax_pos : 0 < anchorMax F eta level N hN := by
  have hp : 0 < FiniteMenuThreshold.costs F eta level 0 1 :=
    PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      hF heta (horder 0 1 Nat.zero_lt_one hN) hpremium
  exact hp.trans_le (first_le_anchorMax F eta level N hN Nat.zero_lt_one hN)

include hF heta horder hpremium in
theorem later_edge_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    2 * FiniteMenuThreshold.costs F eta level a b < GeometricMenu.ceiling F eta :=
  PairCost.twice_gammaCost_lt_paperW hF heta
    (AnalyticMenuCertificate.later_endpoint_ge_eta horder hpremium ha (hab.le.trans hb))
    (horder a b hab hb)

theorem anchorMax_le_threshold :
    anchorMax F eta level N hN ≤ FiniteMenuThreshold.gammaThreshold F eta level N := by
  apply Finset.sup'_le
  intro b hb
  obtain ⟨hbpos, hbN⟩ := Finset.mem_Icc.mp hb
  have hs := FiniteMenuThreshold.score_le_threshold hbN
    (CostPath.step (c := FiniteMenuThreshold.costs F eta level) hbpos CostPath.zero)
  change _ ≤ FiniteMenuThreshold.threshold (FiniteMenuThreshold.costs F eta level) N
  convert hs using 1
  norm_num

include hF heta horder hpremium in
theorem sharp_size_bound :
    anchorMax F eta level N hN ≤ FiniteMenuThreshold.gammaThreshold F eta level N ∧
    FiniteMenuThreshold.gammaThreshold F eta level N ≤
      SizeBound.sizeBound N (anchorMax F eta level N hN) (GeometricMenu.ceiling F eta) := by
  refine ⟨anchorMax_le_threshold hN, ?_⟩
  obtain ⟨b, k, s, hb, hp, heq⟩ :=
    FiniteMenuThreshold.threshold_attained (FiniteMenuThreshold.costs F eta level) N
  unfold FiniteMenuThreshold.gammaThreshold
  rw [← heq]
  have hC := (anchorMax_pos hF heta hN horder hpremium).le
  have hcoef : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  rcases strict_representation (fun b hb hbN => first_le_anchorMax F eta level N hN hb hbN)
    (fun a b ha hab hb => later_edge_lt hF heta horder hpremium ha hab hb) hp hb with
    ⟨_, hk, hs⟩ | ⟨p, hk, hs, hf, ht⟩
  · subst k; subst s
    simp only [mul_zero, Nat.cast_zero, zero_add, zero_div]
    unfold SizeBound.sizeBound
    positivity
  · have hlen : p.edgeCount ≤ N := by rw [hk]; exact hp.length_le_end.trans hb
    have hh := SizeBound.score_le_sizeBound p N _ _ hlen hf (fun z hz => (ht z hz).le)
    simpa only [SizeBound.WeightedPath.score, hk, hs] using hh

include hF heta horder hpremium in
theorem strict_size_bound (hN2 : 2 ≤ N)
    (hsmall : anchorMax F eta level N hN < GeometricMenu.ceiling F eta) :
    FiniteMenuThreshold.gammaThreshold F eta level N <
      SizeBound.sizeBound N (anchorMax F eta level N hN) (GeometricMenu.ceiling F eta) := by
  obtain ⟨b, k, s, hb, hp, heq⟩ :=
    FiniteMenuThreshold.threshold_attained (FiniteMenuThreshold.costs F eta level) N
  unfold FiniteMenuThreshold.gammaThreshold
  rw [← heq]
  rcases strict_representation (fun b hb hbN => first_le_anchorMax F eta level N hN hb hbN)
    (fun a b ha hab hb => later_edge_lt hF heta horder hpremium ha hab hb) hp hb with
    ⟨_, hk, hs⟩ | ⟨p, hk, hs, hf, ht⟩
  · subst k; subst s
    simp only [mul_zero, Nat.cast_zero, zero_add, zero_div]
    have hC := anchorMax_pos hF heta hN horder hpremium
    have hcoef : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
    unfold SizeBound.sizeBound
    positivity
  · have hlen : p.edgeCount ≤ N := by rw [hk]; exact hp.length_le_end.trans hb
    have hh := SizeBound.score_lt_sizeBound p N _ _ hN2 hsmall hlen hf ht
    simpa only [SizeBound.WeightedPath.score, hk, hs] using hh

include hF heta horder hpremium in
theorem threshold_eq_anchorMax (hlarge : GeometricMenu.ceiling F eta ≤ anchorMax F eta level N hN) :
    FiniteMenuThreshold.gammaThreshold F eta level N = anchorMax F eta level N hN := by
  have hh := sharp_size_bound hF heta hN horder hpremium
  rw [SizeBound.sizeBound_of_W_le N _ _ hlarge] at hh
  exact le_antisymm hh.2 hh.1
end Analytic

/-- The geometric asymptotics concern the same threshold used by actual control. -/
theorem geometric_threshold_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) (N : ℕ) :
    Tendsto (fun R : ℝ => FiniteMenuThreshold.gammaThreshold F eta
      (GeometricMenu.level eta R) N) atTop
      (𝓝 (SizeBound.uniformBound N (GeometricMenu.ceiling F eta))) :=
  GeometricMenu.pathThreshold_tendsto hF heta N

theorem geometric_anchorMax_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun R : ℝ => anchorMax F eta (GeometricMenu.level eta R) N hN) atTop
      (𝓝 (GeometricMenu.ceiling F eta / 2)) :=
  GeometricMenu.anchorMax_tendsto hF heta N hN

/-- All maximizing actual-cost paths eventually traverse every level. -/
theorem geometric_unique_maximizer {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop, ∀ b k s, b ≤ N →
      CostPath (FiniteMenuThreshold.costs F eta (GeometricMenu.level eta R)) b k s →
      (2 * s / ((k : ℝ) + 1) =
          FiniteMenuThreshold.gammaThreshold F eta (GeometricMenu.level eta R) N ↔
        b = N ∧ k = N ∧ s = ∑ h ∈ Finset.range N,
          GeometricMenu.pairCost F eta R h (h + 1)) :=
  GeometricMenu.eventually_unique_full_path hF heta N hN

/-- Thus the size coefficient cannot be reduced uniformly over actual Gamma menus. -/
theorem optimal_size_coefficient {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (N : ℕ) (hN : 1 ≤ N) (K : ℝ)
    (hbound : ∀ R : ℝ, 1 < R →
      FiniteMenuThreshold.gammaThreshold F eta (GeometricMenu.level eta R) N ≤
        anchorMax F eta (GeometricMenu.level eta R) N hN +
        K * max (GeometricMenu.ceiling F eta -
          anchorMax F eta (GeometricMenu.level eta R) N hN) 0) :
    ((N : ℝ) - 1) / ((N : ℝ) + 1) ≤ K :=
  GeometricMenu.optimal_size_coefficient_positivePart hF heta N hN K hbound

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

theorem value_eq_anchor_of_size_bound (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (hc : 0 < cost)
    (hcost : SizeBound.sizeBound N (anchorMax F eta level N hN)
      (GeometricMenu.ceiling F eta) ≤ cost) (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i) (fun _ => 0)
      eta cost hc.le 𝓕 initialLabel = (PairCost.meanReward eta (level 0) : EReal) :=
  (ActualCIRControl.value_eq_anchor_iff_threshold_le hBF hcont hnull F x hF hx
    heta horder hpremium hc initialLabel).2
      ((sharp_size_bound hF heta hN horder hpremium).2.trans hcost)

theorem value_eq_anchor_of_max (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (hc : 0 < cost)
    (hcost : max (anchorMax F eta level N hN) (GeometricMenu.ceiling F eta) ≤ cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i) (fun _ => 0)
      eta cost hc.le 𝓕 initialLabel = (PairCost.meanReward eta (level 0) : EReal) :=
  value_eq_anchor_of_size_bound hBF hcont hnull F x hF hx heta hN horder hpremium hc
    ((SizeBound.sizeBound_le_max N _ _).trans hcost) initialLabel
/-- The sharpness family has exactly this actual stochastic inactivity threshold. -/
theorem geometric_value_eq_anchor_iff {R : ℝ} (heta : 0 < eta) (hR : 1 < R)
    (hc : 0 < cost) (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => GeometricMenu.level eta R i)
      (fun _ => 0) eta cost hc.le 𝓕 initialLabel = (PairCost.meanReward eta eta : EReal) ↔
      FiniteMenuThreshold.gammaThreshold F eta (GeometricMenu.level eta R) N ≤ cost := by
  have hp : eta < (GeometricMenu.level eta R 0 + GeometricMenu.level eta R 1) / 2 := by
    simp only [GeometricMenu.level]
    linarith
  exact ActualCIRControl.value_eq_anchor_iff_threshold_le hBF hcont hnull F x hF hx
    heta (fun a b hab _ => GeometricMenu.level_strictMono eta hR hab) hp hc initialLabel

end Control
end ItoPort.ActualMenuSize
