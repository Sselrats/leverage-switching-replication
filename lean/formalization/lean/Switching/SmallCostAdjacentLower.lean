import Switching.AdjacentOccupation
import Switching.GeneralSmallCostPair

/-!
# Simultaneous small-cost adjacent bands and an attained menu lower bound

Distinct nonnegative levels have strictly reverse-ordered reward crossings.
Positive separated neighborhoods of these crossings allow simultaneous
selection of actual optimal pair bands. The nested-pair construction then
produces an original feasible menu vector with the exact sum of actual pair
value increments. This is a lower bound, not the all-direct-jump upper bound.
-/

noncomputable section
namespace Switching.SmallCostAdjacentLower
open Set Filter MeasureTheory
open scoped BigOperators Topology

variable {N : ℕ}

def crossing (eta : ℝ) (level : Fin (N + 1) → ℝ) (r : Fin N) : ℝ :=
  PairArea.peak eta (level r.castSucc) (level r.succ)

def pairValue (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) (r : Fin N) : ℝ :=
  BalancedPremium.value F 1 (PairBandValue.levels (level r.castSucc) (level r.succ))
    (fun _ => 0) cost eta

def incrementSum (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) : ℝ :=
  PairCost.meanReward eta (level 0) +
    ∑ r, (pairValue F eta level cost r - PairCost.meanReward eta (level r.castSucc))

theorem adjacent_level_lt {level : Fin (N + 1) → ℝ} (hlevel : StrictMono level) (r : Fin N) :
    level r.castSucc < level r.succ :=
  hlevel (show r.castSucc < r.succ by change r.val < r.val + 1; omega)

theorem midpoint_pos {level : Fin (N + 1) → ℝ}
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) (r : Fin N) :
    0 < (level r.castSucc + level r.succ) / 2 := by
  have h0 := hnonneg r.castSucc
  have hlt := adjacent_level_lt hlevel r
  linarith

theorem crossing_pos {eta : ℝ} {level : Fin (N + 1) → ℝ} (heta : 0 < eta)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) (r : Fin N) :
    0 < crossing eta level r := PairArea.peak_pos heta (midpoint_pos hnonneg hlevel r)

theorem crossing_strictAnti {eta : ℝ} {level : Fin (N + 1) → ℝ} (heta : 0 < eta)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) : StrictAnti (crossing eta level) := by
  intro r s hrs
  have hcast : level r.castSucc < level s.castSucc :=
    hlevel (show r.castSucc < s.castSucc from hrs)
  have hsucc : level r.succ < level s.succ :=
    hlevel (show r.succ < s.succ by change r.val + 1 < s.val + 1; exact Nat.add_lt_add_right hrs 1)
  exact div_lt_div_of_pos_left heta (midpoint_pos hnonneg hlevel r) (by linarith)

/-- A finite strictly reverse-ordered positive family admits a single
positive radius which separates all closed crossing neighborhoods. -/
theorem exists_separated_neighborhoods_of_strictAnti (p : Fin N → ℝ)
    (hp : ∀ r, 0 < p r) (hanti : StrictAnti p) :
    ∃ a b : Fin N → ℝ, (∀ r, 0 < a r ∧ a r < p r ∧ p r < b r) ∧
      (∀ r s, r < s → b s < a r) := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝 0, ∀ r, d < p r :=
    eventually_all.mpr (fun r => eventually_lt_nhds (hp r))
  have hgap : ∀ᶠ d : ℝ in 𝓝 0, ∀ r s, r < s → 2 * d < p r - p s := by
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro s
    by_cases hrs : r < s
    · have hd : Tendsto (fun d : ℝ => 2 * d) (𝓝 0) (𝓝 0) := by
        simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 0) (𝓝 2)).mul
          (tendsto_id : Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0)))
      exact (hd.eventually (eventually_lt_nhds (sub_pos.mpr (hanti hrs)))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hrs h).elim
  have hall : ∀ᶠ d : ℝ in 𝓝[>] 0,
      0 < d ∧ (∀ r, d < p r) ∧ (∀ r s, r < s → 2 * d < p r - p s) := by
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
      hgap.filter_mono nhdsWithin_le_nhds] with d hd hs hg
    exact ⟨hd, hs, hg⟩
  obtain ⟨d, hd, hs, hg⟩ := hall.exists
  refine ⟨fun r => p r - d, fun r => p r + d, ?_, ?_⟩
  · intro r
    have h := hs r
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  · intro r s hrs
    have h := hg r s hrs
    dsimp
    linarith

theorem exists_separated_neighborhoods {eta : ℝ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ a b : Fin N → ℝ,
      (∀ r, 0 < a r ∧ a r < crossing eta level r ∧ crossing eta level r < b r) ∧
      (∀ r s, r < s → b s < a r) :=
  exists_separated_neighborhoods_of_strictAnti _ (crossing_pos heta hnonneg hlevel)
    (crossing_strictAnti heta hnonneg hlevel)

/-- Every property of the selected bands concerns the actual pair value,
actual roots, actual area integral, and actual normalized band objective. -/
structure OptimalBands (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ)
    (u w : Fin N → ℝ) : Prop where
  positive : ∀ r, 0 < u r
  lower_lt_peak : ∀ r, u r < crossing eta level r
  peak_lt_upper : ∀ r, crossing eta level r < w r
  separated : ∀ r s, r < s → w s ≤ u r
  lower_root : ∀ r, PairArea.curve F eta (level r.castSucc) (level r.succ) (u r) =
    pairValue F eta level cost r
  upper_root : ∀ r, PairArea.curve F eta (level r.castSucc) (level r.succ) (w r) =
    pairValue F eta level cost r
  area_eq : ∀ r, PairArea.area F eta (level r.castSucc) (level r.succ)
    (pairValue F eta level cost r) = 2 * cost
  objective_eq : ∀ r, PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) (u r) (w r) =
    pairValue F eta level cost r

theorem OptimalBands.ordered {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hb : OptimalBands F eta level cost u w) (r : Fin N) : u r < w r :=
  (hb.lower_lt_peak r).trans (hb.peak_lt_upper r)

theorem OptimalBands.feasible {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hb : OptimalBands F eta level cost u w) (hF : 1 < F) :
    BalancedOccupation.Feasible F (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w) :=
  AdjacentOccupation.feasible hF u w hb.positive hb.ordered hb.separated

theorem OptimalBands.menu_objective_eq {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hb : OptimalBands F eta level cost u w) (hF : 1 < F) :
    OccupationGap.objective (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w)
      (fun k => GeneratorIdentity.reward eta (level k)) cost = incrementSum F eta level cost := by
  rw [AdjacentOccupation.objective_eq hF u w hb.positive hb.ordered hb.separated]
  simp only [hb.objective_eq, incrementSum]

theorem OptimalBands.incrementSum_le_value {F eta cost : ℝ} {level : Fin (N + 1) → ℝ}
    {u w : Fin N → ℝ} (hb : OptimalBands F eta level cost u w) (hF : 1 < F) (hcost : 0 ≤ cost) :
    incrementSum F eta level cost ≤ BalancedPremium.value F N level (fun _ => 0) cost eta := by
  have h := AdjacentOccupation.sum_pairs_le_value hF hcost u w hb.positive hb.ordered hb.separated eta level
  simpa only [hb.objective_eq, incrementSum] using h

/-- A finite intersection of the actual pair localization results supplies
all adjacent optimal bands at the same small positive cost. -/
theorem eventually_optimalBands {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∃ u w : Fin N → ℝ, OptimalBands F eta level cost u w := by
  obtain ⟨a, b, hab, hsep⟩ := exists_separated_neighborhoods heta hnonneg hlevel
  have hevents : ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ r : Fin N, ∃ u w,
      0 < u ∧ a r < u ∧ u < crossing eta level r ∧ crossing eta level r < w ∧ w < b r ∧
      PairArea.curve F eta (level r.castSucc) (level r.succ) u = pairValue F eta level cost r ∧
      PairArea.curve F eta (level r.castSucc) (level r.succ) w = pairValue F eta level cost r ∧
      PairArea.area F eta (level r.castSucc) (level r.succ) (pairValue F eta level cost r) = 2 * cost ∧
      PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) u w =
        pairValue F eta level cost r := by
    apply eventually_all.mpr
    intro r
    exact GeneralSmallCostPair.eventually_band_in_neighborhood hF heta (hnonneg r.castSucc)
      (adjacent_level_lt hlevel r) (hab r).1 (hab r).2.1 (hab r).2.2
  filter_upwards [hevents] with cost hc
  choose u w hu hau hup hpw hwb hrootu hrootw harea hobj using hc
  refine ⟨u, w, ⟨hu, hup, hpw, ?_, hrootu, hrootw, harea, hobj⟩⟩
  intro r s hrs
  exact ((hwb s).trans ((hsep r s hrs).trans (hau r))).le

/-- The simultaneous pair optimizers form an actual vector in the original
feasible class, with objective equal to the sum of actual pair-value increments. -/
theorem eventually_exists_feasible {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∃ u w : Fin N → ℝ,
      OptimalBands F eta level cost u w ∧
      BalancedOccupation.Feasible F (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w) ∧
      OccupationGap.objective (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w)
        (fun k => GeneratorIdentity.reward eta (level k)) cost = incrementSum F eta level cost := by
  filter_upwards [eventually_optimalBands hF heta hnonneg hlevel] with cost hc
  obtain ⟨u, w, hb⟩ := hc
  exact ⟨u, w, hb, hb.feasible hF, hb.menu_objective_eq hF⟩

/-- This lower bound holds for every positive premium, including above or
at any adjacent midpoint. Only the separate upper bound is still needed. -/
theorem eventually_incrementSum_le_value {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      incrementSum F eta level cost ≤ BalancedPremium.value F N level (fun _ => 0) cost eta := by
  filter_upwards [eventually_optimalBands hF heta hnonneg hlevel,
    self_mem_nhdsWithin] with cost hc hcost
  obtain ⟨u, w, hb⟩ := hc
  exact hb.incrementSum_le_value hF hcost.le

/-- The eventual statement is an actual positive interval of costs. The
attaining vector has only adjacent switching atoms; this theorem does not
claim that it attains the supremum over all direct jumps. -/
theorem exists_cost_interval {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w : Fin N → ℝ, OptimalBands F eta level cost u w ∧
        BalancedOccupation.Feasible F (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w) ∧
        OccupationGap.objective (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w)
          (fun k => GeneratorIdentity.reward eta (level k)) cost = incrementSum F eta level cost ∧
        incrementSum F eta level cost ≤ BalancedPremium.value F N level (fun _ => 0) cost eta := by
  have h : ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∃ u w : Fin N → ℝ,
      OptimalBands F eta level cost u w ∧
      BalancedOccupation.Feasible F (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w) ∧
      OccupationGap.objective (AdjacentOccupation.occupation F u w) (AdjacentOccupation.switching F u w)
        (fun k => GeneratorIdentity.reward eta (level k)) cost = incrementSum F eta level cost ∧
      incrementSum F eta level cost ≤ BalancedPremium.value F N level (fun _ => 0) cost eta := by
    filter_upwards [eventually_exists_feasible hF heta hnonneg hlevel,
      eventually_incrementSum_le_value hF heta hnonneg hlevel] with cost hc hv
    obtain ⟨u, w, hb, hf, heq⟩ := hc
    exact ⟨u, w, hb, hf, heq, hv⟩
  obtain ⟨cost₀, hcost₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨cost₀, hcost₀, fun cost hcost hsmall => hsub ⟨hcost, hsmall⟩⟩

end Switching.SmallCostAdjacentLower
end
