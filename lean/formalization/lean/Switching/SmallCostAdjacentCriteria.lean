import Switching.SmallCostAdjacentLower
import Switching.AdjacentSmoothingMargin
import Switching.ActivePairHuber
import Switching.AdjacentBias

/-!
# Simultaneous actual bands and strict smoothing margins

For every strictly ordered finite nonnegative menu, one positive interval of
costs supplies the actual optimal pair bands, strict separation, strict
inactive-label reward gaps, and absorption of every local smoothing error.
No generator inequality or balance identity is assumed in this construction.
-/

noncomputable section
namespace Switching.SmallCostAdjacentCriteria
open Set Filter
open scoped Topology
open SmallCostAdjacentLower

variable {N : ℕ}

theorem other_level_outside {level : Fin (N + 1) → ℝ}
    (hlevel : StrictMono level) (r : Fin N) (k : Fin (N + 1))
    (hl : k ≠ r.castSucc) (hu : k ≠ r.succ) :
    level k < level r.castSucc ∨ level r.succ < level k := by
  have hkl : k.val ≠ r.val := fun h => hl (Fin.ext h)
  have hku : k.val ≠ r.val + 1 := fun h => hu (Fin.ext h)
  by_cases h : k.val < r.val
  · exact Or.inl (hlevel h)
  · exact Or.inr (hlevel (show r.succ < k by change r.val + 1 < k.val; omega))

/-- The neighborhoods are chosen independently of cost and have both
strict separation and a uniform positive gap against every inactive label. -/
theorem exists_separated_reward_intervals {eta : ℝ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ a b δ : Fin N → ℝ,
      (∀ r, 0 < a r ∧ a r < crossing eta level r ∧ crossing eta level r < b r ∧ 0 < δ r) ∧
      (∀ r s, r < s → b s < a r) ∧
      (∀ r x, x ∈ Icc (a r) (b r) → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
        δ r ≤ min (GeneratorIdentity.reward eta (level r.castSucc) x)
          (GeneratorIdentity.reward eta (level r.succ) x) - GeneratorIdentity.reward eta (level k) x) := by
  classical
  obtain ⟨a₀, b₀, hab₀, hsep⟩ := exists_separated_neighborhoods heta hnonneg hlevel
  have he : ∀ r : Fin N, ∃ a b δ : ℝ,
      0 < a ∧ a < crossing eta level r ∧ crossing eta level r < b ∧ 0 < δ ∧
      ∀ x ∈ Icc a b, ∀ k : Fin (N + 1), k ≠ r.castSucc → k ≠ r.succ →
        δ ≤ min (GeneratorIdentity.reward eta (level r.castSucc) x)
          (GeneratorIdentity.reward eta (level r.succ) x) - GeneratorIdentity.reward eta (level k) x := by
    intro r
    let S := Finset.univ.filter (fun k : Fin (N + 1) => k ≠ r.castSucc ∧ k ≠ r.succ)
    obtain ⟨a, b, δ, ha, hap, hpb, hδ, hgap⟩ :=
      AdjacentRewardGap.exists_interval_gap heta (adjacent_level_lt hlevel r)
        (midpoint_pos hnonneg hlevel r) S level (by
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          exact other_level_outside hlevel r k hk'.1 hk'.2)
    refine ⟨a, b, δ, ha, hap, hpb, hδ, ?_⟩
    intro x hx k hkl hku
    exact hgap x hx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hku⟩)
  choose a₁ b₁ δ ha₁ hap₁ hpb₁ hδ hgap using he
  refine ⟨fun r => max (a₀ r) (a₁ r), fun r => min (b₀ r) (b₁ r), δ, ?_, ?_, ?_⟩
  · intro r
    exact ⟨(hab₀ r).1.trans_le (le_max_left _ _),
      max_lt (hab₀ r).2.1 (hap₁ r), lt_min (hab₀ r).2.2 (hpb₁ r), hδ r⟩
  · intro r s hrs
    exact (min_le_left _ _).trans_lt ((hsep r s hrs).trans_le (le_max_left _ _))
  · intro r x hx k hkl hku
    exact hgap r x ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩ k hkl hku

structure Bands (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ)
    (u w δ : Fin N → ℝ) : Prop where
  optimal : OptimalBands F eta level cost u w
  strict_separation : ∀ r s, r < s → w s < u r
  margin_pos : ∀ r, 0 < δ r
  reward_gap : ∀ r x, x ∈ Icc (u r) (w r) → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
    δ r ≤ min (GeneratorIdentity.reward eta (level r.castSucc) x)
      (GeneratorIdentity.reward eta (level r.succ) x) - GeneratorIdentity.reward eta (level k) x
  error_lt : ∀ r x, x ∈ Icc (u r) (w r) →
    (x / F) / cost *
      ((PairArea.curve F eta (level r.castSucc) (level r.succ) (crossing eta level r) -
        pairValue F eta level cost r) / GreenPoisson.flux F x) ^ 2 < δ r

theorem Bands.pairBand {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hb : Bands F eta level cost u w δ) (hF : 1 < F) (heta : 0 < eta)
    (hcost : 0 < cost) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) (r : Fin N) :
    ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ)
      (pairValue F eta level cost r) (u r) (w r) :=
  ⟨hF, heta, hcost, adjacent_level_lt hlevel r, midpoint_pos hnonneg hlevel r,
    hb.optimal.positive r, hb.optimal.lower_lt_peak r, hb.optimal.peak_lt_upper r,
    hb.optimal.lower_root r, hb.optimal.upper_root r, hb.optimal.area_eq r⟩

theorem Bands.roots {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hb : Bands F eta level cost u w δ) :
    AdjacentBias.Roots F eta level (pairValue F eta level cost) u w :=
  ⟨hb.optimal.positive, fun r => (hb.optimal.positive r).trans (hb.optimal.ordered r),
    hb.optimal.lower_root, hb.optimal.upper_root⟩

theorem eventually_bands {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∃ u w δ : Fin N → ℝ, Bands F eta level cost u w δ := by
  obtain ⟨a, b, δ, hab, hsep, hgap⟩ := exists_separated_reward_intervals heta hnonneg hlevel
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
      (adjacent_level_lt hlevel r) (hab r).1 (hab r).2.1 (hab r).2.2.1
  have herr : ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ r : Fin N, ∀ x ∈ Icc (a r) (b r),
      (x / F) / cost *
        ((PairArea.curve F eta (level r.castSucc) (level r.succ) (crossing eta level r) -
          pairValue F eta level cost r) / GreenPoisson.flux F x) ^ 2 < δ r := by
    apply eventually_all.mpr
    intro r
    exact AdjacentSmoothingMargin.eventually_error_lt hF heta (hnonneg r.castSucc)
      (adjacent_level_lt hlevel r) (hab r).1 (hab r).2.2.2
  filter_upwards [hevents, herr] with cost hc he
  choose u w hu hau hup hpw hwb hrootu hrootw harea hobj using hc
  have hs : ∀ r s, r < s → w s < u r := fun r s hrs =>
    (hwb s).trans ((hsep r s hrs).trans (hau r))
  refine ⟨u, w, δ, ⟨⟨hu, hup, hpw, fun r s hrs => (hs r s hrs).le,
    hrootu, hrootw, harea, hobj⟩, hs, fun r => (hab r).2.2.2, ?_, ?_⟩⟩
  · intro r x hx k hkl hku
    exact hgap r x ⟨(hau r).le.trans hx.1, hx.2.trans (hwb r).le⟩ k hkl hku
  · intro r x hx
    exact he r x ⟨(hau r).le.trans hx.1, hx.2.trans (hwb r).le⟩

/-- All local hypotheses needed by the all-jump construction hold on one
actual positive cost interval, including the single-label empty-band case. -/
theorem exists_cost_interval {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, Bands F eta level cost u w δ := by
  obtain ⟨cost₀, hcost₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_bands hF heta hnonneg hlevel)
  exact ⟨cost₀, hcost₀, fun cost hcost hsmall => hsub ⟨hcost, hsmall⟩⟩

end Switching.SmallCostAdjacentCriteria
end
