import ItoPort.ActualMenuSize
import ItoPort.CIRControlCongruence

/-!
# Every geometric-menu level is indispensable for actual CIR control

A submenu is its actual finite subtype of original natural-number indices.
Increasing reindexing transports admissible policies in both directions;
indices need not contain zero. Singletons are handled by showing that actual
admissible policies have no interventions on their admissibility event.
The common positive separating cost is constructed from the proved geometric
Gamma-cost asymptotics, not from an assumed stochastic-value formula.
-/

noncomputable section
namespace ItoPort.ActualSubmenuIndispensable
open Switching MeasureTheory ProbabilityTheory Filter Set CIRSwitchingControl
open scoped NNReal ENNReal Topology

section Equivalence
variable {Ω A C : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype A] [Fintype C]
  [MeasurableSpace A] [MeasurableSpace C]
  [MeasurableSingletonClass A] [MeasurableSingletonClass C]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : C → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)
  (𝓕 : Filtration ℝ≥0 mΩ)

/-- A bijective relabeling preserves the actual full policy supremum. -/
theorem value_equiv (e : A ≃ C) (i : A) :
    value S (level ∘ e) (fee ∘ e) eta cost hc 𝓕 i =
      value S level fee eta cost hc 𝓕 (e i) := by
  apply le_antisymm
  · exact PolicyEmbedding.value_le_value_embed S level fee eta cost hc e e.injective
  · have hh := PolicyEmbedding.value_le_value_embed S (level ∘ e) (fee ∘ e)
      eta cost hc (𝓕 := 𝓕) (initialLabel := e i) e.symm e.symm.injective
    simpa only [Function.comp_def, e.apply_symm_apply, e.symm_apply_apply] using hh
end Equivalence

section Singleton
variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label] [Subsingleton Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)
  {𝓕 : Filtration ℝ≥0 mΩ} {i : Label}

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
/-- A singleton's change-of-label condition forbids every finite intervention. -/
theorem singleton_count_zero (p : Policy (μ := μ) 𝓕 i) (T : ℝ≥0) :
    SwitchingCount.count p.times T =ᵐ[μ] fun _ => 0 := by
  filter_upwards [p.changes_label] with ω hω
  have he : SwitchingCount.indices p.times T ω = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hnpos : 1 ≤ n := hn.1
    have hfinite : p.times ((n - 1) + 1) ω < ⊤ := by
      have hnid : n - 1 + 1 = n := by omega
      rw [hnid]
      exact hn.2.trans_lt (WithTop.coe_lt_top T)
    exact hω (n - 1) hfinite (Subsingleton.elim _ _)
  simp only [SwitchingCount.count, he, Set.ncard_empty]

/-- Every singleton policy has exactly the actual no-switch finite payoff. -/
theorem singleton_finiteGain_eq_hold (p : Policy (μ := μ) 𝓕 i) (T : ℝ≥0) :
    finiteGain S level fee eta cost hc p T =
      finiteGain S level fee eta cost hc (Policy.hold 𝓕 i) T := by
  unfold finiteGain SwitchingRewardIntegrability.expectedGain
    InfiniteCountLongRun.switchingExpectedGain InfiniteCountLongRun.expectedGain
  apply CIRControlCongruence.expectation_congr_ae
  filter_upwards [singleton_count_zero p T] with ω hω
  have hp : p.process = (Policy.hold (μ := μ) 𝓕 i).process := by
    funext t ω
    exact Subsingleton.elim _ _
  simp only [ExtendedPayoff.payoff, hp, hω, Policy.hold_count]

/-- A direct singleton value identity, with no second-level premium premise. -/
theorem singleton_value (𝓕 : Filtration ℝ≥0 mΩ) (i : Label) :
    value S level fee eta cost hc 𝓕 i =
      ((level i * eta - fee i - level i ^ 2 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro p
    have he : gain S level fee eta cost hc p =
        gain S level fee eta cost hc (Policy.hold 𝓕 i) := by
      unfold gain
      congr 1
      funext T
      rw [singleton_finiteGain_eq_hold S level fee eta cost hc p T.toNNReal]
    rw [he, CIRHoldingGain.gain_hold]
  · exact CIRHoldingGain.holding_le_value S level fee eta cost hc 𝓕 i
end Singleton

section Geometric
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Actual control on a finite retained subset, not a balanced-measure value. -/
def submenuValue (eta R cost : ℝ) (hc : 0 ≤ cost) (M : Finset ℕ) (i : M) : EReal :=
  value S (fun j : M => GeometricMenu.level eta R j) (fun _ => 0)
    eta cost hc 𝓕 i

/-- Full geometric-menu value from any prescribed original label. -/
def fullValue (eta R cost : ℝ) (hc : 0 ≤ cost) (N : ℕ) (i : Fin (N + 1)) : EReal :=
  value S (fun j : Fin (N + 1) => GeometricMenu.level eta R j) (fun _ => 0)
    eta cost hc 𝓕 i

/-- The entire natural-index range is exactly the original finite label type. -/
def rangeEquiv (N : ℕ) : Fin (N + 1) ≃ (Finset.range (N + 1)) where
  toFun i := ⟨i, Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i, Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full-range subtype and the original full menu have the same actual
value even when their prescribed initial labels differ. -/
theorem full_submenu_value_eq (eta R cost : ℝ) (hc : 0 ≤ cost) (N : ℕ)
    (i : Finset.range (N + 1)) (j : Fin (N + 1)) :
    submenuValue hBF hcont hnull F x hF hx eta R cost hc (Finset.range (N + 1)) i =
      fullValue hBF hcont hnull F x hF hx eta R cost hc N j := by
  have he := value_equiv S (fun k : Finset.range (N + 1) => GeometricMenu.level eta R k)
    (fun _ => 0) eta cost hc 𝓕 (rangeEquiv N) ((rangeEquiv N).symm i)
  simp only [Equiv.apply_symm_apply] at he
  unfold submenuValue fullValue
  rw [← he]
  exact PolicyInitializationGain.value_initialLabel_eq S
    (fun k : Fin (N + 1) => GeometricMenu.level eta R k) (fun _ => 0)
    eta cost hc 𝓕 ((rangeEquiv N).symm i) j

variable {eta R cost : ℝ} {N d : ℕ}

theorem submenu_value_eq_holding (heta : 0 < eta) (hR : 1 < R) (hc : 0 < cost)
    (M : Finset ℕ) (hcard : M.card = d + 1) (hM : M ⊆ Finset.range (N + 1))
    (hthreshold : SubmenuThreshold.threshold (GeometricMenu.pairCost F eta R) M N ≤ cost)
    (i : M) :
    submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i =
      (PairCost.meanReward eta
        (SubmenuReindex.level (GeometricMenu.level eta R) M hcard 0) : EReal) := by
  let e : Fin (d + 1) ≃ M := (M.orderIsoOfFin hcard).toEquiv
  have he := value_equiv S (fun j : M => GeometricMenu.level eta R j)
    (fun _ => 0) eta cost hc.le 𝓕 e (e.symm i)
  simp only [e.apply_symm_apply] at he
  unfold submenuValue
  rw [← he]
  have hl : (fun j : Fin (d + 1) => GeometricMenu.level eta R (e j)) =
      fun j : Fin (d + 1) => SubmenuReindex.level (GeometricMenu.level eta R) M hcard j := by
    funext j
    exact (SubmenuReindex.level_apply_fin _ M hcard j).symm
  change value S (fun j : Fin (d + 1) => GeometricMenu.level eta R (e j))
    (fun _ => 0) eta cost hc.le 𝓕 (e.symm i) = _
  rw [hl]
  by_cases hd : d = 0
  · subst d
    let : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
    rw [singleton_value]
    have hi : e.symm i = 0 := Subsingleton.elim _ _
    simp only [hi, Fin.val_zero, PairCost.meanReward, sub_zero, mul_comm]
  · exact (ActualCIRControl.value_eq_anchor_iff_threshold_le hBF hcont hnull F x hF hx
      heta (SubmenuReindex.geometric_order eta hR M hcard)
      (SubmenuReindex.geometric_low_premium eta hR M hcard (by omega)) hc (e.symm i)).2
      ((SubmenuReindex.geometric_gammaThreshold_le F eta M hcard hM).trans hthreshold)

/-- Includes deletion of the original anchor: the baseline is the least
retained original index, and is bounded by the full anchor reward. -/
theorem submenu_value_le_anchor (heta : 0 < eta) (hR : 1 < R) (hc : 0 < cost)
    (M : Finset ℕ) (hM : M ⊆ Finset.range (N + 1))
    (hthreshold : SubmenuThreshold.threshold (GeometricMenu.pairCost F eta R) M N ≤ cost)
    (i : M) :
    submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i ≤
      (PairCost.meanReward eta eta : EReal) := by
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨i, i.property⟩
  have hcard : M.card = (M.card - 1) + 1 := by omega
  rw [submenu_value_eq_holding hBF hcont hnull F x hF hx heta hR hc M hcard hM hthreshold i]
  exact EReal.coe_le_coe_iff.mpr (GeometricMeasureMenus.meanReward_le_peak eta _)

/-- Below the actual geometric path threshold the full control value is
strictly above holding, for every initial label. -/
theorem full_value_gt_anchor (heta : 0 < eta) (hR : 1 < R) (hc : 0 < cost)
    (hbelow : cost < GeometricMenu.pathThreshold F eta R N) (i : Fin (N + 1)) :
    (PairCost.meanReward eta eta : EReal) < fullValue hBF hcont hnull F x hF hx
      eta R cost hc.le N i := by
  have hp : eta < (GeometricMenu.level eta R 0 + GeometricMenu.level eta R 1) / 2 := by
    simp only [GeometricMenu.level]
    linarith
  exact ThresholdControlLower.anchor_lt_value_of_below
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx heta (fun a b hab _ => GeometricMenu.level_strictMono eta hR hab)
    hp hc hbelow i

/-- One actual positive cost makes every nonempty proper submenu inactive
and strictly worse than the full menu, uniformly over all initial labels. -/
theorem eventually_all_proper_inactive_and_gap (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop, ∃ cost : ℝ, ∃ hc : 0 < cost,
      1 < R ∧
      (∀ i : Fin (N + 1), (PairCost.meanReward eta eta : EReal) <
        fullValue hBF hcont hnull F x hF hx eta R cost hc.le N i) ∧
      ∀ M : Finset ℕ, M.Nonempty → M ⊂ Finset.range (N + 1) → ∀ i : M,
        submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i =
          (PairCost.meanReward eta (GeometricMenu.level eta R (M.min' ⟨i, i.property⟩)) : EReal) ∧
        ∀ j : Fin (N + 1), submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i <
          fullValue hBF hcont hnull F x hF hx eta R cost hc.le N j := by
  filter_upwards [SubmenuThreshold.eventually_common_separating_cost hF heta N hN]
    with R hR
  obtain ⟨hR, _, hc, hbelow, hproper⟩ := hR
  refine ⟨SubmenuThreshold.separatingCost F eta R N, hc, hR,
    fun i => full_value_gt_anchor hBF hcont hnull F x hF hx heta hR hc hbelow i, ?_⟩
  intro M hM hproperM i
  have hthreshold := (hproper M hproperM).le
  have hcard : M.card = (M.card - 1) + 1 := by have := Finset.card_pos.mpr hM; omega
  refine ⟨?_, ?_⟩
  · rw [submenu_value_eq_holding hBF hcont hnull F x hF hx heta hR hc M hcard
      hproperM.1 hthreshold i, SubmenuReindex.level_zero_eq_min]
  · intro j
    exact (submenu_value_le_anchor hBF hcont hnull F x hF hx heta hR hc M hproperM.1
      hthreshold i).trans_lt
      (full_value_gt_anchor hBF hcont hnull F x hF hx heta hR hc hbelow j)

/-- An existence form of the actual-control indispensable-menu statement. -/
theorem exists_all_proper_inactive_and_gap (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∃ R cost : ℝ, ∃ hc : 0 < cost, 1 < R ∧
      ∀ M : Finset ℕ, M.Nonempty → M ⊂ Finset.range (N + 1) → ∀ i : M,
        submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i =
          (PairCost.meanReward eta (GeometricMenu.level eta R (M.min' ⟨i, i.property⟩)) : EReal) ∧
        ∀ j : Fin (N + 1), submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i <
          fullValue hBF hcont hnull F x hF hx eta R cost hc.le N j := by
  obtain ⟨R, cost, hc, hR, _, hproper⟩ :=
    (eventually_all_proper_inactive_and_gap hBF hcont hnull F x hF hx heta N hN).exists
  exact ⟨R, cost, hc, hR, hproper⟩
/-- The full menu is the only nonempty value-preserving submenu. Equality
is tested on the actual stochastic values and allows arbitrary initial labels. -/
theorem eventually_only_full_preserves_value (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop, ∃ cost : ℝ, ∃ hc : 0 < cost, 1 < R ∧
      ∀ M : Finset ℕ, M.Nonempty → M ⊆ Finset.range (N + 1) → ∀ i : M,
        ∀ j : Fin (N + 1),
        (submenuValue hBF hcont hnull F x hF hx eta R cost hc.le M i =
          fullValue hBF hcont hnull F x hF hx eta R cost hc.le N j ↔
          M = Finset.range (N + 1)) := by
  filter_upwards [eventually_all_proper_inactive_and_gap hBF hcont hnull F x hF hx heta N hN]
    with R hR
  obtain ⟨cost, hc, hR, _, hproper⟩ := hR
  refine ⟨cost, hc, hR, ?_⟩
  intro M hM hsub i j
  constructor
  · intro heq
    by_contra hne
    have hlt := (hproper M hM (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) i).2 j
    rw [heq] at hlt
    exact (lt_irrefl _ hlt)
  · intro heq
    subst M
    exact full_submenu_value_eq hBF hcont hnull F x hF hx eta R cost hc.le N i j

end Geometric
end ItoPort.ActualSubmenuIndispensable
