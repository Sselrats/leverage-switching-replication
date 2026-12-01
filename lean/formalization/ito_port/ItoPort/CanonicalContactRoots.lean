import ItoPort.CanonicalObstacleShape
import Switching.HighPremiumArea
import Switching.PairRootChart

/-!
# Actual contact-root maps for the canonical scalar search

The two roots are constructed on the open scalar interval dictated by the
actual increasing left branch and decreasing right tail. The right endpoint
range is proved using the actual gamma-curve limit. Root existence, uniqueness,
and the regularity of the chosen maps are conclusions, not assumptions.
-/

noncomputable section
namespace ItoPort.CanonicalContactRoots
open Switching Set Filter
open scoped Topology ContDiff

/-- Primitive data for a fixed-gain root search. No root or chart is a field. -/
structure Parameters (F eta g r i j z : ℝ) : Prop where
  parameter : 1 < F
  premium : 0 < eta
  lower_nonneg : 0 ≤ r
  left_order : r < i
  right_order : i < j
  tie_pos : 0 < z

def leftEnd (eta i j z : ℝ) : ℝ := min z (PairArea.peak eta i j)
def rightEnd (eta r i z : ℝ) : ℝ := max z (PairArea.peak eta r i)
def domain (F eta g r i j z : ℝ) : Set ℝ :=
  Ioo (max 0 (g - PairArea.curve F eta r i (rightEnd eta r i z)))
    (min (CanonicalObstacleShape.increment F eta i j (leftEnd eta i j z))
      (g - PairCost.meanReward eta i))

variable {F eta g r i j z : ℝ} (P : Parameters F eta g r i j z)
include P

theorem leftEnd_pos : 0 < leftEnd eta i j z :=
  lt_min P.tie_pos (PairArea.peak_pos P.premium (by linarith [P.lower_nonneg, P.left_order, P.right_order]))

theorem rightEnd_pos : 0 < rightEnd eta r i z := P.tie_pos.trans_le (le_max_left _ _)

private theorem left_midpoint_pos : 0 < (i + j) / 2 := by
  linarith [P.lower_nonneg, P.left_order, P.right_order]

private theorem right_midpoint_pos : 0 < (r + i) / 2 := by
  linarith [P.lower_nonneg, P.left_order]

theorem leftEnd_lt_rightEnd : leftEnd eta i j z < rightEnd eta r i z :=
  (min_le_right _ _).trans_lt
    ((CanonicalObstacleShape.reward_crossings_order P.premium P.lower_nonneg P.left_order P.right_order).2.trans_le
      (le_max_right _ _))

/-- Every finite point on the strictly decreasing tail lies strictly above
its actual limiting upper-mode mean reward. -/
theorem right_curve_above_mean {y : ℝ} (hy : PairArea.peak eta r i ≤ y) :
    PairCost.meanReward eta i < PairArea.curve F eta r i y := by
  have ha := PairArea.curve_strictAntiOn P.parameter P.premium P.left_order (right_midpoint_pos P)
  have hl : PairCost.meanReward eta i ≤ PairArea.curve F eta r i (y + 1) := by
    apply le_of_tendsto (HighPremiumArea.curve_tendsto P.parameter eta r i)
    filter_upwards [eventually_ge_atTop (y + 1)] with q hq
    have hy1 : PairArea.peak eta r i ≤ y + 1 := by linarith
    have hq1 : PairArea.peak eta r i ≤ q := hy1.trans hq
    exact ha.antitoneOn hy1 hq1 hq
  exact hl.trans_lt (ha hy (show PairArea.peak eta r i ≤ y + 1 by linarith) (by linarith))

theorem exists_gamma {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ∃ y : ℝ, 0 < y ∧ y < leftEnd eta i j z ∧
      CanonicalObstacleShape.increment F eta i j y = k := by
  have hk0 : 0 < k := (le_max_left _ _).trans_lt hk.1
  have hkL : k < CanonicalObstacleShape.increment F eta i j (leftEnd eta i j z) :=
    hk.2.trans_le (min_le_left _ _)
  have hcont : Continuous (CanonicalObstacleShape.increment F eta i j) :=
    (PairArea.curve_continuous P.parameter eta i j).sub continuous_const
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo (leftEnd_pos P).le hcont.continuousOn
    (show k ∈ Ioo (CanonicalObstacleShape.increment F eta i j 0)
      (CanonicalObstacleShape.increment F eta i j (leftEnd eta i j z)) by
      simpa only [CanonicalObstacleShape.increment, PairArea.curve_zero, sub_self] using ⟨hk0, hkL⟩)
  exact ⟨y, hy.1, hy.2, he⟩

theorem exists_beta {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ∃ y : ℝ, rightEnd eta r i z < y ∧ PairArea.curve F eta r i y = g - k := by
  have hlow : PairCost.meanReward eta i < g - k := by
    have hh := hk.2.trans_le (min_le_right _ _)
    linarith
  have hhigh : g - k < PairArea.curve F eta r i (rightEnd eta r i z) := by
    have hh := (le_max_right _ _).trans_lt hk.1
    linarith
  obtain ⟨b, hb, hbg⟩ := ((eventually_gt_atTop (rightEnd eta r i z)).and
    ((HighPremiumArea.curve_tendsto P.parameter eta r i).eventually_lt_const hlow)).exists
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo' hb.le
    (PairArea.curve_continuous P.parameter eta r i).continuousOn ⟨hbg, hhigh⟩
  exact ⟨y, hy.1, he⟩

/-- The selected map is used only on the proved open search domain. -/
def gamma (k : ℝ) : ℝ := by
  classical
  exact if hk : k ∈ domain F eta g r i j z then (exists_gamma P hk).choose else 0

def beta (k : ℝ) : ℝ := by
  classical
  exact if hk : k ∈ domain F eta g r i j z then (exists_beta P hk).choose else 0

theorem gamma_spec {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    0 < gamma P k ∧ gamma P k < leftEnd eta i j z ∧
      CanonicalObstacleShape.increment F eta i j (gamma P k) = k := by
  rw [gamma, dite_eq_left hk]
  exact (exists_gamma P hk).choose_spec

theorem beta_spec {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    rightEnd eta r i z < beta P k ∧ PairArea.curve F eta r i (beta P k) = g - k := by
  rw [beta, dite_eq_left hk]
  exact (exists_beta P hk).choose_spec

theorem gamma_unique {k y : ℝ} (hk : k ∈ domain F eta g r i j z)
    (hy : 0 < y) (hyL : y < leftEnd eta i j z)
    (he : CanonicalObstacleShape.increment F eta i j y = k) : gamma P k = y := by
  obtain ⟨hγ, hγL, hγe⟩ := gamma_spec P hk
  apply (PairArea.curve_strictMonoOn P.parameter P.premium P.right_order (left_midpoint_pos P)).injOn
    ⟨hγ.le, (hγL.trans_le (min_le_right _ _)).le⟩
    ⟨hy.le, (hyL.trans_le (min_le_right _ _)).le⟩
  unfold CanonicalObstacleShape.increment at hγe he
  linarith

theorem beta_unique {k y : ℝ} (hk : k ∈ domain F eta g r i j z)
    (hyR : rightEnd eta r i z < y) (he : PairArea.curve F eta r i y = g - k) : beta P k = y := by
  obtain ⟨hβR, hβe⟩ := beta_spec P hk
  exact (PairArea.curve_strictAntiOn P.parameter P.premium P.left_order (right_midpoint_pos P)).injOn
    ((le_max_right _ _).trans hβR.le) ((le_max_right _ _).trans hyR.le) (hβe.trans he.symm)

theorem gamma_lt_beta {k : ℝ} (hk : k ∈ domain F eta g r i j z) : gamma P k < beta P k :=
  (gamma_spec P hk).2.1.trans ((leftEnd_lt_rightEnd P).trans (beta_spec P hk).1)

theorem leftSlope_gamma {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    CanonicalObstacleShape.leftSlope F eta i j (gamma P k) = -k := by
  rw [CanonicalObstacleShape.leftSlope, (gamma_spec P hk).2.2]

theorem rightSlope_beta {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    CanonicalObstacleShape.rightSlope F eta g r i (beta P k) = -k := by
  rw [CanonicalObstacleShape.rightSlope, (beta_spec P hk).2]
  ring

/-- The scalar search interval is necessary as well as sufficient for the
specified two open state-root regions. -/
theorem mem_domain_of_roots {k a b : ℝ} (ha : 0 < a) (haL : a < leftEnd eta i j z)
    (hbR : rightEnd eta r i z < b)
    (heA : CanonicalObstacleShape.increment F eta i j a = k)
    (heB : PairArea.curve F eta r i b = g - k) : k ∈ domain F eta g r i j z := by
  have hmono := PairArea.curve_strictMonoOn P.parameter P.premium P.right_order (left_midpoint_pos P)
  have hanti := PairArea.curve_strictAntiOn P.parameter P.premium P.left_order (right_midpoint_pos P)
  have hLa : a ≤ PairArea.peak eta i j := (haL.trans_le (min_le_right _ _)).le
  have hL0 := (leftEnd_pos P).le
  have hK0 := hmono ⟨le_rfl, hL0.trans (min_le_right _ _)⟩ ⟨ha.le, hLa⟩ ha
  have hKL := hmono ⟨ha.le, hLa⟩ ⟨hL0, min_le_right _ _⟩ haL
  have hRp : PairArea.peak eta r i ≤ rightEnd eta r i z := le_max_right _ _
  have hGR := hanti hRp (hRp.trans hbR.le) hbR
  have hBi := right_curve_above_mean P (hRp.trans hbR.le)
  unfold CanonicalObstacleShape.increment at heA
  rw [PairArea.curve_zero] at hK0
  rw [heB] at hGR hBi
  exact ⟨max_lt (by linarith) (by linarith), lt_min (by
    unfold CanonicalObstacleShape.increment
    linarith) (by linarith)⟩

omit P in
/-- Model/actual active-pair geometry supplies all primitive root-search data. -/
theorem parameters_of_geometry {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) :
    Parameters F eta (PairPremiumRegularity.value F cost r j eta) r i j z := by
  have hp := (PairPremiumRegularity.roots_spec hF hc hr (hri.trans hij) hactive).1
  exact ⟨hF, hactive.1, hr, hri, hij, hp.trans hG.tie_mem.1⟩


/-- Exact range characterization for the two prescribed open root branches. -/
theorem mem_domain_iff_roots {k : ℝ} : k ∈ domain F eta g r i j z ↔
    ∃ a b : ℝ, 0 < a ∧ a < leftEnd eta i j z ∧ rightEnd eta r i z < b ∧
      CanonicalObstacleShape.increment F eta i j a = k ∧ PairArea.curve F eta r i b = g - k := by
  constructor
  · intro hk
    exact ⟨gamma P k, beta P k, (gamma_spec P hk).1, (gamma_spec P hk).2.1,
      (beta_spec P hk).1, (gamma_spec P hk).2.2, (beta_spec P hk).2⟩
  · rintro ⟨a, b, ha, haL, hbR, heA, heB⟩
    exact mem_domain_of_roots P ha haL hbR heA heB

private theorem gamma_local_chart {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ∃ f : ℝ → ℝ, gamma P =ᶠ[𝓝 k] f ∧ ContDiffAt ℝ ∞ f k ∧
      HasDerivAt f (PairPremiumDerivative.stateSlope F eta i j (gamma P k))⁻¹ k := by
  obtain ⟨hγ, hγL, hγe⟩ := gamma_spec P hk
  have hs := (PairPremiumDerivative.stateSlope_pos P.parameter P.right_order (left_midpoint_pos P)
    hγ (hγL.trans_le (min_le_right _ _))).ne'
  have he : PairArea.curve F eta i j (gamma P k) = PairCost.meanReward eta i + k := by
    unfold CanonicalObstacleShape.increment at hγe
    linarith
  let R := PairRootChart.root (g := PairCost.meanReward eta i + k) P.parameter hγ hs
  let f := fun q : ℝ => R (eta, PairCost.meanReward eta i + q)
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ => (eta, PairCost.meanReward eta i + q)) k :=
    contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id)
  have hc : ContDiffAt ℝ ∞ f k :=
    (PairRootChart.root_contDiffAt (g := PairCost.meanReward eta i + k) P.parameter hγ hs).comp k hp
  have hself : f k = gamma P k := PairRootChart.root_self P.parameter hγ hs
  have hmem : ∀ᶠ q in 𝓝 k, f q ∈ Ioo 0 (leftEnd eta i j z) :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hself]; exact ⟨hγ, hγL⟩))
  have hroot := hp.continuousAt.tendsto.eventually
    (PairRootChart.eventually_curve_root P.parameter hγ hs he)
  have heq : gamma P =ᶠ[𝓝 k] f := by
    filter_upwards [show domain F eta g r i j z ∈ 𝓝 k from isOpen_Ioo.mem_nhds hk,
      hmem, hroot] with q hq hqmem hqroot
    apply gamma_unique P hq hqmem.1 hqmem.2
    change PairArea.curve F eta i j (f q) = PairCost.meanReward eta i + q at hqroot
    unfold CanonicalObstacleShape.increment
    linarith
  refine ⟨f, heq, hc, ?_⟩
  simpa only [f, R, Function.comp_def, mul_one] using (PairRootChart.root_level_hasDerivAt P.parameter hγ hs he).comp k
    ((hasDerivAt_id k).const_add (PairCost.meanReward eta i))

private theorem beta_local_chart {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ∃ f : ℝ → ℝ, beta P =ᶠ[𝓝 k] f ∧ ContDiffAt ℝ ∞ f k ∧
      HasDerivAt f (-(PairPremiumDerivative.stateSlope F eta r i (beta P k))⁻¹) k := by
  obtain ⟨hβR, hβe⟩ := beta_spec P hk
  have hβ := (rightEnd_pos P).trans hβR
  have hs := (PairPremiumDerivative.stateSlope_neg P.parameter P.left_order (right_midpoint_pos P)
    hβ ((le_max_right _ _).trans_lt hβR)).ne
  let R := PairRootChart.root (g := g - k) P.parameter hβ hs
  let f := fun q : ℝ => R (eta, g - q)
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ => (eta, g - q)) k :=
    contDiffAt_const.prodMk (contDiffAt_const.sub contDiffAt_id)
  have hc : ContDiffAt ℝ ∞ f k :=
    (PairRootChart.root_contDiffAt (g := g - k) P.parameter hβ hs).comp k hp
  have hself : f k = beta P k := PairRootChart.root_self P.parameter hβ hs
  have hmem : ∀ᶠ q in 𝓝 k, rightEnd eta r i z < f q :=
    hc.continuousAt.eventually (eventually_gt_nhds (by rw [hself]; exact hβR))
  have hroot := hp.continuousAt.tendsto.eventually
    (PairRootChart.eventually_curve_root P.parameter hβ hs hβe)
  have heq : beta P =ᶠ[𝓝 k] f := by
    filter_upwards [show domain F eta g r i j z ∈ 𝓝 k from isOpen_Ioo.mem_nhds hk,
      hmem, hroot] with q hq hqmem hqroot
    exact beta_unique P hq hqmem hqroot
  refine ⟨f, heq, hc, ?_⟩
  simpa only [f, R, Function.comp_def, mul_neg_one] using (PairRootChart.root_level_hasDerivAt P.parameter hβ hs hβe).comp k
    ((hasDerivAt_id k).const_sub g)

/-- The actual increasing left contact root has the reciprocal curve slope. -/
theorem gamma_hasDerivAt {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    HasDerivAt (gamma P) (PairPremiumDerivative.stateSlope F eta i j (gamma P k))⁻¹ k := by
  obtain ⟨f, he, _, hd⟩ := gamma_local_chart P hk
  exact hd.congr_of_eventuallyEq he

/-- The actual right contact root differentiates the decreasing level g-k. -/
theorem beta_hasDerivAt {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    HasDerivAt (beta P) (-(PairPremiumDerivative.stateSlope F eta r i (beta P k))⁻¹) k := by
  obtain ⟨f, he, _, hd⟩ := beta_local_chart P hk
  exact hd.congr_of_eventuallyEq he

theorem gamma_contDiffAt {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ContDiffAt ℝ ∞ (gamma P) k := by
  obtain ⟨f, he, hc, _⟩ := gamma_local_chart P hk
  exact hc.congr_of_eventuallyEq he

theorem beta_contDiffAt {k : ℝ} (hk : k ∈ domain F eta g r i j z) :
    ContDiffAt ℝ ∞ (beta P) k := by
  obtain ⟨f, he, hc, _⟩ := beta_local_chart P hk
  exact hc.congr_of_eventuallyEq he

/-- Smoothness holds on the same specified open scalar domain. -/
theorem gamma_contDiffOn : ContDiffOn ℝ ∞ (gamma P) (domain F eta g r i j z) :=
  fun _ hk => (gamma_contDiffAt P hk).contDiffWithinAt

theorem beta_contDiffOn : ContDiffOn ℝ ∞ (beta P) (domain F eta g r i j z) :=
  fun _ hk => (beta_contDiffAt P hk).contDiffWithinAt

theorem gamma_continuousOn : ContinuousOn (gamma P) (domain F eta g r i j z) :=
  (gamma_contDiffOn P).continuousOn

theorem beta_continuousOn : ContinuousOn (beta P) (domain F eta g r i j z) :=
  (beta_contDiffOn P).continuousOn

theorem gamma_deriv_pos {k : ℝ} (hk : k ∈ domain F eta g r i j z) : 0 < deriv (gamma P) k := by
  rw [(gamma_hasDerivAt P hk).deriv]
  exact inv_pos.mpr (PairPremiumDerivative.stateSlope_pos P.parameter P.right_order (left_midpoint_pos P)
    (gamma_spec P hk).1 ((gamma_spec P hk).2.1.trans_le (min_le_right _ _)))

theorem beta_deriv_pos {k : ℝ} (hk : k ∈ domain F eta g r i j z) : 0 < deriv (beta P) k := by
  rw [(beta_hasDerivAt P hk).deriv]
  exact neg_pos.mpr (inv_lt_zero.mpr (PairPremiumDerivative.stateSlope_neg P.parameter P.left_order (right_midpoint_pos P)
    ((rightEnd_pos P).trans (beta_spec P hk).1) ((le_max_right _ _).trans_lt (beta_spec P hk).1)))

end ItoPort.CanonicalContactRoots
