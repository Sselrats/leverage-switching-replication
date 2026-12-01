import ItoPort.PathCyclePoisson
import ItoPort.FourThresholdReward
import ItoPort.CIRSwitchingIto
import ItoPort.AdjacentBiasGrowth

/-!
# Poisson biases for arbitrary fixed four-threshold policies

Only the strict positive threshold order is imposed. The gain is the actual
occupation-flow objective; no root equations, policy gain, or expected count
is assumed. Linear extensions outside each occupied region give globally C1
biases and bounded slopes without artificial smooth-fit equations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.FrozenFourThresholdBias
open MeasureTheory Set Filter Switching
open Switching.FourThresholdOccupation Switching.CompatibleAreas
open scoped Topology ContDiff BigOperators

/-- Actual normalized measure objective for the fixed thresholds. -/
def gain (F eta cost gamma a zeta beta : ℝ) : ℝ :=
  OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
    (fun i => GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i)) cost

def kappa (F eta cost gamma zeta : ℝ) : ℝ :=
  PairArea.bandValue F eta cost 2 3 gamma zeta - PairCost.meanReward eta 2

def clampedSlope (F eta g k gamma beta x : ℝ) : ℝ :=
  CompatibleBias.middleSlope F eta g k (min beta (max gamma x))

def middleBias (F eta g k gamma beta x : ℝ) : ℝ :=
  ∫ y in 0..x, clampedSlope F eta g k gamma beta y

variable {F gamma a zeta beta : ℝ}

theorem clampedSlope_continuous (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) : Continuous (clampedSlope F eta g k gamma beta) := by
  apply ContinuousOn.comp_continuous
    (CompatibleBias.middleSlope_contDiffOn hF eta g k).continuousOn
    (continuous_const.min (continuous_const.max continuous_id))
  intro x
  exact hg.trans_le (le_min hgb (le_max_left _ _))

theorem clampedSlope_eq {eta g k x : ℝ} (hxg : gamma ≤ x) (hxb : x ≤ beta) :
    clampedSlope F eta g k gamma beta x = CompatibleBias.middleSlope F eta g k x := by
  simp only [clampedSlope, max_eq_right hxg, min_eq_right hxb]

theorem middle_hasDerivAt (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k x : ℝ) : HasDerivAt (middleBias F eta g k gamma beta)
      (clampedSlope F eta g k gamma beta x) x :=
  ((clampedSlope_continuous hF hg hgb eta g k).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem middle_deriv (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) : deriv (middleBias F eta g k gamma beta) = clampedSlope F eta g k gamma beta :=
  funext fun x => (middle_hasDerivAt hF hg hgb eta g k x).deriv

theorem middle_C1 (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) : ContDiff ℝ 1 (middleBias F eta g k gamma beta) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (middle_hasDerivAt hF hg hgb eta g k x).differentiableAt, ?_⟩
  rw [middle_deriv hF hg hgb]
  exact clampedSlope_continuous hF hg hgb eta g k

theorem middle_C2_away (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) {x : ℝ} (hxg : x ≠ gamma) (hxb : x ≠ beta) :
    ContDiffAt ℝ 2 (middleBias F eta g k gamma beta) x := by
  have hd := (middle_C1 hF hg hgb eta g k).differentiable one_ne_zero
  rcases lt_or_gt_of_ne hxg with hl | hr
  · have hc : ContDiffOn ℝ 2 (middleBias F eta g k gamma beta) (Iio gamma) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨hd.differentiableOn, by simp, ?_⟩
      rw [middle_deriv hF hg hgb]
      apply (contDiffOn_const (c := CompatibleBias.middleSlope F eta g k gamma)).congr
      intro y hy
      have hy' : y < gamma := hy
      simp only [clampedSlope, max_eq_left hy'.le, min_eq_right hgb]
    exact hc.contDiffAt (Iio_mem_nhds hl)
  · rcases lt_or_gt_of_ne hxb with hl | hrb
    · have hc : ContDiffOn ℝ 2 (middleBias F eta g k gamma beta) (Ioo gamma beta) := by
        rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨hd.differentiableOn, by simp, ?_⟩
        rw [middle_deriv hF hg hgb]
        apply ((CompatibleBias.middleSlope_contDiffOn hF eta g k).mono
          (show Ioo gamma beta ⊆ Ioi (0 : ℝ) from fun y hy => hg.trans hy.1)).congr
        intro y hy
        exact clampedSlope_eq hy.1.le hy.2.le
      exact hc.contDiffAt (Ioo_mem_nhds hr hl)
    · have hc : ContDiffOn ℝ 2 (middleBias F eta g k gamma beta) (Ioi beta) := by
        rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨hd.differentiableOn, by simp, ?_⟩
        rw [middle_deriv hF hg hgb]
        apply (contDiffOn_const (c := CompatibleBias.middleSlope F eta g k beta)).congr
        intro y hy
        have hy' : beta < y := hy
        simp only [clampedSlope, min_eq_left (hy'.le.trans (le_max_right _ _))]
      exact hc.contDiffAt (Ioi_mem_nhds hrb)

theorem middle_bounds (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      |deriv (middleBias F eta g k gamma beta) x| ≤ K ∧
        |middleBias F eta g k gamma beta x| ≤ K * |x| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc gamma beta)).bddAbove_image
    (((CompatibleBias.middleSlope_contDiffOn hF eta g k).continuousOn.mono
      (fun y hy => hg.trans_le hy.1)).abs)
  let K := max 0 C
  have hs (x : ℝ) : |clampedSlope F eta g k gamma beta x| ≤ K := by
    apply le_trans _ (le_max_right _ _)
    exact hC ⟨min beta (max gamma x),
      ⟨le_min hgb (le_max_left _ _), min_le_left _ _⟩, rfl⟩
  refine ⟨K, le_max_left _ _, fun x => ⟨?_, ?_⟩⟩
  · rw [middle_deriv hF hg hgb]
    exact hs x
  · have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := middleBias F eta g k gamma beta) (s := univ)
      (fun y _ => (middle_hasDerivAt hF hg hgb eta g k y).differentiableAt)
      (fun y _ => by simpa only [middle_deriv hF hg hgb, Real.norm_eq_abs] using hs y)
      convex_univ (mem_univ 0) (mem_univ x)
    simpa only [middleBias, intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] using hh

theorem middle_generator (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) {x : ℝ} (hxg : gamma < x) (hxb : x < beta) :
    GeneratorIdentity.generator F (middleBias F eta g k gamma beta) x =
      g - GeneratorIdentity.reward eta 2 x := by
  have he : deriv (middleBias F eta g k gamma beta) =ᶠ[𝓝 x]
      CompatibleBias.middleSlope F eta g k := by
    filter_upwards [eventually_gt_nhds hxg, eventually_lt_nhds hxb] with y hgy hyb
    rw [middle_deriv hF hg hgb]
    exact clampedSlope_eq hgy.le hyb.le
  unfold GeneratorIdentity.generator
  rw [he.deriv_eq, middle_deriv hF hg hgb, clampedSlope_eq hxg.le hxb.le]
  exact CompatibleBiasRegularity.middleSlope_equation hF (hg.trans hxg) eta g k

/-- Constant offsets solve the first two switch equations by construction. -/
def adjusted (F eta g k cost gamma a zeta beta : ℝ) : Fin 3 → ℝ → ℝ :=
  let U0 := PathCyclePoisson.downBias F eta 1 g a
  let U1 := middleBias F eta g k gamma beta
  let U2 := PathCyclePoisson.upBias F eta 3 g zeta
  let c2 := cost + U0 a - U2 a
  let c1 := cost + U2 zeta + c2 - U1 zeta
  ![U0, (fun x => c1 + U1 x), (fun x => c2 + U2 x)]

theorem adjusted_zero (eta g k cost : ℝ) :
    adjusted F eta g k cost gamma a zeta beta 0 = PathCyclePoisson.downBias F eta 1 g a := rfl

theorem adjusted_one (eta g k cost : ℝ) :
    adjusted F eta g k cost gamma a zeta beta 1 = fun x =>
      (cost + PathCyclePoisson.upBias F eta 3 g zeta zeta +
        (cost + PathCyclePoisson.downBias F eta 1 g a a - PathCyclePoisson.upBias F eta 3 g zeta a) -
        middleBias F eta g k gamma beta zeta) + middleBias F eta g k gamma beta x := rfl

theorem adjusted_two (eta g k cost : ℝ) :
    adjusted F eta g k cost gamma a zeta beta 2 = fun x =>
      (cost + PathCyclePoisson.downBias F eta 1 g a a - PathCyclePoisson.upBias F eta 3 g zeta a) +
        PathCyclePoisson.upBias F eta 3 g zeta x := rfl

def bias (F eta cost gamma a zeta beta : ℝ) : Fin 3 → ℝ → ℝ :=
  adjusted F eta (gain F eta cost gamma a zeta beta)
    (kappa F eta cost gamma zeta) cost gamma a zeta beta

def knots (gamma a zeta beta : ℝ) : Finset ℝ := {gamma, a, zeta, beta}

theorem not_mem_knots {x : ℝ} (hx : x ∉ knots gamma a zeta beta) :
    x ≠ gamma ∧ x ≠ a ∧ x ≠ zeta ∧ x ≠ beta := by
  simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hx

theorem adjusted_C1 (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k cost : ℝ) (i : Fin 3) : ContDiff ℝ 1 (adjusted F eta g k cost gamma a zeta beta i) := by
  fin_cases i
  · exact PathCyclePoisson.downBias_C1 hF ho.entry_pos eta 1 g
  · exact contDiff_const.add (middle_C1 hF ho.gamma_pos
      (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k)
  · exact contDiff_const.add (PathCyclePoisson.upBias_C1 hF eta 3 g zeta)

theorem bias_C1 (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta cost : ℝ) (i : Fin 3) : ContDiff ℝ 1 (bias F eta cost gamma a zeta beta i) :=
  adjusted_C1 hF ho eta _ _ cost i

theorem adjusted_C2_away (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k cost : ℝ) (i : Fin 3) {x : ℝ} (hx : 0 < x)
    (hn : x ∉ knots gamma a zeta beta) :
    ContDiffAt ℝ 2 (adjusted F eta g k cost gamma a zeta beta i) x := by
  obtain ⟨hxg, hxa, hxz, hxb⟩ := not_mem_knots hn
  fin_cases i
  · exact PathCyclePoisson.downBias_C2At hF ho.entry_pos hxa eta 1 g
  · exact contDiffAt_const.add (middle_C2_away hF ho.gamma_pos
      (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k hxg hxb)
  · exact contDiffAt_const.add (PathCyclePoisson.upBias_C2At hF hx hxz eta 3 g)

theorem bias_C2_away (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta cost : ℝ) (i : Fin 3) {x : ℝ} (hx : 0 < x)
    (hn : x ∉ knots gamma a zeta beta) : ContDiffAt ℝ 2 (bias F eta cost gamma a zeta beta i) x :=
  adjusted_C2_away hF ho eta _ _ cost i hx hn


private theorem shift_bounds {f : ℝ → ℝ} (c : ℝ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv f x| ≤ K ∧ |f x| ≤ K * |x|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (fun y => c + f y) x| ≤ K ∧
      |c + f x| ≤ K * (1 + |x|) := by
  obtain ⟨K, hK, hb⟩ := h
  refine ⟨K + |c|, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [deriv_const_add']
    exact (hb x).1.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hh := abs_add_le c (f x)
    nlinarith [(hb x).2, abs_nonneg c, abs_nonneg x,
      mul_nonneg (abs_nonneg c) (abs_nonneg x)]

theorem adjusted_bounds (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k cost : ℝ) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (adjusted F eta g k cost gamma a zeta beta i) x| ≤ K ∧
      |adjusted F eta g k cost gamma a zeta beta i x| ≤ K * (1 + |x|) := by
  fin_cases i
  · change ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (PathCyclePoisson.downBias F eta 1 g a) x| ≤ K ∧
        |PathCyclePoisson.downBias F eta 1 g a x| ≤ K * (1 + |x|)
    simpa only [zero_add] using shift_bounds 0 (PathCyclePoisson.downBias_bounds hF ho.entry_pos eta 1 g)
  · exact shift_bounds _ (middle_bounds hF ho.gamma_pos
      (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k)
  · exact shift_bounds _ (PathCyclePoisson.upBias_bounds hF ho.middle_pos.le eta 3 g)

theorem uniform_bounds (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, ∀ x : ℝ, 0 ≤ x →
      |deriv (bias F eta cost gamma a zeta beta i) x| ≤ K ∧
      |bias F eta cost gamma a zeta beta i x| ≤ K * (1 + x) := by
  choose K hK hb using adjusted_bounds hF ho eta (gain F eta cost gamma a zeta beta)
    (kappa F eta cost gamma zeta) cost
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x hx => ?_⟩
  have hi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  refine ⟨(hb i x).1.trans hi, ?_⟩
  have h := (hb i x).2
  rw [abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right hi (by positivity))

theorem middle_second_zero (hF : 1 < F) (hg : 0 < gamma) (hgb : gamma ≤ beta)
    (eta g k : ℝ) {x : ℝ} (hx : x < gamma ∨ beta < x) :
    deriv (deriv (middleBias F eta g k gamma beta)) x = 0 := by
  rw [middle_deriv hF hg hgb]
  rcases hx with hx | hx
  · have he : clampedSlope F eta g k gamma beta =ᶠ[𝓝 x]
        fun _ => CompatibleBias.middleSlope F eta g k gamma := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp only [clampedSlope, max_eq_left hy.le, min_eq_right hgb]
    rw [he.deriv_eq, deriv_const]
  · have he : clampedSlope F eta g k gamma beta =ᶠ[𝓝 x]
        fun _ => CompatibleBias.middleSlope F eta g k beta := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp only [clampedSlope, min_eq_left (hy.le.trans (le_max_right _ _))]
    rw [he.deriv_eq, deriv_const]

theorem adjusted_generator_branches (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k cost : ℝ) (i : Fin 3) {x : ℝ} (hx : 0 < x)
    (hn : x ∉ knots gamma a zeta beta) :
    GeneratorIdentity.generator F (adjusted F eta g k cost gamma a zeta beta i) x =
      g - GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) x ∨
    GeneratorIdentity.generator F (adjusted F eta g k cost gamma a zeta beta i) x =
      (1 - x) * deriv (adjusted F eta g k cost gamma a zeta beta i) x := by
  obtain ⟨hxg, hxa, hxz, hxb⟩ := not_mem_knots hn
  fin_cases i
  · rcases lt_or_gt_of_ne hxa with hl | hr
    · right
      change GeneratorIdentity.generator F (PathCyclePoisson.downBias F eta 1 g a) x =
        (1 - x) * deriv (PathCyclePoisson.downBias F eta 1 g a) x
      unfold GeneratorIdentity.generator
      rw [(PathCyclePoisson.downBias_second_zero_of_lt hF ho.entry_pos hl eta 1 g).deriv]
      simp
    · left
      exact PathCyclePoisson.generator_downBias hF ho.entry_pos hr eta 1 g
  · dsimp [adjusted, CompatibleMeasureCertificate.levels]
    simp only [GeneratorIntegrability.generator_const_add, deriv_const_add']
    rcases lt_or_gt_of_ne hxg with hl | hr
    · right
      unfold GeneratorIdentity.generator
      rw [middle_second_zero hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k (Or.inl hl)]
      simp
    · rcases lt_or_gt_of_ne hxb with hl | hrb
      · left
        exact middle_generator hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k hr hl
      · right
        unfold GeneratorIdentity.generator
        rw [middle_second_zero hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k (Or.inr hrb)]
        simp
  · dsimp [adjusted, CompatibleMeasureCertificate.levels]
    simp only [GeneratorIntegrability.generator_const_add, deriv_const_add']
    rcases lt_or_gt_of_ne hxz with hl | hr
    · left
      exact PathCyclePoisson.generator_upBias hF hx hl eta 3 g
    · right
      unfold GeneratorIdentity.generator
      rw [(PathCyclePoisson.upBias_second_zero_of_gt hF hr eta 3 g).deriv]
      simp

theorem generator_bound (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 3, ∀ x : ℝ, 0 < x → x ∉ knots gamma a zeta beta →
      |GeneratorIdentity.generator F (bias F eta cost gamma a zeta beta i) x| ≤ C * (1 + x) := by
  obtain ⟨K, hK, hb⟩ := uniform_bounds hF ho eta cost
  let g := gain F eta cost gamma a zeta beta
  let A (i : Fin 3) := |g| + AdjacentBiasGrowth.rewardGrowth eta (CompatibleMeasureCertificate.levels i)
  have hA (i : Fin 3) : 0 ≤ A i := add_nonneg (abs_nonneg _) (AdjacentBiasGrowth.rewardGrowth_nonneg _ _)
  let C := K + ∑ i, A i
  have hC : 0 ≤ C := add_nonneg hK (Finset.sum_nonneg fun i _ => hA i)
  have hKC : K ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i)
  have hiC (i : Fin 3) : A i ≤ C :=
    (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hK)
  refine ⟨C, hC, fun i x hx hn => ?_⟩
  change |GeneratorIdentity.generator F (adjusted F eta g (kappa F eta cost gamma zeta) cost gamma a zeta beta i) x| ≤ _
  rcases adjusted_generator_branches hF ho eta g (kappa F eta cost gamma zeta) cost i hx hn with hi | hi
  · rw [hi]
    exact (AdjacentBiasGrowth.gain_sub_reward_abs_le eta
      (CompatibleMeasureCertificate.levels i) g hx.le).trans
      (mul_le_mul_of_nonneg_right (hiC i) (by positivity))
  · rw [hi, abs_mul]
    have hh : |1 - x| ≤ 1 + x := by
      simpa only [abs_one, abs_of_nonneg hx.le] using abs_sub (1 : ℝ) x
    calc
      _ ≤ (1 + x) * K := mul_le_mul hh (hb i x hx.le).1 (abs_nonneg _) (by positivity)
      _ ≤ C * (1 + x) := by nlinarith [mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ 1 + x)]

theorem bias_regularity (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F eta cost gamma a zeta beta)) := by
  obtain ⟨K, hK, hb⟩ := uniform_bounds hF ho eta cost
  obtain ⟨C, hC, hg⟩ := generator_bound hF ho eta cost
  exact ⟨{
    knots := fun _ => knots gamma a zeta beta
    first := fun i => (bias_C1 hF ho eta cost i).contDiffOn
    second := fun i x hx => (bias_C2_away hF ho eta cost i hx.1 hx.2).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i x hx => (hb i x hx.le).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := hg
  }⟩

theorem generator_eq_of_holding (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta cost : ℝ) (i : Fin 3) {x : ℝ} (hx : 0 < x)
    (hn : x ∉ knots gamma a zeta beta)
    (hzero : i = 0 → a ≤ x) (hone : i = 1 → gamma ≤ x ∧ x ≤ beta)
    (htwo : i = 2 → x ≤ zeta) :
    GeneratorIdentity.generator F (bias F eta cost gamma a zeta beta i) x +
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) x =
        gain F eta cost gamma a zeta beta := by
  obtain ⟨hxg, hxa, hxz, hxb⟩ := not_mem_knots hn
  fin_cases i
  · change GeneratorIdentity.generator F (PathCyclePoisson.downBias F eta 1 _ a) x +
      GeneratorIdentity.reward eta 1 x = _
    rw [PathCyclePoisson.generator_downBias hF ho.entry_pos
      (lt_of_le_of_ne (hzero rfl) hxa.symm)]
    ring
  · dsimp [bias, adjusted, CompatibleMeasureCertificate.levels]
    rw [GeneratorIntegrability.generator_const_add]
    rw [middle_generator hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le
      eta _ _ (lt_of_le_of_ne (hone rfl).1 hxg.symm) (lt_of_le_of_ne (hone rfl).2 hxb)]
    ring
  · dsimp [bias, adjusted, CompatibleMeasureCertificate.levels]
    rw [GeneratorIntegrability.generator_const_add]
    rw [PathCyclePoisson.generator_upBias hF hx (lt_of_le_of_ne (htwo rfl) hxz)]
    ring

/-- The internal middle/high band is calibrated for every fixed ordered band. -/
theorem area23_kappa (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    area23 F eta (kappa F eta cost gamma zeta) gamma zeta = 2 * cost := by
  have h := (PairArea.bandValue_eq_iff_area hF ho.gamma_pos ho.gamma_lt_middle
    eta cost 2 3 (PairArea.bandValue F eta cost 2 3 gamma zeta)).mp rfl
  convert h using 1
  unfold area23 PairArea.bandArea middleIncrement kappa
  congr 1
  funext x
  ring

/-- The actual objective supplies the remaining coupling calibration. -/
theorem coupling_gain (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    coupling F eta (gain F eta cost gamma a zeta beta) (kappa F eta cost gamma zeta)
      gamma a beta = cost := by
  have h := FourThresholdReward.objective_sub_eq hF ho eta cost
    (gain F eta cost gamma a zeta beta) (kappa F eta cost gamma zeta)
  change gain F eta cost gamma a zeta beta - gain F eta cost gamma a zeta beta = _ at h
  rw [area23_kappa hF ho eta cost] at h
  simp only [sub_self, mul_zero, add_zero] at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right
    (FourThresholdOccupation.duration_pos hF ho).ne')

private theorem middle_up_increment (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k lo hi : ℝ) (hl : lo ∈ Icc gamma zeta) (hh : hi ∈ Icc gamma zeta) :
    (middleBias F eta g k gamma beta hi - PathCyclePoisson.upBias F eta 3 g zeta hi) -
      (middleBias F eta g k gamma beta lo - PathCyclePoisson.upBias F eta 3 g zeta lo) =
        ∫ x in lo..hi, (middleIncrement F eta x - k) / GreenPoisson.flux F x := by
  rw [← CompatibleBiasStrip.integral_deriv_C1
    ((middle_C1 hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k).sub
      (PathCyclePoisson.upBias_C1 hF eta 3 g zeta)) lo hi]
  apply intervalIntegral.integral_congr
  intro x hx
  have hxg : gamma ≤ x := (le_min hl.1 hh.1).trans hx.1
  have hxz : x ≤ zeta := hx.2.trans (max_le hl.2 hh.2)
  change deriv (middleBias F eta g k gamma beta - PathCyclePoisson.upBias F eta 3 g zeta) x = _
  rw [((middle_hasDerivAt hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k x).sub
    (PathCyclePoisson.upBias_hasDerivAt hF eta 3 g zeta x)).deriv,
    clampedSlope_eq hxg (hxz.trans ho.middle_lt_exit.le),
    PathCyclePoisson.upSlope_eq (ho.gamma_pos.le.trans hxg) hxz]
  exact CompatibleBias.middleSlope_sub_entrance hF (ho.gamma_pos.trans_le hxg) eta g k

private theorem middle_down_increment (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k : ℝ) :
    (middleBias F eta g k gamma beta beta - PathCyclePoisson.downBias F eta 1 g a beta) -
      (middleBias F eta g k gamma beta a - PathCyclePoisson.downBias F eta 1 g a a) =
        -(∫ x in a..beta, (PairArea.curve F eta 1 2 x - g + k) / GreenPoisson.flux F x) := by
  rw [← CompatibleBiasStrip.integral_deriv_C1
    ((middle_C1 hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k).sub
      (PathCyclePoisson.downBias_C1 hF ho.entry_pos eta 1 g)) a beta,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ho.entry_lt_exit.le] at hx
  change deriv (middleBias F eta g k gamma beta - PathCyclePoisson.downBias F eta 1 g a) x = _
  rw [((middle_hasDerivAt hF ho.gamma_pos (ho.gamma_lt_middle.trans ho.middle_lt_exit).le eta g k x).sub
    (PathCyclePoisson.downBias_hasDerivAt hF ho.entry_pos eta 1 g x)).deriv,
    clampedSlope_eq (ho.gamma_lt_entry.le.trans hx.1) hx.2,
    PathCyclePoisson.downSlope_eq hx.1,
    CompatibleBias.middleSlope_sub_tail hF (ho.entry_pos.trans_le hx.1)]
  ring

/-- All four actual switch equations follow from the two derived area identities. -/
theorem jump_calibration (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    bias F eta cost gamma a zeta beta 2 a - bias F eta cost gamma a zeta beta 0 a = cost ∧
    bias F eta cost gamma a zeta beta 1 zeta - bias F eta cost gamma a zeta beta 2 zeta = cost ∧
    bias F eta cost gamma a zeta beta 2 gamma - bias F eta cost gamma a zeta beta 1 gamma = cost ∧
    bias F eta cost gamma a zeta beta 0 beta - bias F eta cost gamma a zeta beta 1 beta = cost := by
  let g := gain F eta cost gamma a zeta beta
  let k := kappa F eta cost gamma zeta
  have hA := middle_up_increment hF ho eta g k gamma zeta
    ⟨le_rfl, ho.gamma_lt_middle.le⟩ ⟨ho.gamma_lt_middle.le, le_rfl⟩
  change _ = area23 F eta k gamma zeta at hA
  rw [area23_kappa hF ho eta cost] at hA
  have hB := middle_up_increment hF ho eta g k a gamma
    ⟨ho.gamma_lt_entry.le, ho.entry_lt_middle.le⟩ ⟨le_rfl, ho.gamma_lt_middle.le⟩
  have hD := middle_down_increment hF ho eta g k
  have hQ := coupling_gain hF ho eta cost
  change coupling F eta g k gamma a beta = cost at hQ
  unfold coupling at hQ
  simp only [bias, adjusted_zero, adjusted_one, adjusted_two]
  dsimp only [g, k] at hA hB hD hQ
  constructor
  · ring
  constructor
  · ring
  constructor <;> linarith

/-- Contact-triple form consumed by the actual recursive policy. -/
theorem jump_eq_of_contact (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta cost : ℝ)
    {i j : Fin 3} {x : ℝ}
    (hc : (i = 0 ∧ j = 2 ∧ x = a) ∨ (i = 2 ∧ j = 1 ∧ x = zeta) ∨
      (i = 1 ∧ j = 2 ∧ x = gamma) ∨ (i = 1 ∧ j = 0 ∧ x = beta)) :
    bias F eta cost gamma a zeta beta j x - bias F eta cost gamma a zeta beta i x = cost := by
  have h := jump_calibration hF ho eta cost
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

end ItoPort.FrozenFourThresholdBias
