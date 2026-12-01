import Switching.ActivePairBias
import Switching.PathCycleReward

/-!
# Analytic Poisson biases for a finite path cycle

Each upward phase uses the entrance-regular Poisson slope, extended constantly
past its positive upper threshold and below zero. The downward anchor phase
uses the tail-regular slope, extended constantly below the positive entry.
Their actual integral primitives are globally C1 with bounded derivatives.
The Poisson equations hold on the open regions occupied by their phases.
No pair-root equation is required at a cycle threshold.

The Green occupation measures identify the increments of these primitives.
Cycle consistency is then a deterministic integral identity, not an assumed
expected duration, regenerative theorem, or stochastic verification formula.
-/

noncomputable section
namespace ItoPort.PathCyclePoisson

open MeasureTheory Set Filter Switching
open Switching.PathCycleOccupation Switching.GreenOccupationKernel
open scoped Topology BigOperators ENNReal ContDiff

/-- Constant slope extensions make the upward primitive linear outside `[0,r]`. -/
def upSlope (F eta label g r x : ℝ) : ℝ :=
  ActivePairBias.entranceSlope F eta label g (min r (max 0 x))

/-- The downward primitive is extended linearly below its positive entry. -/
def downSlope (F eta label g a x : ℝ) : ℝ :=
  ActivePairBias.tailSlope F eta label g (max a x)

def upBias (F eta label g r x : ℝ) : ℝ := ∫ y in 0..x, upSlope F eta label g r y

def downBias (F eta label g a x : ℝ) : ℝ := ∫ y in 0..x, downSlope F eta label g a y

theorem upSlope_continuous {F : ℝ} (hF : 1 < F) (eta label g r : ℝ) :
    Continuous (upSlope F eta label g r) :=
  (ActivePairBias.entranceSlope_contDiff_one hF eta label g).continuous.comp
    (continuous_const.min (continuous_const.max continuous_id))

theorem downSlope_continuous {F a : ℝ} (hF : 1 < F) (ha : 0 < a)
    (eta label g : ℝ) : Continuous (downSlope F eta label g a) := by
  apply ContinuousOn.comp_continuous
    (ActivePairBias.tailSlope_contDiffOn_one hF eta label g).continuousOn
    (continuous_const.max continuous_id)
  intro x
  exact ha.trans_le (le_max_left _ _)

theorem upBias_hasDerivAt {F : ℝ} (hF : 1 < F) (eta label g r x : ℝ) :
    HasDerivAt (upBias F eta label g r) (upSlope F eta label g r x) x :=
  ((upSlope_continuous hF eta label g r).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem downBias_hasDerivAt {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g x : ℝ) :
    HasDerivAt (downBias F eta label g a) (downSlope F eta label g a x) x :=
  ((downSlope_continuous hF ha eta label g).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem upBias_deriv {F : ℝ} (hF : 1 < F) (eta label g r : ℝ) :
    deriv (upBias F eta label g r) = upSlope F eta label g r :=
  funext fun x => (upBias_hasDerivAt hF eta label g r x).deriv

theorem downBias_deriv {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    deriv (downBias F eta label g a) = downSlope F eta label g a :=
  funext fun x => (downBias_hasDerivAt hF ha eta label g x).deriv

theorem upBias_C1 {F : ℝ} (hF : 1 < F) (eta label g r : ℝ) :
    ContDiff ℝ 1 (upBias F eta label g r) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (upBias_hasDerivAt hF eta label g r x).differentiableAt, ?_⟩
  rw [upBias_deriv hF]
  exact upSlope_continuous hF eta label g r

theorem downBias_C1 {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    ContDiff ℝ 1 (downBias F eta label g a) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (downBias_hasDerivAt hF ha eta label g x).differentiableAt, ?_⟩
  rw [downBias_deriv hF ha]
  exact downSlope_continuous hF ha eta label g

theorem upSlope_eq {F eta label g r x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) :
    upSlope F eta label g r x = ActivePairBias.entranceSlope F eta label g x := by
  simp only [upSlope, max_eq_right hx, min_eq_right hxr]

theorem downSlope_eq {F eta label g a x : ℝ} (hax : a ≤ x) :
    downSlope F eta label g a x = ActivePairBias.tailSlope F eta label g x := by
  simp only [downSlope, max_eq_right hax]

theorem upBias_second_hasDerivAt {F x r : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hxr : x < r) (eta label g : ℝ) :
    HasDerivAt (deriv (upBias F eta label g r))
      ((g - PairCost.meanReward eta label) * GeneratorIdentity.thetaSlope F x) x := by
  rw [upBias_deriv hF]
  apply (ActivePairBias.entranceSlope_hasDerivAt_pos hF hx eta label g).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx, eventually_lt_nhds hxr] with y hy hyr
  exact upSlope_eq hy.le hyr.le

theorem downBias_second_hasDerivAt {F a x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hax : a < x) (eta label g : ℝ) :
    HasDerivAt (deriv (downBias F eta label g a))
      (-(g - PairCost.meanReward eta label) *
        (F / x * (-1 - (1 - x) * GreenPoisson.downwardDensity F x))) x := by
  rw [downBias_deriv hF ha]
  apply (ActivePairBias.tailSlope_hasDerivAt hF (ha.trans hax) eta label g).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hax] with y hy
  exact downSlope_eq hy.le

theorem generator_upBias {F x r : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hxr : x < r) (eta label g : ℝ) :
    GeneratorIdentity.generator F (upBias F eta label g r) x =
      g - GeneratorIdentity.reward eta label x := by
  unfold GeneratorIdentity.generator
  rw [(upBias_second_hasDerivAt hF hx hxr eta label g).deriv,
    upBias_deriv hF, upSlope_eq hx.le hxr.le]
  simp only [ActivePairBias.entranceSlope, GeneratorIdentity.thetaSlope,
    PairCost.meanReward, GeneratorIdentity.reward]
  field_simp [hx.ne', (ThetaKernel.parameter_pos hF).ne']
  ring

theorem generator_downBias {F a x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hax : a < x) (eta label g : ℝ) :
    GeneratorIdentity.generator F (downBias F eta label g a) x =
      g - GeneratorIdentity.reward eta label x := by
  unfold GeneratorIdentity.generator
  rw [(downBias_second_hasDerivAt hF ha hax eta label g).deriv,
    downBias_deriv hF ha, downSlope_eq hax.le]
  simp only [ActivePairBias.tailSlope, PairCost.meanReward, GeneratorIdentity.reward]
  field_simp [(ha.trans hax).ne', (ThetaKernel.parameter_pos hF).ne']
  ring

theorem upSlope_bounded {F r : ℝ} (hF : 1 < F) (hr : 0 ≤ r) (eta label g : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |upSlope F eta label g r x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).bddAbove_image
    (ActivePairBias.entranceSlope_contDiff_one hF eta label g).continuous.abs.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun x => ?_⟩
  apply le_trans _ (le_max_right _ _)
  exact hK ⟨min r (max 0 x), ⟨le_min hr (le_max_left _ _), min_le_left _ _⟩, rfl⟩

theorem downSlope_bounded {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |downSlope F eta label g a x| ≤ K := by
  obtain ⟨K, hK⟩ := GammaTailRatio.downwardDensity_bounded_on_Ici hF ha
  refine ⟨max 0 (|g - PairCost.meanReward eta label| * K + |label ^ 2 / 2|),
    le_max_left _ _, fun x => ?_⟩
  unfold downSlope ActivePairBias.tailSlope
  calc
    _ ≤ |-(g - PairCost.meanReward eta label) * GreenPoisson.downwardDensity F (max a x)| +
        |label ^ 2 / 2| := abs_sub _ _
    _ = |g - PairCost.meanReward eta label| * |GreenPoisson.downwardDensity F (max a x)| +
        |label ^ 2 / 2| := by rw [abs_mul, abs_neg]
    _ ≤ |g - PairCost.meanReward eta label| * K + |label ^ 2 / 2| :=
      add_le_add (mul_le_mul_of_nonneg_left (hK _ (le_max_left _ _)) (abs_nonneg _)) le_rfl
    _ ≤ _ := le_max_right _ _

private theorem primitive_bounds {s : ℝ → ℝ} (hc : Continuous s) {K : ℝ}
    (hs : ∀ x, |s x| ≤ K) :
    ∀ x, |deriv (fun x => ∫ y in 0..x, s y) x| ≤ K ∧
      |∫ y in 0..x, s y| ≤ K * |x| := by
  have hd (x : ℝ) := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  intro x
  refine ⟨by rw [(hd x).deriv]; exact hs x, ?_⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun x => ∫ y in 0..x, s y) (s := univ)
    (fun y _ => (hd y).differentiableAt)
    (fun y _ => by simpa only [(hd y).deriv, Real.norm_eq_abs] using hs y)
    convex_univ (mem_univ 0) (mem_univ x)
  simpa only [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] using hh

theorem upBias_bounds {F r : ℝ} (hF : 1 < F) (hr : 0 ≤ r) (eta label g : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (upBias F eta label g r) x| ≤ K ∧
      |upBias F eta label g r x| ≤ K * |x| := by
  obtain ⟨K, hK, hs⟩ := upSlope_bounded hF hr eta label g
  exact ⟨K, hK, primitive_bounds (upSlope_continuous hF eta label g r) hs⟩

theorem downBias_bounds {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (downBias F eta label g a) x| ≤ K ∧
      |downBias F eta label g a x| ≤ K * |x| := by
  obtain ⟨K, hK, hs⟩ := downSlope_bounded hF ha eta label g
  exact ⟨K, hK, primitive_bounds (downSlope_continuous hF ha eta label g) hs⟩

/-- The entrance slope is the actual lower Gamma reward-deficit integral over flux. -/
theorem entranceSlope_eq_integral {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta label g : ℝ) :
    ActivePairBias.entranceSlope F eta label g x =
      (∫ y in Iic x, g - GeneratorIdentity.reward eta label y ∂GammaMeasure.law F) /
        GreenPoisson.flux F x := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have heq : (fun y => g - GeneratorIdentity.reward eta label y) =
      fun y => g * (1 : ℝ) - GeneratorIdentity.reward eta label y := by simp
  rw [heq, integral_sub (integrable_const _) (GreenTruncatedMoments.reward_integrable hF eta label).integrableOn,
    integral_const_mul, GreenTruncatedMoments.integral_Iic_one hF hx.le,
    GreenTruncatedMoments.integral_Iic_reward hF hx.le]
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  rw [ActivePairBias.entranceSlope, ← ht]
  field_simp [(GreenPoisson.flux_pos hF hx).ne']
  ring

/-- The tail slope is minus the actual upper Gamma reward-deficit integral over flux. -/
theorem tailSlope_eq_integral {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta label g : ℝ) :
    ActivePairBias.tailSlope F eta label g x =
      -((∫ y in Ioi x, g - GeneratorIdentity.reward eta label y ∂GammaMeasure.law F) /
        GreenPoisson.flux F x) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi : Integrable (fun y => g - GeneratorIdentity.reward eta label y) (GammaMeasure.law F) :=
    (integrable_const _).sub (GreenTruncatedMoments.reward_integrable hF eta label)
  have htotal : (∫ y, g - GeneratorIdentity.reward eta label y ∂GammaMeasure.law F) =
      g - PairCost.meanReward eta label := by
    rw [integral_sub (integrable_const _) (GreenTruncatedMoments.reward_integrable hF eta label),
      StationaryAnchor.integral_reward_law hF]
    simp
  have hs := integral_add_compl (s := Iic x) measurableSet_Iic hi
  rw [compl_Iic, htotal] at hs
  have hent := entranceSlope_eq_integral hF hx eta label g
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  rw [eq_div_iff hq] at hent
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  rw [div_eq_iff hq] at ht
  unfold ActivePairBias.tailSlope GreenPoisson.downwardDensity
  have hupper : (∫ y in Ioi x, g - GeneratorIdentity.reward eta label y ∂GammaMeasure.law F) =
      (g - PairCost.meanReward eta label) * (1 - GreenPoisson.cumulative F x) +
        label ^ 2 / 2 * GreenPoisson.flux F x := by
    unfold ActivePairBias.entranceSlope at hent
    rw [← hent] at hs
    rw [ht]
    nlinarith [hs]
  rw [hupper]
  field_simp
  ring

/-- On an actual upward leg, the primitive increment is its Green reward deficit. -/
theorem upBias_increment {F a b r : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (hbr : b ≤ r) (eta label g : ℝ) :
    upBias F eta label g r b - upBias F eta label g r a =
      ∫ x, g - GeneratorIdentity.reward eta label x ∂upwardMeasure F a b := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi : Integrable (fun x => g - GeneratorIdentity.reward eta label x) (GammaMeasure.law F) :=
    (integrable_const _).sub (GreenTruncatedMoments.reward_integrable hF eta label)
  rw [GreenOccupationKernel.integral_upward hF ha hab hi]
  calc
    _ = ∫ x in a..b, upSlope F eta label g r x := by
      rw [upBias, upBias, ← intervalIntegral.integral_add_adjacent_intervals
        ((upSlope_continuous hF eta label g r).intervalIntegrable 0 a)
        ((upSlope_continuous hF eta label g r).intervalIntegrable a b)]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Icc a b := uIcc_of_le hab ▸ hx
      rw [upSlope_eq (ha.le.trans hx'.1) (hx'.2.trans hbr)]
      exact entranceSlope_eq_integral hF (ha.trans_le hx'.1) eta label g

/-- On the actual downward anchor leg, the sign is reversed because the state
moves from `b` down to its entry `a`. -/
theorem downBias_increment {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (eta label g : ℝ) :
    downBias F eta label g a a - downBias F eta label g a b =
      ∫ x, g - GeneratorIdentity.reward eta label x ∂downwardMeasure F a b := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi : Integrable (fun x => g - GeneratorIdentity.reward eta label x) (GammaMeasure.law F) :=
    (integrable_const _).sub (GreenTruncatedMoments.reward_integrable hF eta label)
  rw [GreenOccupationKernel.integral_downward hF ha hab hi]
  calc
    _ = ∫ x in a..b, -downSlope F eta label g a x := by
      rw [intervalIntegral.integral_neg, downBias, downBias,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((downSlope_continuous hF ha eta label g).intervalIntegrable 0 a)
          ((downSlope_continuous hF ha eta label g).intervalIntegrable a b)]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Icc a b := uIcc_of_le hab ▸ hx
      dsimp only
      rw [downSlope_eq hx'.1, tailSlope_eq_integral hF (ha.trans_le hx'.1), neg_neg]


section Cycle
variable {k : ℕ}

/-- The anchor is tail regular; each positive phase is entrance regular. -/
def phaseBias (F eta g entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ → ℝ :=
  Fin.cases (downBias F eta (level 0) g entry)
    (fun i => upBias F eta (level i.succ) g (crossing i))

@[simp] theorem phaseBias_zero (F eta g entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) :
    phaseBias F eta g entry crossing level 0 = downBias F eta (level 0) g entry := rfl

@[simp] theorem phaseBias_succ (F eta g entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) (i : Fin k) :
    phaseBias F eta g entry crossing level i.succ = upBias F eta (level i.succ) g (crossing i) := rfl

theorem phaseBias_C1 {F entry : ℝ} (hF : 1 < F) (he : 0 < entry)
    (crossing : Fin k → ℝ) (eta g : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    ContDiff ℝ 1 (phaseBias F eta g entry crossing level i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact downBias_C1 hF he eta (level 0) g
  · exact upBias_C1 hF eta (level j.succ) g (crossing j)

theorem phaseBias_increment {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta g : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    phaseBias F eta g entry crossing level i (switchPoint entry crossing i) -
      phaseBias F eta g entry crossing level i (boundary entry crossing i) =
      ∫ x, g - GeneratorIdentity.reward eta (level i) x ∂rawOccupation F entry crossing i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact downBias_increment hF he (entry_le_boundary entry crossing hentry 0) eta (level 0) g
  · simpa only [phaseBias_succ, switchPoint_succ, rawOccupation_succ, leg] using
      upBias_increment hF (boundary_pos crossing he hentry j.succ)
        (show boundary entry crossing j.succ ≤ crossing j by
          simpa only [boundary_castSucc] using
            boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ j))
        le_rfl eta (level j.succ) g

private theorem reward_integrable_raw {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    Integrable (GeneratorIdentity.reward eta (level i)) (rawOccupation F entry crossing i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact integrable_downward hF he (entry_le_boundary entry crossing hentry 0)
      (GreenTruncatedMoments.reward_integrable hF eta (level 0))
  · exact integrable_upward hF (boundary_pos crossing he hentry j.succ)
      (show boundary entry crossing j.succ ≤ crossing j by
        simpa only [boundary_castSucc] using
          boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ j))
      (GreenTruncatedMoments.reward_integrable hF eta (level j.succ))

/-- The loop increment of the actual primitives is the genuine total Green
reward deficit, for any level `g`. -/
theorem sum_phaseBias_increment (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta g : ℝ) (level : Fin (k + 1) → ℝ) :
    (∑ i, (phaseBias F eta g entry crossing level i (switchPoint entry crossing i) -
      phaseBias F eta g entry crossing level i (boundary entry crossing i))) =
      duration F entry crossing * g -
        ∑ i, ∫ x, GeneratorIdentity.reward eta (level i) x ∂rawOccupation F entry crossing i := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have : ∀ i, IsFiniteMeasure (rawOccupation F entry crossing i) :=
    rawOccupation_finite crossing hF he hentry hcross
  simp_rw [phaseBias_increment crossing hF he hentry hcross eta g level]
  have hsum : (∑ i : Fin (k + 1), ∫ _ : ℝ, g ∂rawOccupation F entry crossing i) =
      duration F entry crossing * g := by
    rw [← integral_finsetSum_measure (fun i _ => integrable_const g),
      rawOccupation_sum crossing hF he hentry hcross, integral_smul_measure,
      ENNReal.toReal_ofReal (duration_pos hk crossing hF he hentry).le]
    simp
  simp_rw [integral_sub (integrable_const _)
    (reward_integrable_raw crossing hF he hentry hcross eta level _)]
  rw [Finset.sum_sub_distrib, hsum]

/-- The gain is the objective of the already constructed actual normalized
occupation/switching measures, not an assumed stochastic cycle reward. -/
def gain (hk : 0 < k) (F eta cost entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) : ℝ :=
  OccupationGap.objective (occupation F entry crossing) (switching hk F entry crossing)
    (fun i => GeneratorIdentity.reward eta (level i)) cost

theorem gain_balance (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    duration F entry crossing * gain hk F eta cost entry crossing level -
      (∑ i, ∫ x, GeneratorIdentity.reward eta (level i) x ∂rawOccupation F entry crossing i) =
        -((k + 1 : ℕ) : ℝ) * cost := by
  rw [gain, PathCycleReward.objective_eq hk crossing hF he hentry hcross eta cost level,
    PathCycleReward.raw_running_reward hk crossing hF he hentry hcross eta level]
  simp only [CycleNumerator.numerator, Fintype.card_fin]
  field_simp [(duration_pos hk crossing hF he hentry).ne']
  push_cast
  ring

/-- The consistency relation is proved from the deterministic objective and
actual Green integrals, without expected hitting-time premises. -/
theorem loop_consistency (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    (∑ i, (phaseBias F eta (gain hk F eta cost entry crossing level) entry crossing level i
        (switchPoint entry crossing i) -
      phaseBias F eta (gain hk F eta cost entry crossing level) entry crossing level i
        (boundary entry crossing i))) = -((k + 1 : ℕ) : ℝ) * cost := by
  rw [sum_phaseBias_increment hk crossing hF he hentry hcross]
  exact gain_balance hk crossing hF he hentry hcross eta cost level
/-- Explicit accumulated constants enforce every downward path jump. -/
def offset (base : Fin (k + 1) → ℝ → ℝ) (crossing : Fin k → ℝ)
    (cost : ℝ) : Fin (k + 1) → ℝ :=
  Fin.partialSum (fun i => base i.castSucc (crossing i) - base i.succ (crossing i) - cost)

def adjusted (base : Fin (k + 1) → ℝ → ℝ) (crossing : Fin k → ℝ)
    (cost : ℝ) (i : Fin (k + 1)) (x : ℝ) : ℝ :=
  offset base crossing cost i + base i x

theorem adjusted_downward_jump (base : Fin (k + 1) → ℝ → ℝ) (crossing : Fin k → ℝ)
    (cost : ℝ) (i : Fin k) :
    adjusted base crossing cost i.castSucc (crossing i) -
      adjusted base crossing cost i.succ (crossing i) = cost := by
  unfold adjusted offset
  rw [Fin.partialSum_succ]
  ring

/-- The last jump is forced by the full deterministic loop consistency; it is
not an extra equation imposed on the entrance or the pair curves. -/
theorem entry_jump_of_consistency (base : Fin (k + 1) → ℝ → ℝ)
    (entry cost : ℝ) (crossing : Fin k → ℝ)
    (hloop : (∑ i, (base i (switchPoint entry crossing i) - base i (boundary entry crossing i))) =
      -((k + 1 : ℕ) : ℝ) * cost) :
    adjusted base crossing cost (Fin.last k) entry - adjusted base crossing cost 0 entry = cost := by
  let f := adjusted base crossing cost
  have hfloop : (∑ i, (f i (switchPoint entry crossing i) - f i (boundary entry crossing i))) =
      -((k + 1 : ℕ) : ℝ) * cost := by
    simpa only [f, adjusted, add_sub_add_left_eq_sub] using hloop
  have hj : (∑ i : Fin k, f i.castSucc (crossing i)) -
      (∑ i : Fin k, f i.succ (crossing i)) = (k : ℝ) * cost := by
    rw [← Finset.sum_sub_distrib]
    simp only [f, adjusted_downward_jump, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have ht : (∑ i : Fin k, f i.castSucc (crossing i)) + f (Fin.last k) entry =
      f 0 (boundary entry crossing 0) + ∑ i : Fin k, f i.succ (boundary entry crossing i.succ) := by
    have h1 := Fin.sum_univ_castSucc (fun i => f i (boundary entry crossing i))
    have h2 := Fin.sum_univ_succ (fun i => f i (boundary entry crossing i))
    simpa only [boundary_castSucc, boundary_last] using h1.symm.trans h2
  rw [Fin.sum_univ_succ] at hfloop
  simp only [switchPoint_zero, switchPoint_succ, Finset.sum_sub_distrib,
    Nat.cast_add, Nat.cast_one] at hfloop
  change f (Fin.last k) entry - f 0 entry = cost
  linarith

/-- The explicit cost-adjusted cycle family at its actual Green objective. -/
def bias (hk : 0 < k) (F eta cost entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ → ℝ :=
  adjusted (phaseBias F eta (gain hk F eta cost entry crossing level) entry crossing level)
    crossing cost

theorem bias_jump (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    bias hk F eta cost entry crossing level (destination i) (switchPoint entry crossing i) -
      bias hk F eta cost entry crossing level i (switchPoint entry crossing i) = cost := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact entry_jump_of_consistency _ entry cost crossing
      (loop_consistency hk crossing hF he hentry hcross eta cost level)
  · exact adjusted_downward_jump _ crossing cost j

theorem bias_C1 (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (eta cost : ℝ) (level : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : ContDiff ℝ 1 (bias hk F eta cost entry crossing level i) :=
  contDiff_const.add (phaseBias_C1 hF he crossing eta _ level i)

theorem generator_bias_zero (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hex : entry < x) (eta cost : ℝ)
    (level : Fin (k + 1) → ℝ) :
    GeneratorIdentity.generator F (bias hk F eta cost entry crossing level 0) x =
      gain hk F eta cost entry crossing level - GeneratorIdentity.reward eta (level 0) x := by
  rw [show bias hk F eta cost entry crossing level 0 =
      fun x => offset (phaseBias F eta (gain hk F eta cost entry crossing level) entry crossing level)
        crossing cost 0 + downBias F eta (level 0) (gain hk F eta cost entry crossing level) entry x from rfl]
  rw [GeneratorIntegrability.generator_const_add]
  exact generator_downBias hF he hex eta (level 0) _

theorem generator_bias_succ (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (i : Fin k) (hx : 0 < x) (hxr : x < crossing i) (eta cost : ℝ)
    (level : Fin (k + 1) → ℝ) :
    GeneratorIdentity.generator F (bias hk F eta cost entry crossing level i.succ) x =
      gain hk F eta cost entry crossing level - GeneratorIdentity.reward eta (level i.succ) x := by
  rw [show bias hk F eta cost entry crossing level i.succ =
      fun x => offset (phaseBias F eta (gain hk F eta cost entry crossing level) entry crossing level)
        crossing cost i.succ + upBias F eta (level i.succ) (gain hk F eta cost entry crossing level)
          (crossing i) x from rfl]
  rw [GeneratorIntegrability.generator_const_add]
  exact generator_upBias hF hx hxr eta (level i.succ) _

theorem bias_bounds (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (bias hk F eta cost entry crossing level i) x| ≤ K ∧
      |bias hk F eta cost entry crossing level i x| ≤ K * (1 + |x|) := by
  let g := gain hk F eta cost entry crossing level
  have hp : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      |deriv (phaseBias F eta g entry crossing level i) x| ≤ K ∧
      |phaseBias F eta g entry crossing level i x| ≤ K * |x| := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact downBias_bounds hF he eta (level 0) g
    · exact upBias_bounds hF (he.trans (hentry j)).le eta (level j.succ) g
  obtain ⟨K, hK, hb⟩ := hp
  let c := offset (phaseBias F eta g entry crossing level) crossing cost i
  refine ⟨K + |c|, by positivity, fun x => ⟨?_, ?_⟩⟩
  · have hd : deriv (bias hk F eta cost entry crossing level i) =
        deriv (phaseBias F eta g entry crossing level i) := deriv_const_add' c
    rw [hd]
    exact (hb x).1.trans (le_add_of_nonneg_right (abs_nonneg _))
  · change |c + phaseBias F eta g entry crossing level i x| ≤ _
    have hh := abs_add_le c (phaseBias F eta g entry crossing level i x)
    nlinarith [(hb x).2, abs_nonneg c, abs_nonneg x, mul_nonneg (abs_nonneg c) (abs_nonneg x)]

end Cycle

/-- C2 regularity on the occupied open upward phase. -/
theorem upBias_C2On {F : ℝ} (hF : 1 < F) (eta label g r : ℝ) :
    ContDiffOn ℝ 2 (upBias F eta label g r) (Ioo 0 r) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨(upBias_C1 hF eta label g r).differentiable (by norm_num) |>.differentiableOn,
    by norm_num, ?_⟩
  rw [upBias_deriv hF]
  apply (ActivePairBias.entranceSlope_contDiff_one hF eta label g).contDiffOn.congr
  intro x hx
  exact upSlope_eq hx.1.le hx.2.le

/-- Above its upper cutoff the upward primitive has constant slope. -/
theorem upBias_C2On_above {F : ℝ} (hF : 1 < F) (eta label g r : ℝ) :
    ContDiffOn ℝ 2 (upBias F eta label g r) (Ioi r) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨(upBias_C1 hF eta label g r).differentiable (by norm_num) |>.differentiableOn,
    by norm_num, ?_⟩
  rw [upBias_deriv hF]
  apply (contDiffOn_const (c := ActivePairBias.entranceSlope F eta label g r)).congr
  intro x hx
  have hxr : r < x := hx
  simp only [upSlope, min_eq_left (hxr.le.trans (le_max_right _ _))]

/-- C2 regularity on the occupied open downward phase. -/
theorem downBias_C2On {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    ContDiffOn ℝ 2 (downBias F eta label g a) (Ioi a) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨(downBias_C1 hF ha eta label g).differentiable (by norm_num) |>.differentiableOn,
    by norm_num, ?_⟩
  rw [downBias_deriv hF ha]
  apply ((ActivePairBias.tailSlope_contDiffOn_one hF eta label g).mono
    (fun x hx => ha.trans hx)).congr
  intro x hx
  have hax : a < x := hx
  exact downSlope_eq hax.le

/-- Below its entry cutoff the downward primitive has constant slope. -/
theorem downBias_C2On_below {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (eta label g : ℝ) :
    ContDiffOn ℝ 2 (downBias F eta label g a) (Iio a) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨(downBias_C1 hF ha eta label g).differentiable (by norm_num) |>.differentiableOn,
    by norm_num, ?_⟩
  rw [downBias_deriv hF ha]
  apply (contDiffOn_const (c := ActivePairBias.tailSlope F eta label g a)).congr
  intro x hx
  have hxa : x < a := hx
  simp only [downSlope, max_eq_left hxa.le]

theorem upBias_C2At {F x r : ℝ} (hF : 1 < F) (hx : 0 < x) (hxr : x ≠ r)
    (eta label g : ℝ) : ContDiffAt ℝ 2 (upBias F eta label g r) x := by
  rcases lt_or_gt_of_ne hxr with hlt | hgt
  · exact (upBias_C2On hF eta label g r).contDiffAt (Ioo_mem_nhds hx hlt)
  · exact (upBias_C2On_above hF eta label g r).contDiffAt (Ioi_mem_nhds hgt)

theorem downBias_C2At {F a x : ℝ} (hF : 1 < F) (ha : 0 < a) (hxa : x ≠ a)
    (eta label g : ℝ) : ContDiffAt ℝ 2 (downBias F eta label g a) x := by
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · exact (downBias_C2On_below hF ha eta label g).contDiffAt (Iio_mem_nhds hlt)
  · exact (downBias_C2On hF ha eta label g).contDiffAt (Ioi_mem_nhds hgt)

section CycleRegularity
variable {k : ℕ}

/-- A positive phase has at most one C2 seam in the positive state space. -/
theorem bias_C2At_succ (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (i : Fin k) (hx : 0 < x) (hxr : x ≠ crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    ContDiffAt ℝ 2 (bias hk F eta cost entry crossing level i.succ) x :=
  contDiffAt_const.add (upBias_C2At hF hx hxr eta (level i.succ) _)

/-- The anchor has only its entry seam. -/
theorem bias_C2At_zero (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hxe : x ≠ entry)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    ContDiffAt ℝ 2 (bias hk F eta cost entry crossing level 0) x :=
  contDiffAt_const.add (downBias_C2At hF he hxe eta (level 0) _)

/-- One finite bound controls all actual phase biases on the whole real line. -/
theorem bias_uniform_bounds (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, |deriv (bias hk F eta cost entry crossing level i) x| ≤ K ∧
      |bias hk F eta cost entry crossing level i x| ≤ K * (1 + |x|) := by
  choose K hK hb using bias_bounds hk crossing hF he hentry eta cost level
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x => ?_⟩
  have hi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  exact ⟨(hb i x).1.trans hi,
    (hb i x).2.trans (mul_le_mul_of_nonneg_right hi (by positivity))⟩

end CycleRegularity

theorem upBias_second_zero_of_gt {F r x : ℝ} (hF : 1 < F) (hrx : r < x)
    (eta label g : ℝ) : HasDerivAt (deriv (upBias F eta label g r)) 0 x := by
  rw [upBias_deriv hF]
  apply (hasDerivAt_const x (ActivePairBias.entranceSlope F eta label g r)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hrx] with y hy
  simp only [upSlope, min_eq_left (hy.le.trans (le_max_right _ _))]

theorem downBias_second_zero_of_lt {F a x : ℝ} (hF : 1 < F) (ha : 0 < a) (hxa : x < a)
    (eta label g : ℝ) : HasDerivAt (deriv (downBias F eta label g a)) 0 x := by
  rw [downBias_deriv hF ha]
  apply (hasDerivAt_const x (ActivePairBias.tailSlope F eta label g a)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hxa] with y hy
  simp only [downSlope, max_eq_left hy.le]

section GlobalGenerator
variable {k : ℕ}

/-- Outside its occupied region the phase is genuinely linear, hence its
second derivative contribution to the generator vanishes. -/
theorem generator_bias_branches (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (eta cost : ℝ) (level : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) (hx : 0 < x) (hne : x ≠ switchPoint entry crossing i) :
    GeneratorIdentity.generator F (bias hk F eta cost entry crossing level i) x =
        gain hk F eta cost entry crossing level - GeneratorIdentity.reward eta (level i) x ∨
      GeneratorIdentity.generator F (bias hk F eta cost entry crossing level i) x =
        (1 - x) * deriv (bias hk F eta cost entry crossing level i) x := by
  refine Fin.cases ?_ (fun j => ?_) i hne
  · intro hne
    change x ≠ entry at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have hd : deriv (bias hk F eta cost entry crossing level 0) =
          deriv (downBias F eta (level 0) (gain hk F eta cost entry crossing level) entry) :=
        deriv_const_add' _
      unfold GeneratorIdentity.generator
      rw [hd, (downBias_second_zero_of_lt hF he hlt eta (level 0) _).deriv]
      ring
    · exact Or.inl (generator_bias_zero hk crossing hF he hgt eta cost level)
  · intro hne
    change x ≠ crossing j at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (generator_bias_succ hk crossing hF j hx hlt eta cost level)
    · right
      have hd : deriv (bias hk F eta cost entry crossing level j.succ) =
          deriv (upBias F eta (level j.succ) (gain hk F eta cost entry crossing level) (crossing j)) :=
        deriv_const_add' _
      unfold GeneratorIdentity.generator
      rw [hd, (upBias_second_zero_of_gt hF hgt eta (level j.succ) _).deriv]
      ring

private theorem reward_deficit_abs_le (eta label g : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |g - GeneratorIdentity.reward eta label x| ≤
      (|g - eta * label| + label ^ 2 / 2) * (1 + x) := by
  have heq : g - GeneratorIdentity.reward eta label x =
      (g - eta * label) + (label ^ 2 / 2) * x := by unfold GeneratorIdentity.reward; ring
  rw [heq]
  have hh := abs_add_le (g - eta * label) (label ^ 2 / 2 * x)
  rw [abs_of_nonneg (mul_nonneg (by positivity) hx)] at hh
  nlinarith [abs_nonneg (g - eta * label), sq_nonneg label,
    mul_nonneg (abs_nonneg (g - eta * label)) hx]

/-- A single global positive-domain generator bound covers all phase functions
away from their finite seams, including their linear extensions. -/
theorem bias_generator_bound (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, 0 < x → x ≠ switchPoint entry crossing i →
      |GeneratorIdentity.generator F (bias hk F eta cost entry crossing level i) x| ≤ C * (1 + x) := by
  obtain ⟨K, hK, hb⟩ := bias_uniform_bounds hk crossing hF he hentry eta cost level
  let A (i : Fin (k + 1)) :=
    |gain hk F eta cost entry crossing level - eta * level i| + (level i) ^ 2 / 2
  have hA (i : Fin (k + 1)) : 0 ≤ A i := by dsimp [A]; positivity
  let C := K + ∑ i, A i
  have hC : 0 ≤ C := add_nonneg hK (Finset.sum_nonneg fun i _ => hA i)
  have hKC : K ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i)
  have hiC (i : Fin (k + 1)) : A i ≤ C :=
    (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hK)
  refine ⟨C, hC, fun i x hx hne => ?_⟩
  rcases generator_bias_branches hk crossing hF he eta cost level i hx hne with hi | ho
  · rw [hi]
    exact (reward_deficit_abs_le eta (level i) _ hx.le).trans
      (mul_le_mul_of_nonneg_right (hiC i) (by positivity))
  · rw [ho, abs_mul]
    have hab : |1 - x| ≤ 1 + x := by
      have hh := abs_sub (1 : ℝ) x
      simpa only [abs_one, abs_of_nonneg hx.le] using hh
    calc
      _ ≤ (1 + x) * K := mul_le_mul hab (hb i x).1 (abs_nonneg _) (by positivity)
      _ ≤ C * (1 + x) := by nlinarith [mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ 1 + x)]

end GlobalGenerator
end ItoPort.PathCyclePoisson
