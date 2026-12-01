import Switching.PairPremiumDerivative
import Switching.HighPremiumMeasureValue
import Mathlib.Analysis.Convex.Continuous

/-!
# Actual premium regularity of the active two-label measure value

Roots are selected from the two monotone branches of the actual pair curve.
Continuity of the finite convex value and its continuous supporting band
slope establish premium differentiability. Simple-root differentiation then
gives differentiable endpoints, discharging the moving-root assumptions of
`PairPremiumDerivative`. No endpoint trajectory or value derivative is an
external hypothesis, and no stochastic realization is asserted.
-/

noncomputable section
namespace Switching.PairPremiumRegularity
open Set Filter MeasureTheory
open scoped Topology

def value (F cost i j eta : ℝ) : ℝ :=
  BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta

def Active (F cost i j eta : ℝ) : Prop :=
  0 < eta ∧ max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < value F cost i j eta

def lower (F cost i j eta : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioo 0 (PairArea.peak eta i j))
    (value F cost i j eta)

def upper (F cost i j eta : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioi (PairArea.peak eta i j))
    (value F cost i j eta)

theorem value_continuous {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost) (i j : ℝ) :
    Continuous (value F cost i j) := by
  change Continuous (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost)
  simpa only [continuousOn_univ] using
    (ConvexOn.continuousOn isOpen_univ (BalancedPremium.value_convex hF
      (PairBandValue.levels i j) (fun _ => 0) hc))

theorem holding_continuous (i j : ℝ) :
    Continuous (fun eta => max (PairCost.meanReward eta i) (PairCost.meanReward eta j)) := by
  unfold PairCost.meanReward
  fun_prop

theorem active_eventually {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 ≤ cost)
    (ha : Active F cost i j eta) : ∀ᶠ b in 𝓝 eta, Active F cost i j b := by
  exact (eventually_gt_nhds ha.1).and
    ((holding_continuous i j).continuousAt.eventually_lt (value_continuous hF hc i j).continuousAt ha.2)

private theorem pairLevel_eq_levels (i j : ℝ) :
    (fun l : Fin 2 => PairMeasureThreshold.pairLevel i j l) = PairBandValue.levels i j := by
  funext l
  fin_cases l <;> rfl

/-- Activity itself supplies roots and the area equation in either premium
regime. No continuity theorem for the critical cost is needed. -/
theorem exists_roots {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    ∃ u w, 0 < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧
      PairArea.curve F eta i j u = value F cost i j eta ∧
      PairArea.curve F eta i j w = value F cost i j eta ∧
      PairArea.area F eta i j (value F cost i j eta) = 2 * cost := by
  by_cases hm : eta < (i + j) / 2
  · have hbelow : cost < PairCost.gammaCost F eta i j := by
      by_contra h
      have ht := (PairMeasureThreshold.value_eq_bestHolding_iff hF ha.1 hij hm hc.le).2
        (le_of_not_gt h)
      have hv : value F cost i j eta =
          max (PairCost.meanReward eta i) (PairCost.meanReward eta j) := by
        simpa only [PairMeasureThreshold.value, PairMeasureThreshold.bestHolding,
          pairLevel_eq_levels, value] using ht
      exact ha.2.ne' hv
    have hs := PairAreaDerivative.activeLevel_spec hF ha.1 hij hm hc hbelow
    have hv := ActivePairMeasureValue.value_eq_activeLevel hF ha.1 hij hm hc hbelow
    obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ :=
      PairArea.exists_band_roots hF ha.1 hij hm hs.1.1 hs.1.2
    refine ⟨u, w, hu, hup, hpw, ?_, ?_, ?_⟩
    · exact hueq.trans hv.symm
    · exact hweq.trans hv.symm
    · unfold value
      rw [hv]
      exact hs.2
  · have hm' := le_of_not_gt hm
    have hs := HighPremiumMeasureValue.activeLevel_spec hF ha.1 hi hij hm' hc
    have hv := HighPremiumMeasureValue.value_eq_activeLevel hF ha.1 hi hij hm' hc
    obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ :=
      HighPremiumArea.exists_band_roots hF ha.1 hi hij hm' hs.1.1 hs.1.2
    refine ⟨u, w, hu, hup, hpw, ?_, ?_, ?_⟩
    · exact hueq.trans hv.symm
    · exact hweq.trans hv.symm
    · unfold value
      rw [hv]
      exact hs.2

theorem roots_spec {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    0 < lower F cost i j eta ∧ lower F cost i j eta < PairArea.peak eta i j ∧
      PairArea.peak eta i j < upper F cost i j eta ∧
      PairArea.curve F eta i j (lower F cost i j eta) = value F cost i j eta ∧
      PairArea.curve F eta i j (upper F cost i j eta) = value F cost i j eta ∧
      PairArea.area F eta i j (value F cost i j eta) = 2 * cost := by
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq, harea⟩ := exists_roots hF hc hi hij ha
  have hexl : ∃ x ∈ Ioo 0 (PairArea.peak eta i j), PairArea.curve F eta i j x =
      value F cost i j eta := ⟨u, ⟨hu, hup⟩, hueq⟩
  have hexr : ∃ x ∈ Ioi (PairArea.peak eta i j), PairArea.curve F eta i j x =
      value F cost i j eta := ⟨w, hpw, hweq⟩
  exact ⟨(Function.invFunOn_mem hexl).1, (Function.invFunOn_mem hexl).2,
    Function.invFunOn_mem hexr, Function.invFunOn_eq hexl, Function.invFunOn_eq hexr, harea⟩

theorem peak_continuous (i j : ℝ) : Continuous (fun eta => PairArea.peak eta i j) :=
  continuous_id.div_const _

theorem lower_continuousAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    ContinuousAt (lower F cost i j) eta := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hs := roots_spec hF hc hi hij ha
  have he := active_eventually hF hc.le ha
  have hv : ContinuousAt (value F cost i j) eta := (value_continuous hF hc.le i j).continuousAt
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hz0 : z ≤ 0
    · filter_upwards [he] with b hb
      exact hz0.trans_lt (roots_spec hF hc hi hij hb).1
    · have hzpos := lt_of_not_ge hz0
      have hzp := hz.trans hs.2.1
      have hG := PairArea.curve_strictMonoOn hF ha.1 hij hm
        ⟨hzpos.le, hzp.le⟩ ⟨hs.1.le, hs.2.1.le⟩ hz
      rw [hs.2.2.2.1] at hG
      have hcomp := (PairPremiumDerivative.curve_premium_hasDerivAt F eta i j z).continuousAt.eventually_lt hv hG
      have hp := (peak_continuous i j).continuousAt.eventually (eventually_gt_nhds hzp)
      filter_upwards [he, hcomp, hp] with b hb hGb hpb
      have hsb := roots_spec hF hc hi hij hb
      by_contra hn
      have hmG := (PairArea.curve_strictMonoOn hF hb.1 hij hm).monotoneOn
        ⟨hsb.1.le, hsb.2.1.le⟩ ⟨hzpos.le, hpb.le⟩ (le_of_not_gt hn)
      rw [hsb.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGb
  · intro z hz
    obtain ⟨y, hry, hy⟩ := exists_between (lt_min hz hs.2.1)
    have hyz := (lt_min_iff.mp hy).1
    have hyp := (lt_min_iff.mp hy).2
    have hypos := hs.1.trans hry
    have hG := PairArea.curve_strictMonoOn hF ha.1 hij hm
      ⟨hs.1.le, hs.2.1.le⟩ ⟨hypos.le, hyp.le⟩ hry
    rw [hs.2.2.2.1] at hG
    have hcomp := hv.eventually_lt
      (PairPremiumDerivative.curve_premium_hasDerivAt F eta i j y).continuousAt hG
    have hp := (peak_continuous i j).continuousAt.eventually (eventually_gt_nhds hyp)
    filter_upwards [he, hcomp, hp] with b hb hGb hpb
    have hsb := roots_spec hF hc hi hij hb
    have hby : lower F cost i j b < y := by
      by_contra hn
      have hmG := (PairArea.curve_strictMonoOn hF hb.1 hij hm).monotoneOn
        ⟨hypos.le, hpb.le⟩ ⟨hsb.1.le, hsb.2.1.le⟩ (le_of_not_gt hn)
      rw [hsb.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGb
    exact hby.trans hyz

theorem upper_continuousAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    ContinuousAt (upper F cost i j) eta := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hs := roots_spec hF hc hi hij ha
  have he := active_eventually hF hc.le ha
  have hv : ContinuousAt (value F cost i j) eta := (value_continuous hF hc.le i j).continuousAt
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨y, hy, hyr⟩ := exists_between (max_lt hz hs.2.2.1)
    have hzy := (max_lt_iff.mp hy).1
    have hpy := (max_lt_iff.mp hy).2
    have hG := PairArea.curve_strictAntiOn hF ha.1 hij hm hpy.le hs.2.2.1.le hyr
    rw [hs.2.2.2.2.1] at hG
    have hcomp := hv.eventually_lt
      (PairPremiumDerivative.curve_premium_hasDerivAt F eta i j y).continuousAt hG
    have hp := (peak_continuous i j).continuousAt.eventually (eventually_lt_nhds hpy)
    filter_upwards [he, hcomp, hp] with b hb hGb hpb
    have hsb := roots_spec hF hc hi hij hb
    have hyb : y < upper F cost i j b := by
      by_contra hn
      have hmG := (PairArea.curve_strictAntiOn hF hb.1 hij hm).antitoneOn
        hsb.2.2.1.le hpb.le (le_of_not_gt hn)
      rw [hsb.2.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGb
    exact hzy.trans hyb
  · intro z hz
    have hpz := hs.2.2.1.trans hz
    have hG := PairArea.curve_strictAntiOn hF ha.1 hij hm hs.2.2.1.le hpz.le hz
    rw [hs.2.2.2.2.1] at hG
    have hcomp := (PairPremiumDerivative.curve_premium_hasDerivAt F eta i j z).continuousAt.eventually_lt hv hG
    have hp := (peak_continuous i j).continuousAt.eventually (eventually_lt_nhds hpz)
    filter_upwards [he, hcomp, hp] with b hb hGb hpb
    have hsb := roots_spec hF hc hi hij hb
    by_contra hn
    have hmG := (PairArea.curve_strictAntiOn hF hb.1 hij hm).antitoneOn
      hpb.le hsb.2.2.1.le (le_of_not_gt hn)
    rw [hsb.2.2.2.2.1] at hmG
    exact not_lt_of_ge hmG hGb

private theorem hasDerivAt_sub_mul_continuous {L : ℝ → ℝ} {b : ℝ} (hc : ContinuousAt L b) :
    HasDerivAt (fun t => (t - b) * L t) (L b) b := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  have htb : t - b ≠ 0 := sub_ne_zero.mpr ht
  simp only [sub_self, zero_mul, sub_zero]
  field_simp

theorem hasDerivAt_of_continuous_supportingSlope {f L : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousAt L b) (hs : ∀ᶠ t in 𝓝 b, Premium.IsSupportingSlope f t (L t)) :
    HasDerivAt f (L b) b := by
  have hsb := hs.self_of_nhds
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hc.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htb
      rw [slope_def_field]
      apply (le_div_iff_of_neg (sub_neg.mpr htb)).2
      have h := ht b
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with t htb
      rw [slope_def_field]
      apply (div_le_iff_of_neg (sub_neg.mpr htb)).2
      have h := hsb t
      linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t hbt
      rw [slope_def_field]
      apply (le_div_iff₀ (sub_pos.mpr hbt)).2
      have h := hsb t
      linarith
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hbt
      rw [slope_def_field]
      apply (div_le_iff₀ (sub_pos.mpr hbt)).2
      have h := ht b
      nlinarith

private theorem moving_integral_continuousAt {f lower upper : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hl : 0 < lower b) (hlu : lower b ≤ upper b)
    (hcl : ContinuousAt lower b) (hcu : ContinuousAt upper b) :
    ContinuousAt (fun t => ∫ x in lower t..upper t, f x) b := by
  have hp : 0 < upper b := hl.trans_le hlu
  have hi : IntervalIntegrable f volume (lower b) (upper b) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact hc.mono (fun _ hx => hl.trans_le hx.1)
  have hca := hc.continuousAt (isOpen_Ioi.mem_nhds hl)
  have hcb := hc.continuousAt (isOpen_Ioi.mem_nhds hp)
  have hma : StronglyMeasurableAtFilter f (𝓝 (lower b)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ hl
  have hmb : StronglyMeasurableAtFilter f (𝓝 (upper b)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ hp
  have hci : ContinuousAt (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (lower b, upper b) :=
    (intervalIntegral.integral_hasFDerivAt hi hma hmb hca hcb).continuousAt
  exact hci.comp₂ hcl hcu

theorem bandSlope_continuousAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    ContinuousAt (fun b => PairPremiumDerivative.bandSlope F i j
      (lower F cost i j b) (upper F cost i j b)) eta := by
  have hs := roots_spec hF hc hi hij ha
  have hlu := hs.2.1.trans hs.2.2.1
  have hl := lower_continuousAt hF hc hi hij ha
  have hu := upper_continuousAt hF hc hi hij ha
  have hA := moving_integral_continuousAt (PairPremiumDerivative.slopeDensity_continuousOn hF i j)
    hs.1 hlu.le hl hu
  have hJ := moving_integral_continuousAt (PairPremiumDerivative.reciprocalFlux_continuousOn hF)
    hs.1 hlu.le hl hu
  exact hA.div hJ (CycleNumerator.duration_pos hF hs.1 hlu).ne'

/-- Differentiability of the actual measure value is deduced from its
continuous, actual optimal-band supporting slopes. -/
theorem value_hasDerivAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    HasDerivAt (value F cost i j) (PairPremiumDerivative.bandSlope F i j
      (lower F cost i j eta) (upper F cost i j eta)) eta := by
  apply hasDerivAt_of_continuous_supportingSlope (bandSlope_continuousAt hF hc hi hij ha)
  filter_upwards [active_eventually hF hc.le ha] with b hb
  have hs := roots_spec hF hc hi hij hb
  exact PairPremiumDerivative.bandSlope_supports_value hF hb.1 hij (by linarith) hc.le
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2

private theorem root_hasDerivAt_of_continuous {F i j b dg : ℝ} {root level : ℝ → ℝ}
    (hF : 1 < F) (hx : 0 < root b) (hr : ContinuousAt root b)
    (hg : HasDerivAt level dg b)
    (heq : ∀ᶠ t in 𝓝 b, PairArea.curve F t i j (root t) = level t)
    (hsimple : PairPremiumDerivative.stateSlope F b i j (root b) ≠ 0) :
    HasDerivAt root
      ((dg - PairPremiumDerivative.leverageCurve F i j (root b)) /
        PairPremiumDerivative.stateSlope F b i j (root b)) b := by
  have hL := (PairPremiumDerivative.leverageCurve_continuous hF i j).continuousAt.comp hr
  have hprod := hasDerivAt_sub_mul_continuous hL
  apply HasDerivAt.of_comp_left hr (PairArea.curve_hasDerivAt hF hx b i j) (hg.sub hprod) hsimple
  filter_upwards [heq] with t ht
  have h := PairPremiumDerivative.curve_affine F t b i j (root t)
  change PairArea.curve F b i j (root t) = level t -
    (t - b) * PairPremiumDerivative.leverageCurve F i j (root t)
  linarith

theorem lower_hasDerivAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    HasDerivAt (lower F cost i j)
      ((PairPremiumDerivative.bandSlope F i j (lower F cost i j eta) (upper F cost i j eta) -
        PairPremiumDerivative.leverageCurve F i j (lower F cost i j eta)) /
        PairPremiumDerivative.stateSlope F eta i j (lower F cost i j eta)) eta := by
  have hs := roots_spec hF hc hi hij ha
  apply root_hasDerivAt_of_continuous hF hs.1 (lower_continuousAt hF hc hi hij ha)
    (value_hasDerivAt hF hc hi hij ha) _
    (PairPremiumDerivative.stateSlope_pos hF hij (by linarith) hs.1 hs.2.1).ne'
  filter_upwards [active_eventually hF hc.le ha] with b hb
  exact (roots_spec hF hc hi hij hb).2.2.2.1

theorem upper_hasDerivAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    HasDerivAt (upper F cost i j)
      ((PairPremiumDerivative.bandSlope F i j (lower F cost i j eta) (upper F cost i j eta) -
        PairPremiumDerivative.leverageCurve F i j (upper F cost i j eta)) /
        PairPremiumDerivative.stateSlope F eta i j (upper F cost i j eta)) eta := by
  have hs := roots_spec hF hc hi hij ha
  have hw := hs.1.trans (hs.2.1.trans hs.2.2.1)
  apply root_hasDerivAt_of_continuous hF hw (upper_continuousAt hF hc hi hij ha)
    (value_hasDerivAt hF hc hi hij ha) _
    (PairPremiumDerivative.stateSlope_neg hF hij (by linarith) hw hs.2.2.1).ne
  filter_upwards [active_eventually hF hc.le ha] with b hb
  exact (roots_spec hF hc hi hij hb).2.2.2.2.1

/-- The previous module's local endpoint assumptions are discharged by the
canonical actual roots, including at the midpoint premium. -/
theorem value_second_hasDerivAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    HasDerivAt (deriv (value F cost i j))
      (PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta)) eta ∧
      0 < PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta) := by
  apply PairPremiumDerivative.value_second_hasDerivAt_of_moving_roots hF hij (by linarith)
    (lower := lower F cost i j) (upper := upper F cost i j) (level := value F cost i j)
  · filter_upwards [active_eventually hF hc.le ha] with b hb
    exact ⟨(lower_hasDerivAt hF hc hi hij hb).differentiableAt,
      (upper_hasDerivAt hF hc hi hij hb).differentiableAt⟩
  · filter_upwards [active_eventually hF hc.le ha] with b hb
    exact ⟨hb.1, roots_spec hF hc hi hij hb⟩

theorem active_of_low_premium {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hbelow : cost < PairCost.gammaCost F eta i j) : Active F cost i j eta := by
  refine ⟨heta, ?_⟩
  rw [PairCost.max_meanReward_eq_left hij hm]
  unfold value
  rw [ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc hbelow]
  exact (PairAreaDerivative.activeLevel_spec hF heta hij hm hc hbelow).1.1

theorem active_of_high_premium {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) :
    Active F cost i j eta :=
  ⟨heta, HighPremiumMeasureValue.bestHolding_lt_value hF heta hi hij hm hc⟩

theorem value_second_hasDerivAt_low_premium {F cost i j eta : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : eta < (i + j) / 2) (hbelow : cost < PairCost.gammaCost F eta i j) :
    HasDerivAt (deriv (value F cost i j))
      (PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta)) eta ∧
      0 < PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta) :=
  value_second_hasDerivAt hF hc hi hij (active_of_low_premium hF hc heta hij hm hbelow)

theorem value_second_hasDerivAt_high_premium {F cost i j eta : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) :
    HasDerivAt (deriv (value F cost i j))
      (PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta)) eta ∧
      0 < PairPremiumDerivative.curvature F eta i j (lower F cost i j eta) (upper F cost i j eta) :=
  value_second_hasDerivAt hF hc hi hij (active_of_high_premium hF hc heta hi hij hm)

/-- The premium derivative equals the mass-weighted leverage of the actual
canonical optimal occupation vector, not merely an abstract envelope slope. -/
theorem value_deriv_eq_meanLeverage {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    deriv (value F cost i j) eta =
      BalancedPremium.meanLeverage (PairBandValue.policy hF (roots_spec hF hc hi hij ha).1
        ((roots_spec hF hc hi hij ha).2.1.trans (roots_spec hF hc hi hij ha).2.2.1))
        (PairBandValue.levels i j) := by
  rw [PairPremiumDerivative.meanLeverage_eq_bandSlope]
  exact (value_hasDerivAt hF hc hi hij ha).deriv

theorem curvature_continuousAt {F cost i j eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j eta) :
    ContinuousAt (fun b => PairPremiumDerivative.curvature F b i j
      (lower F cost i j b) (upper F cost i j b)) eta := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hs := roots_spec hF hc hi hij ha
  have hlu := hs.2.1.trans hs.2.2.1
  have hw := hs.1.trans hlu
  have hl := lower_continuousAt hF hc hi hij ha
  have hu := upper_continuousAt hF hc hi hij ha
  have hL := bandSlope_continuousAt hF hc hi hij ha
  have hLl := (PairPremiumDerivative.leverageCurve_continuous hF i j).continuousAt.comp hl
  have hLu := (PairPremiumDerivative.leverageCurve_continuous hF i j).continuousAt.comp hu
  have hql := (GreenPoisson.flux_hasDerivAt hF hs.1).continuousAt.comp hl
  have hqu := (GreenPoisson.flux_hasDerivAt hF hw).continuousAt.comp hu
  have hdl : ContinuousAt (fun b => PairPremiumDerivative.stateSlope F b i j
      (lower F cost i j b)) eta :=
    (((GammaMeasure.density_continuous hF).continuousAt.comp hl).mul_const (j - i)).mul
      (continuousAt_id.sub (continuousAt_const.mul hl))
  have hdu : ContinuousAt (fun b => PairPremiumDerivative.stateSlope F b i j
      (upper F cost i j b)) eta :=
    (((GammaMeasure.density_continuous hF).continuousAt.comp hu).mul_const (j - i)).mul
      (continuousAt_id.sub (continuousAt_const.mul hu))
  have hJ := (PairPremiumDerivative.duration_moving_hasDerivAt hF hs.1 hlu.le
    (lower_hasDerivAt hF hc hi hij ha) (upper_hasDerivAt hF hc hi hij ha)).continuousAt
  exact ((((hL.sub hLl).pow 2).div (hql.mul hdl)
    (mul_ne_zero (GreenPoisson.flux_pos hF hs.1).ne'
      (PairPremiumDerivative.stateSlope_pos hF hij hm hs.1 hs.2.1).ne')).sub
    (((hLu.sub hL).pow 2).div (hqu.mul hdu)
      (mul_ne_zero (GreenPoisson.flux_pos hF hw).ne'
        (PairPremiumDerivative.stateSlope_neg hF hij hm hw hs.2.2.1).ne))).div hJ
    (CycleNumerator.duration_pos hF hs.1 hlu).ne'

/-- Every compact set contained in the actual active premium region has a
finite uniform bound on the actual value's second derivative. -/
theorem curvature_bound_on_compact {F cost i j : ℝ} {K : Set ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hK : IsCompact K) (ha : ∀ eta ∈ K, Active F cost i j eta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eta ∈ K,
      0 < deriv (deriv (value F cost i j)) eta ∧ deriv (deriv (value F cost i j)) eta ≤ C := by
  have hcont : ContinuousOn (fun eta => PairPremiumDerivative.curvature F eta i j
      (lower F cost i j eta) (upper F cost i j eta)) K :=
    fun eta hη => (curvature_continuousAt hF hc hi hij (ha eta hη)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro eta hη
  have h := value_second_hasDerivAt hF hc hi hij (ha eta hη)
  rw [h.1.deriv]
  exact ⟨h.2, (hM ⟨eta, hη, rfl⟩).trans (le_max_right _ _)⟩

theorem physical_value_hasDerivAt {F theta kappa cost b i j : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F (kappa * cost / theta) i j (b / theta)) :
    HasDerivAt (PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost)
      (PairPremiumDerivative.bandSlope F i j
        (lower F (kappa * cost / theta) i j (b / theta))
        (upper F (kappa * cost / theta) i j (b / theta))) b :=
  PairPremiumDerivative.physical_value_hasDerivAt_of_normalized hF hθ hκ hc.le
    (value_hasDerivAt hF (div_pos (mul_pos hκ hc) hθ) hi hij ha)

/-- In physical premium units the second derivative is the normalized
curvature divided by `theta`; the first derivative has no scaling factor. -/
theorem physical_value_second_hasDerivAt {F theta kappa cost b i j : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F (kappa * cost / theta) i j (b / theta)) :
    HasDerivAt (deriv (PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j)
      (fun _ => 0) cost))
      (PairPremiumDerivative.curvature F (b / theta) i j
        (lower F (kappa * cost / theta) i j (b / theta))
        (upper F (kappa * cost / theta) i j (b / theta)) / theta) b ∧
      0 < PairPremiumDerivative.curvature F (b / theta) i j
        (lower F (kappa * cost / theta) i j (b / theta))
        (upper F (kappa * cost / theta) i j (b / theta)) / theta := by
  have hnc : 0 < kappa * cost / theta := div_pos (mul_pos hκ hc) hθ
  have hsecond := value_second_hasDerivAt hF hnc hi hij ha
  refine ⟨?_, div_pos hsecond.2 hθ⟩
  have hd := hsecond.1.comp b ((hasDerivAt_id b).div_const theta)
  have hd' : HasDerivAt (fun x => deriv (value F (kappa * cost / theta) i j) (x / theta))
      (PairPremiumDerivative.curvature F (b / theta) i j
        (lower F (kappa * cost / theta) i j (b / theta))
        (upper F (kappa * cost / theta) i j (b / theta)) / theta) b := by
    simpa only [Function.comp_def, id_eq, mul_one_div] using hd
  apply hd'.congr_of_eventuallyEq
  have he : ∀ᶠ x in 𝓝 b, Active F (kappa * cost / theta) i j (x / theta) :=
    ((hasDerivAt_id b).div_const theta).continuousAt.eventually (active_eventually hF hnc.le ha)
  filter_upwards [he] with x hx
  rw [(physical_value_hasDerivAt hF hθ hκ hc hi hij hx).deriv,
    (value_hasDerivAt hF hnc hi hij hx).deriv]

end Switching.PairPremiumRegularity
end
