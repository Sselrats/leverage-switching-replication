import ItoPort.ContactRootChart
import ItoPort.CanonicalDeletionCriterion
import ItoPort.FrozenFourThresholdControl
import Switching.AdjacentCostDerivative

/-!
# Actual adjacent-branch contact in switching cost

The residual is the actual oriented coupling evaluated at canonical pair
values and canonical branch roots. Its derivative is proved from the actual
pair-cost derivative and moving-root area formula. Scalar sign inequalities
are left explicit for separate rational-kernel certificates; external floating
point or interval-program output is not used as a proof.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CertifiedNNTransition
open Switching CompatibleAreas Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

def pairValue (F eta i j cost : ℝ) : ℝ := PairPremiumRegularity.value F cost i j eta
def auxiliary (F eta cost : ℝ) : ℝ := pairValue F eta 2 3 cost - PairCost.meanReward eta 2
def gain (F eta cost : ℝ) : ℝ := pairValue F eta 1 2 cost + auxiliary F eta cost
def lowerAtLevel (F eta i j g : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioo 0 (PairArea.peak eta i j)) g
def upperAtLevel (F eta i j g : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioi (PairArea.peak eta i j)) g
def gamma (F eta cost : ℝ) : ℝ := lowerAtLevel F eta 2 3 (pairValue F eta 2 3 cost)
def zeta (F eta cost : ℝ) : ℝ := upperAtLevel F eta 2 3 (pairValue F eta 2 3 cost)
def u (F eta cost : ℝ) : ℝ := lowerAtLevel F eta 1 2 (pairValue F eta 1 2 cost)
def beta (F eta cost : ℝ) : ℝ := upperAtLevel F eta 1 2 (pairValue F eta 1 2 cost)
def a (F eta cost : ℝ) : ℝ := lowerAtLevel F eta 1 3 (gain F eta cost)
def b (F eta cost : ℝ) : ℝ := upperAtLevel F eta 1 3 (gain F eta cost)

def Ordered (F eta cost : ℝ) : Prop :=
  RootOrder F eta (gain F eta cost) (auxiliary F eta cost)
    (gamma F eta cost) (a F eta cost) (u F eta cost) (zeta F eta cost)
    (b F eta cost) (beta F eta cost)

def residual (F eta cost : ℝ) : ℝ :=
  coupling F eta (gain F eta cost) (auxiliary F eta cost)
    (gamma F eta cost) (a F eta cost) (beta F eta cost) - cost

def J12 (F eta cost : ℝ) : ℝ := ContactArea.E F (beta F eta cost) - ContactArea.E F (u F eta cost)
def J23 (F eta cost : ℝ) : ℝ := ContactArea.E F (zeta F eta cost) - ContactArea.E F (gamma F eta cost)
def A (F eta cost : ℝ) : ℝ := ContactArea.E F (beta F eta cost) - ContactArea.E F (a F eta cost)
def leftGap (F eta cost : ℝ) : ℝ := ContactArea.E F (a F eta cost) - ContactArea.E F (gamma F eta cost)

/-- Clearing the two positive duration denominators gives a directly
checkable expression in the actual scale primitive. -/
def slopeNumerator (F eta cost : ℝ) : ℝ :=
  2 * A F eta cost * J23 F eta cost - 2 * leftGap F eta cost * J12 F eta cost -
    J12 F eta cost * J23 F eta cost

theorem lowerAtLevel_eq_of_root {F eta i j g x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i+j)/2)
    (hx : 0 < x) (hxp : x < PairArea.peak eta i j) (he : PairArea.curve F eta i j x = g) :
    lowerAtLevel F eta i j g = x := by
  rw [lowerAtLevel, ← he]
  exact ((PairArea.curve_strictMonoOn hF heta hij hm).mono Ioo_subset_Icc_self).injOn.leftInvOn_invFunOn
    ⟨hx, hxp⟩

theorem upperAtLevel_eq_of_root {F eta i j g x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i+j)/2)
    (hxp : PairArea.peak eta i j < x) (he : PairArea.curve F eta i j x = g) :
    upperAtLevel F eta i j g = x := by
  rw [upperAtLevel, ← he]
  exact ((PairArea.curve_strictAntiOn hF heta hij hm).mono Ioi_subset_Ici_self).injOn.leftInvOn_invFunOn hxp

theorem pairValue_hasDerivAt {F eta cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) :
    HasDerivAt (pairValue F eta i j)
      (-2 / CycleNumerator.duration F (PairPremiumRegularity.lower F cost i j eta)
        (PairPremiumRegularity.upper F cost i j eta)) cost :=
  AdjacentCostDerivative.pair_value_hasDerivAt
    (CanonicalDeletionCriterion.canonicalBand hF hc hi hij ha) hi

theorem durations_pos {F eta cost : ℝ} (h : Ordered F eta cost) :
    0 < J12 F eta cost ∧ 0 < J23 F eta cost ∧ 0 < A F eta cost := by
  unfold J12 J23 A
  rw [ContactArea.E_sub_eq_duration h.parameter h.u_pos h.beta_pos,
    ContactArea.E_sub_eq_duration h.parameter h.gamma_pos h.zeta_pos,
    ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
  exact ⟨CycleNumerator.duration_pos h.parameter h.u_pos h.u_lt_beta,
    CycleNumerator.duration_pos h.parameter h.gamma_pos h.gamma_lt_zeta,
    CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta⟩

/-- Actual cost differentiation, with no derivative or root-regularity
premise: the local root chart is constructed and identified by unimodality. -/
theorem residual_hasDerivAt {F eta cost : ℝ}
    (hc : 0 < cost) (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost) :
    HasDerivAt (residual F eta)
      (slopeNumerator F eta cost / (J12 F eta cost * J23 F eta cost)) cost := by
  have hd12 : HasDerivAt (pairValue F eta 1 2) (-2 / J12 F eta cost) cost := by
    have hd := pairValue_hasDerivAt h.parameter hc (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) < 2) h12
    change HasDerivAt (pairValue F eta 1 2)
      (-2 / CycleNumerator.duration F (u F eta cost) (beta F eta cost)) cost at hd
    simpa only [J12, ContactArea.E_sub_eq_duration h.parameter h.u_pos h.beta_pos] using hd
  have hd23 : HasDerivAt (pairValue F eta 2 3) (-2 / J23 F eta cost) cost := by
    have hd := pairValue_hasDerivAt h.parameter hc (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) < 3) h23
    change HasDerivAt (pairValue F eta 2 3)
      (-2 / CycleNumerator.duration F (gamma F eta cost) (zeta F eta cost)) cost at hd
    simpa only [J23, ContactArea.E_sub_eq_duration h.parameter h.gamma_pos h.zeta_pos] using hd
  have hk : HasDerivAt (auxiliary F eta) (-2 / J23 F eta cost) cost :=
    hd23.sub_const _
  have hg : HasDerivAt (gain F eta) (-2 / J12 F eta cost + -2 / J23 F eta cost) cost :=
    hd12.add hk
  obtain ⟨C⟩ := ContactRootChart.exists_chart_of_rootOrder h
  let p : ℝ → ContactRootChart.Parameters := fun t => (eta, gain F eta t, auxiliary F eta t)
  have hp : DifferentiableAt ℝ p cost :=
    (differentiableAt_const eta).prodMk (hg.differentiableAt.prodMk hk.differentiableAt)
  have hγ := (C.gamma_smooth.differentiableAt (by simp)).comp cost hp
  have ha := (C.a_smooth.differentiableAt (by simp)).comp cost hp
  have hβ := (C.beta_smooth.differentiableAt (by simp)).comp cost hp
  have hq := ContactArea.coupling_hasDerivAt_of_roots
    (gamma := fun t => C.gammaRoot (p t)) (a := fun t => C.aRoot (p t))
    (beta := fun t => C.betaRoot (p t)) h.parameter
    (by simpa only [p, C.gamma_self] using h.gamma_pos)
    (by simpa only [p, C.a_self] using h.a_pos)
    (by simpa only [p, C.beta_self] using h.beta_pos)
    (hasDerivAt_const cost eta) hg hk hγ.hasDerivAt ha.hasDerivAt hβ.hasDerivAt
    (by simpa only [p, C.a_self] using h.a_root)
    (by simpa only [p, C.beta_self] using h.beta_root)
    (by simpa only [p, C.gamma_self] using h.gamma_root)
  have hd := hq.sub (hasDerivAt_id cost)
  have he : residual F eta =ᶠ[𝓝 cost] (fun t => coupling F eta (gain F eta t)
      (auxiliary F eta t) (C.gammaRoot (p t)) (C.aRoot (p t)) (C.betaRoot (p t)) - t) := by
    filter_upwards [hp.continuousAt.tendsto.eventually C.eventually_order] with t ht
    have hγeq : gamma F eta t = C.gammaRoot (p t) := by
      apply lowerAtLevel_eq_of_root ht.parameter ht.premium (by norm_num) (by norm_num)
        ht.gamma_pos ht.gamma_lt_peak
      have he := ht.gamma_root
      change PairArea.curve F eta 2 3 (C.gammaRoot (p t)) - PairCost.meanReward eta 2 =
        pairValue F eta 2 3 t - PairCost.meanReward eta 2 at he
      linarith
    have haeq : a F eta t = C.aRoot (p t) :=
      lowerAtLevel_eq_of_root ht.parameter ht.premium (by norm_num) (by norm_num)
        ht.a_pos (CompatibleBiasStrip.outer_peaks ht).1 ht.a_root
    have hβeq : beta F eta t = C.betaRoot (p t) := by
      apply upperAtLevel_eq_of_root ht.parameter ht.premium (by norm_num) (by norm_num)
        ht.peak_lt_beta
      have he := ht.beta_root
      change PairArea.curve F eta 1 2 (C.betaRoot (p t)) =
        (pairValue F eta 1 2 t + auxiliary F eta t) - auxiliary F eta t at he
      linarith
    simp only [residual, hγeq, haeq, hβeq]
  convert hd.congr_of_eventuallyEq he using 1
  simp only [p, C.a_self, C.beta_self, C.gamma_self, mul_zero, add_zero]
  have hpos := durations_pos h
  unfold slopeNumerator A leftGap
  field_simp [hpos.1.ne', hpos.2.1.ne']
  ring

theorem residual_strictMonoOn {F eta L H : ℝ} (hL : 0 < L)
    (h12 : ∀ c ∈ Icc L H, PairPremiumRegularity.Active F c 1 2 eta)
    (h23 : ∀ c ∈ Icc L H, PairPremiumRegularity.Active F c 2 3 eta)
    (ho : ∀ c ∈ Icc L H, Ordered F eta c)
    (hn : ∀ c ∈ Icc L H, 0 < slopeNumerator F eta c) :
    StrictMonoOn (residual F eta) (Icc L H) := by
  have hd c (hc : c ∈ Icc L H) :=
    residual_hasDerivAt (hL.trans_le hc.1) (h12 c hc) (h23 c hc) (ho c hc)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun c hc => (hd c hc).continuousAt.continuousWithinAt)
  intro c hc
  rw [interior_Icc] at hc
  have hcc : c ∈ Icc L H := ⟨hc.1.le, hc.2.le⟩
  rw [(hd c hcc).deriv]
  exact div_pos (hn c hcc) (mul_pos (durations_pos (ho c hcc)).1
    (durations_pos (ho c hcc)).2.1)

/-- Kernel-checkable endpoint and duration inequalities imply a unique
actual cost contact. The derivative and continuity are conclusions. -/
theorem exists_unique_zero {F eta L H : ℝ} (hL : 0 < L) (hLH : L < H)
    (h12 : ∀ c ∈ Icc L H, PairPremiumRegularity.Active F c 1 2 eta)
    (h23 : ∀ c ∈ Icc L H, PairPremiumRegularity.Active F c 2 3 eta)
    (ho : ∀ c ∈ Icc L H, Ordered F eta c)
    (hn : ∀ c ∈ Icc L H, 0 < slopeNumerator F eta c)
    (hleft : residual F eta L < 0) (hright : 0 < residual F eta H) :
    ∃! c, c ∈ Ioo L H ∧ residual F eta c = 0 := by
  have hm := residual_strictMonoOn hL h12 h23 ho hn
  have hcont : ContinuousOn (residual F eta) (Icc L H) := fun c hc =>
    (residual_hasDerivAt (hL.trans_le hc.1) (h12 c hc) (h23 c hc) (ho c hc)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc hLH.le hcont ⟨hleft.le, hright.le⟩
  have hLc : L < c := lt_of_le_of_ne hc.1 (by
    intro hEq
    exact hleft.ne (by simpa only [← hEq] using he))
  have hcH : c < H := lt_of_le_of_ne hc.2 (by
    intro hEq
    exact hright.ne' (by simpa only [hEq] using he))
  refine ⟨c, ⟨⟨hLc, hcH⟩, he⟩, ?_⟩
  intro d hd
  exact hm.injOn ⟨hd.1.1.le, hd.1.2.le⟩ hc (hd.2.trans he.symm)

theorem residual_pos_right {F eta L H c₀ c : ℝ} (hL : 0 < L)
    (h12 : ∀ d ∈ Icc L H, PairPremiumRegularity.Active F d 1 2 eta)
    (h23 : ∀ d ∈ Icc L H, PairPremiumRegularity.Active F d 2 3 eta)
    (ho : ∀ d ∈ Icc L H, Ordered F eta d)
    (hn : ∀ d ∈ Icc L H, 0 < slopeNumerator F eta d)
    (hc₀ : c₀ ∈ Icc L H) (hzero : residual F eta c₀ = 0)
    (hc : c ∈ Icc L H) (hcc : c₀ < c) : 0 < residual F eta c := by
  simpa only [hzero] using (residual_strictMonoOn hL h12 h23 ho hn) hc₀ hc hcc

theorem area12_eq {F eta cost : ℝ} (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta) (h : Ordered F eta cost) :
    area12 F eta (gain F eta cost) (auxiliary F eta cost) (u F eta cost) (beta F eta cost) =
      2 * cost := by
  have hb := CanonicalDeletionCriterion.canonicalBand h.parameter hc
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2) h12
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < (1+2)/2)
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hh := hb.area_eq
  rw [he] at hh
  convert hh using 1
  unfold area12 PairArea.bandArea gain pairValue
  congr 1
  funext y
  ring

theorem area23_eq {F eta cost : ℝ} (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost) :
    area23 F eta (auxiliary F eta cost) (gamma F eta cost) (zeta F eta cost) = 2 * cost := by
  have hb := CanonicalDeletionCriterion.canonicalBand h.parameter hc
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) < 3) h23
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (2:ℝ) < 3) (by norm_num : (0:ℝ) < (2+3)/2)
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hh := hb.area_eq
  rw [he] at hh
  convert hh using 1
  unfold area23 PairArea.bandArea middleIncrement auxiliary pairValue
  congr 1
  funext y
  ring

/-- Even before solving a successor shooting equation, the frozen four-state
policy has exactly this excess over the adjacent sum. -/
theorem four_gain_sub_eq {F eta cost : ℝ} (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost) :
    BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (FourThresholdOccupation.policy h.parameter (FourThresholdReward.ordered_of_rootOrder h)) eta -
      gain F eta cost = residual F eta cost / A F eta cost := by
  have he := FourThresholdReward.objective_sub_eq h.parameter
    (FourThresholdReward.ordered_of_rootOrder h) eta cost (gain F eta cost) (auxiliary F eta cost)
  rw [area23_eq hc h23 h, sub_self, mul_zero, add_zero] at he
  have hR : OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id eta =
      fun k => GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels k) := by
    funext k y
    unfold OccupationPremium.reward GeneratorIdentity.reward
    simp only [id_eq, sub_zero]
    ring
  simpa only [BalancedPremium.gain, BalancedPremium.occupation, BalancedPremium.switching,
    FourThresholdOccupation.policy, hR, residual, A,
    ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos,
    FourThresholdOccupation.duration] using he

end ItoPort.CertifiedNNTransition
