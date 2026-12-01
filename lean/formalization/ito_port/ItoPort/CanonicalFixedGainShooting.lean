import ItoPort.CanonicalTangentEquation
import ItoPort.FourThresholdShooting

/-!
# Fixed-outer-gain auxiliary shooting for the canonical middle

The outer gain and outer band remain the actual optimal 1--3 pair. Only
the auxiliary level varies. The literal coupling has positive derivative
equal to the gamma--beta duration. Finite endpoint signs therefore enclose
its unique zero without replacing this problem by gain shooting.
-/
noncomputable section
namespace ItoPort.CanonicalFixedGainShooting
open Switching CompatibleAreas Set Filter MeasureTheory
open scoped Topology

def gain (F eta cost : ℝ) : ℝ := PairPremiumRegularity.value F cost 1 3 eta
def a (F eta cost : ℝ) : ℝ := PairPremiumRegularity.lower F cost 1 3 eta
def b (F eta cost : ℝ) : ℝ := PairPremiumRegularity.upper F cost 1 3 eta
def gamma (F eta _cost k : ℝ) : ℝ :=
  CertifiedNNTransition.lowerAtLevel F eta 2 3 (PairCost.meanReward eta 2 + k)
def zeta (F eta _cost k : ℝ) : ℝ :=
  CertifiedNNTransition.upperAtLevel F eta 2 3 (PairCost.meanReward eta 2 + k)
def u (F eta cost k : ℝ) : ℝ :=
  CertifiedNNTransition.lowerAtLevel F eta 1 2 (gain F eta cost - k)
def beta (F eta cost k : ℝ) : ℝ :=
  CertifiedNNTransition.upperAtLevel F eta 1 2 (gain F eta cost - k)
def Ordered (F eta cost k : ℝ) : Prop :=
  RootOrder F eta (gain F eta cost) k (gamma F eta cost k) (a F eta cost)
    (u F eta cost k) (zeta F eta cost k) (b F eta cost) (beta F eta cost k)
def Q (F eta cost k : ℝ) : ℝ :=
  coupling F eta (gain F eta cost) k (gamma F eta cost k) (a F eta cost) (beta F eta cost k)

theorem Q_hasDerivAt {F eta cost k : ℝ} (h : Ordered F eta cost k) :
    HasDerivAt (Q F eta cost)
      (CycleNumerator.duration F (gamma F eta cost k) (beta F eta cost k)) k := by
  obtain ⟨C⟩ := ContactRootChart.exists_chart_of_rootOrder h
  have hd := C.Q_aux_hasDerivAt h
  have hp : Tendsto (fun v : ℝ => (eta, gain F eta cost, v))
      (𝓝 k) (𝓝 (eta, gain F eta cost, k)) := by
    exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt.tendsto
  have he : Q F eta cost =ᶠ[𝓝 k]
      (fun v => C.Q (eta, gain F eta cost, v)) := by
    filter_upwards [hp.eventually C.eventually_order] with v hv
    have hg : gamma F eta cost v = C.gammaRoot (eta, gain F eta cost, v) := by
      apply CertifiedNNTransition.lowerAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.gamma_pos hv.gamma_lt_peak
      have hh := hv.gamma_root
      unfold middleIncrement at hh
      linarith
    have ha : a F eta cost = C.aRoot (eta, gain F eta cost, v) := by
      have hleft : CertifiedNNTransition.lowerAtLevel F eta 1 3 (gain F eta cost) = a F eta cost :=
        CertifiedNNTransition.lowerAtLevel_eq_of_root h.parameter h.premium
          (by norm_num) (by norm_num) h.a_pos (CompatibleBiasStrip.outer_peaks h).1 h.a_root
      exact hleft.symm.trans (CertifiedNNTransition.lowerAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.a_pos (CompatibleBiasStrip.outer_peaks hv).1 hv.a_root)
    have hb : beta F eta cost v = C.betaRoot (eta, gain F eta cost, v) :=
      CertifiedNNTransition.upperAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.peak_lt_beta hv.beta_root
    simp only [Q, ContactRootChart.Chart.Q, hg, ha, hb]
  exact hd.congr_of_eventuallyEq he

theorem Q_strictMonoOn {F eta cost kL kU : ℝ}
    (ho : ∀ k ∈ Icc kL kU, Ordered F eta cost k) :
    StrictMonoOn (Q F eta cost) (Icc kL kU) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun k hk => (Q_hasDerivAt (ho k hk)).continuousAt.continuousWithinAt)
  intro k hk
  rw [interior_Icc] at hk
  have h := ho k ⟨hk.1.le, hk.2.le⟩
  rw [(Q_hasDerivAt h).deriv]
  exact CycleNumerator.duration_pos h.parameter h.gamma_pos h.gamma_lt_beta

theorem exists_unique_auxiliary {F eta cost kL kU : ℝ} (hkLU : kL < kU)
    (ho : ∀ k ∈ Icc kL kU, Ordered F eta cost k)
    (hleft : Q F eta cost kL < cost) (hright : cost < Q F eta cost kU) :
    ∃! k, k ∈ Ioo kL kU ∧ Q F eta cost k = cost := by
  have hm := Q_strictMonoOn ho
  have hcont : ContinuousOn (Q F eta cost) (Icc kL kU) := fun k hk =>
    (Q_hasDerivAt (ho k hk)).continuousAt.continuousWithinAt
  obtain ⟨k, hk, he⟩ := intermediate_value_Icc hkLU.le hcont ⟨hleft.le, hright.le⟩
  have hLk : kL < k := lt_of_le_of_ne hk.1 (by
    intro heq
    exact hleft.ne (by simpa only [← heq] using he))
  have hkU : k < kU := lt_of_le_of_ne hk.2 (by
    intro heq
    exact hright.ne' (by simpa only [heq] using he))
  refine ⟨k, ⟨⟨hLk, hkU⟩, he⟩, ?_⟩
  intro k' hk'
  exact hm.injOn ⟨hk'.1.1.le, hk'.1.2.le⟩ hk (hk'.2.trans he.symm)

/-- A positive common-tangent zero cannot belong to the horizontal entrance
case of the actual least envelope. This excludes that branch analytically. -/
theorem canonical_gamma_pos_of_height_zero
    {F eta cost r i j k : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (P : CanonicalContactRoots.Parameters F eta (PairPremiumRegularity.value F cost r j eta)
      r i j W.tie)
    (hk : k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta)
      r i j W.tie) (hz : CanonicalTangentEquation.equation P k = 0) : 0 < W.gamma := by
  by_contra hn
  have hzero : W.gamma = 0 := le_antisymm (le_of_not_gt hn) W.gamma_nonneg
  have hkpos : 0 < k := (le_max_left _ _).trans_lt hk.1
  obtain ⟨hgp, hgl, hge⟩ := CanonicalContactRoots.gamma_spec P hk
  obtain ⟨hbr, hbe⟩ := CanonicalContactRoots.beta_spec P hk
  have hbp : 0 < CanonicalContactRoots.beta P k := (CanonicalContactRoots.rightEnd_pos P).trans hbr
  have hgb : CanonicalContactRoots.gamma P k < W.beta :=
    (hgl.trans_le (min_le_left _ _)).trans ((le_max_left _ _).trans_lt W.beta_gt)
  have hshape := W.geometry.shape hF hc hr hri hij hactive
  have hcont := CanonicalScaleShape.scaled_continuous (i := i) hF hc hr (hri.trans hij) hactive
  have hconc := (CanonicalScaleShape.scaled_right_strictConcave hF W.geometry hshape hcont).concaveOn
  have hRp : 0 < max W.tie (PairArea.peak eta r i) :=
    W.tie_pos.trans_le (le_max_left _ _)
  have hEb : CanonicalScaleShape.rightEnd F eta r i W.tie ≤
      ContactArea.E F (CanonicalContactRoots.beta P k) :=
    (CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn hRp hbp hbr.le
  have hEW : CanonicalScaleShape.rightEnd F eta r i W.tie ≤ ContactArea.E F W.beta :=
    (CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn hRp W.beta_pos W.beta_gt.le
  have hd := CanonicalScaleShape.scaled_hasDerivAt_of_gt hF W.geometry W.tie_pos
    (CIRScaleCoordinate.E_strictMonoOn hF W.tie_pos hbp ((le_max_left _ _).trans_lt hbr))
  have hds : CanonicalObstacleShape.rightSlope F eta (PairPremiumRegularity.value F cost r j eta)
      r i (CanonicalContactRoots.beta P k) = -k := by
    rw [CanonicalObstacleShape.rightSlope, hbe]
    ring
  simp only [CIRScaleCoordinate.inverse_E hF hbp, hds] at hd
  have ht := ConcaveTailMajorant.le_tangent hconc hEb hd.differentiableAt hEW
  rw [ConcaveTailMajorant.tangent, hd.deriv] at ht
  have hE := CIRScaleCoordinate.E_strictMonoOn hF hgp W.beta_pos hgb
  have hleft := CanonicalEntranceCriterion.lt_limit_of_strictAntiOn
    (CanonicalEntranceCriterion.transformed_left_strictAnti hF hc hr hri hij hactive W.geometry)
    (CanonicalEntranceCriterion.transformed_tendsto_entrance hF hc hr (hri.trans hij) hactive)
    ⟨hgp, hgl⟩
  have hheight := CanonicalEntranceCriterion.height_test_of_gamma_zero W hc hr hri hij hactive hgap hzero
  change CanonicalEntranceCriterion.obstacleEntrance F eta cost r i j ≤
    CanonicalObstacleShape.transformed F eta cost r i j W.beta at hheight
  unfold CanonicalTangentEquation.equation CanonicalTangentEquation.height at hz
  simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hgp,
    CIRScaleCoordinate.inverse_E hF hbp] at hz
  simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hbp,
    CIRScaleCoordinate.inverse_E hF W.beta_pos] at ht
  nlinarith [mul_pos hkpos (sub_pos.mpr hE)]

/-- Every positive scalar zero identifies the actual canonical parameter and
both contacts; canonical positivity is a conclusion, not an input. -/
theorem height_zero_identifies_canonical
    {F eta cost r i j k : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (P : CanonicalContactRoots.Parameters F eta (PairPremiumRegularity.value F cost r j eta)
      r i j W.tie)
    (hk : k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta)
      r i j W.tie) (hz : CanonicalTangentEquation.equation P k = 0) :
    0 < W.gamma ∧ k = W.k ∧ CanonicalContactRoots.gamma P k = W.gamma ∧
      CanonicalContactRoots.beta P k = W.beta := by
  have hg := canonical_gamma_pos_of_height_zero W hc hr hri hij hactive hgap P hk hz
  have he := (CanonicalTangentEquation.specification_unique_zero W P hg).2.2 k hk |>.mp hz
  exact ⟨hg, he, he ▸ CanonicalTangentEquation.specification_gamma W P hg,
    he ▸ CanonicalTangentEquation.specification_beta W P hg⟩

/-- On the middle interval, the literal compatible primitive differs from
the particular-minus-scale primitive by a constant. -/
theorem middle_endpoint_identity {F eta g k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) :
    CompatibleBias.middle F eta g k gamma a beta beta -
      CompatibleBias.middle F eta g k gamma a beta gamma =
    CanonicalObstacleShape.particular F eta g 2 beta -
      CanonicalObstacleShape.particular F eta g 2 gamma -
        k * (ContactArea.E F beta - ContactArea.E F gamma) := by
  let f := fun x => CompatibleBias.middle F eta g k gamma a beta x -
    CanonicalObstacleShape.particular F eta g 2 x + k * ContactArea.E F x
  have hd (x : ℝ) (hx : x ∈ Icc gamma beta) : HasDerivAt f 0 x := by
    have hxp := h.gamma_pos.trans_le hx.1
    have ht := CIRRatio.gamma_cumulative_div_flux h.parameter hxp
    change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
    convert! (((CompatibleBias.middle_C1 h).differentiable one_ne_zero x).hasDerivAt.sub
      (CanonicalObstacleShape.particular_hasDerivAt h.parameter hxp eta g 2)).add
      ((ContactArea.E_hasDerivAt h.parameter hxp).const_mul k) using 1
    rw [CompatibleBiasStrip.middle_deriv_closed h hx, CompatibleBias.middleSlope,
      ActivePairBias.entranceSlope, ← ht]
    simp only [div_eq_mul_inv]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by simpa only [uIcc_of_le h.gamma_lt_beta.le] using hx))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume gamma beta)
  rw [intervalIntegral.integral_zero] at hi
  dsimp only [f] at hi
  linarith

theorem height_eq_Q_sub_cost {F eta cost k : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3)
    (h : Ordered F eta cost k) :
    CanonicalTangentEquation.height hF eta cost 1 2 3
      (gamma F eta cost k) (beta F eta cost k) k = Q F eta cost k - cost := by
  have hgt : gamma F eta cost k < W.tie := h.gamma_lt_a.trans W.geometry.tie_mem.1
  have htb : W.tie < beta F eta cost k := W.geometry.tie_mem.2.trans h.b_lt_beta
  rw [CanonicalTangentEquation.height_eq_transformed hF eta cost 1 2 3 k h.gamma_pos h.beta_pos,
    W.geometry.left_eq _ hgt.le, W.geometry.right_eq _ htb.le]
  have hm := middle_endpoint_identity h
  rw [CompatibleBias.middle_beta] at hm
  have hmg := CompatibleBiasStrip.d3_gamma h
  unfold CompatibleBiasStrip.d3 at hmg
  have hlow : CanonicalObstacleShape.lower F eta cost 1 3 (beta F eta cost k) =
      CompatibleBias.lower F eta (gain F eta cost) k (gamma F eta cost k)
        (a F eta cost) (beta F eta cost k) (beta F eta cost k) + Q F eta cost k - cost := by
    unfold CanonicalObstacleShape.lower CompatibleBias.lower ActivePairBias.lowerBias
    change -cost + _ = (-Q F eta cost k + _) + Q F eta cost k - cost
    dsimp only [gain, a]
    ring
  rw [hlow]
  change _ - cost - _ - (CompatibleBias.upper F eta (gain F eta cost) (b F eta cost)
    (gamma F eta cost k) - cost - _) + _ = _
  dsimp only [gain] at hm hmg ⊢
  linarith

theorem auxiliary_pos {F eta cost k : ℝ} (h : Ordered F eta cost k) : 0 < k := by
  have hp := (CompatibleBiasStrip.upper_peaks h).1
  have hh := PairArea.curve_strictMonoOn h.parameter h.premium (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (2 + 3) / 2)
    ⟨le_rfl, (h.gamma_pos.trans hp).le⟩ ⟨h.gamma_pos.le, hp.le⟩ h.gamma_pos
  rw [PairArea.curve_zero] at hh
  have he := h.gamma_root
  unfold middleIncrement at he
  linarith

/-- The finite signed area bound already supplies the left-pair gap needed
for canonical existence; no independent pair-value number is required. -/
theorem pair_gap_neg_of_area12_le {F eta cost k : ℝ} (h : Ordered F eta cost k)
    (hc : 0 < cost)
    (h12 : area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) ≤ 2 * cost) :
    PairPremiumRegularity.value F cost 1 2 eta - gain F eta cost < 0 := by
  have hp := CompatibleBiasStrip.lower_peaks h
  have hB1 : PairCost.meanReward eta 1 < gain F eta cost - k := by
    have hh := PairArea.curve_strictMonoOn h.parameter h.premium (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < (1 + 2) / 2)
      ⟨le_rfl, (h.u_pos.trans hp.1).le⟩ ⟨h.u_pos.le, hp.1.le⟩ h.u_pos
    rwa [PairArea.curve_zero, h.u_root] at hh
  have hB2 : PairCost.meanReward eta 2 < gain F eta cost - k := by
    let P : CanonicalContactRoots.Parameters F eta (gain F eta cost - k) 1 2 3 (a F eta cost) :=
      ⟨h.parameter, h.premium, by norm_num, by norm_num, by norm_num, h.a_pos⟩
    have hh := CanonicalContactRoots.right_curve_above_mean P hp.2.le
    rwa [h.beta_root] at hh
  have hlevel : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 2) < gain F eta cost - k :=
    max_lt hB1 hB2
  have hpeak : gain F eta cost - k < PairArea.curve F eta 1 2 (PairArea.peak eta 1 2) := by
    rw [← h.u_root]
    exact PairArea.curve_strictMonoOn h.parameter h.premium (by norm_num) (by norm_num)
      ⟨h.u_pos.le, hp.1.le⟩ ⟨(h.u_pos.trans hp.1).le, le_rfl⟩ hp.1
  have hv : PairPremiumRegularity.value F cost 1 2 eta ≤ gain F eta cost - k := by
    by_cases ha : PairPremiumRegularity.Active F cost 1 2 eta
    · have hs := PairPremiumRegularity.roots_spec h.parameter hc (by norm_num) (by norm_num) ha
      have hvp : PairPremiumRegularity.value F cost 1 2 eta <
          PairArea.curve F eta 1 2 (PairArea.peak eta 1 2) := by
        rw [← hs.2.2.2.1]
        exact PairArea.curve_strictMonoOn h.parameter h.premium (by norm_num) (by norm_num)
          ⟨hs.1.le, hs.2.1.le⟩ ⟨(hs.1.trans hs.2.1).le, le_rfl⟩ hs.2.1
      have he : PairArea.area F eta 1 2 (gain F eta cost - k) =
          area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) := by
        rw [PairArea.area_eq_bandArea_of_roots h.parameter h.premium (by norm_num) (by norm_num)
          h.u_pos hp.1 hp.2 h.u_root h.beta_root]
        unfold PairArea.bandArea area12
        congr 1
        funext x
        ring
      by_contra hn
      have hh := CertifiedPairBrackets.area_strictAntiOn h.parameter h.premium
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
        ⟨hlevel, hpeak.le⟩ ⟨ha.2, hvp.le⟩ (lt_of_not_ge hn)
      rw [hs.2.2.2.2.2, he] at hh
      exact (not_lt_of_ge h12) hh
    · have hn : PairPremiumRegularity.value F cost 1 2 eta ≤
          max (PairCost.meanReward eta 1) (PairCost.meanReward eta 2) :=
        le_of_not_gt (fun hv => ha ⟨h.premium, hv⟩)
      exact hn.trans hlevel.le
  linarith [auxiliary_pos h]

/-- The solved fixed-gain coupling is the actual canonical shooting zero,
including identification of the two canonical contacts. -/
theorem identifies_canonical {F eta cost k : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3)
    (hc : 0 < cost) (hactive : PairPremiumRegularity.Active F cost 1 3 eta)
    (h : Ordered F eta cost k) (hQ : Q F eta cost k = cost)
    (h12 : area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) ≤ 2 * cost) :
    0 < W.gamma ∧ k = W.k ∧ gamma F eta cost k = W.gamma ∧ beta F eta cost k = W.beta := by
  let P := CanonicalContactRoots.parameters_of_geometry hF hc
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 3) hactive W.geometry
  have hgl : gamma F eta cost k < min W.tie (PairArea.peak eta 2 3) :=
    lt_min (h.gamma_lt_a.trans W.geometry.tie_mem.1) (CompatibleBiasStrip.upper_peaks h).1
  have hbr : max W.tie (PairArea.peak eta 1 2) < beta F eta cost k :=
    max_lt (W.geometry.tie_mem.2.trans h.b_lt_beta) (CompatibleBiasStrip.lower_peaks h).2
  have hk := CanonicalContactRoots.mem_domain_of_roots P h.gamma_pos hgl hbr
    h.gamma_root h.beta_root
  have hg := CanonicalContactRoots.gamma_unique P hk h.gamma_pos hgl h.gamma_root
  have hb := CanonicalContactRoots.beta_unique P hk hbr h.beta_root
  have hz : CanonicalTangentEquation.equation P k = 0 := by
    rw [CanonicalTangentEquation.equation, hg, hb, height_eq_Q_sub_cost W h, hQ, sub_self]
  obtain ⟨hpos, he, hgamma, hbeta⟩ := height_zero_identifies_canonical W hc
    (by norm_num) (by norm_num) (by norm_num) hactive (pair_gap_neg_of_area12_le h hc h12).le P hk hz
  exact ⟨hpos, he, hg.symm.trans hgamma, hb.symm.trans hbeta⟩

end ItoPort.CanonicalFixedGainShooting
end


