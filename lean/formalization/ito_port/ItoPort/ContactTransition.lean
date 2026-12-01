import ItoPort.ContactBranches
import Switching.PairPremiumRegularity

/-!
# Local analytic ordering at the compatible contact

The coupling is the actual oriented CIR integral evaluated at constructed
root charts. Its path derivative below is computed from the integral
primitive, with endpoint terms cancelled by the actual root equations.
Strict side ordering follows from a positive first derivative, rather than
being included among the hypotheses. No stochastic optimality is asserted.
-/

noncomputable section
namespace ItoPort.ContactTransition
open Switching CompatibleAreas ContactRootChart Set Filter MeasureTheory
open scoped Topology ContDiff

variable {F eta g k gamma a u zeta b beta : ℝ}

/-- Differentiate the actual coupling along any differentiable gain and
auxiliary paths through the base roots. -/
theorem path_hasDerivAt
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K : ℝ → ℝ} {dg dk : ℝ} (hG : G eta = g) (hK : K eta = k)
    (hdG : HasDerivAt G dg eta) (hdK : HasDerivAt K dk eta) :
    HasDerivAt (fun e => C.Q (e, G e, K e))
      (-(ContactArea.E F beta - ContactArea.E F a) * dg +
        (ContactArea.E F beta - ContactArea.E F gamma) * dk +
        (ContactArea.E F beta - ContactArea.E F a + ContactArea.A F beta +
          ContactArea.A F gamma - 2 * ContactArea.A F a)) eta := by
  have hm : DifferentiableAt ℝ (fun e => (e, G e, K e)) eta :=
    differentiableAt_id.prodMk (hdG.differentiableAt.prodMk hdK.differentiableAt)
  have hg := ((show DifferentiableAt ℝ C.gammaRoot (eta, G eta, K eta) by
    simpa only [hG, hK] using C.gamma_smooth.differentiableAt (by simp)).comp eta hm)
  have ha := ((show DifferentiableAt ℝ C.aRoot (eta, G eta, K eta) by
    simpa only [hG, hK] using C.a_smooth.differentiableAt (by simp)).comp eta hm)
  have hb := ((show DifferentiableAt ℝ C.betaRoot (eta, G eta, K eta) by
    simpa only [hG, hK] using C.beta_smooth.differentiableAt (by simp)).comp eta hm)
  have hd := ContactArea.coupling_hasDerivAt_of_roots
    (e := id) (g := G) (k := K)
    (gamma := fun e => C.gammaRoot (e, G e, K e))
    (a := fun e => C.aRoot (e, G e, K e))
    (beta := fun e => C.betaRoot (e, G e, K e)) h.parameter
    (by simpa [hG, hK, C.gamma_self] using h.gamma_pos)
    (by simpa [hG, hK, C.a_self] using h.a_pos)
    (by simpa [hG, hK, C.beta_self] using h.beta_pos)
    (hasDerivAt_id eta) hdG hdK hg.hasDerivAt ha.hasDerivAt hb.hasDerivAt
    (by simpa [hG, hK, C.a_self] using h.a_root)
    (by simpa [hG, hK, C.beta_self] using h.beta_root)
    (by simpa [hG, hK, C.gamma_self] using h.gamma_root)
  simpa only [Chart.Q, id_eq, hG, hK, C.gamma_self, C.a_self, C.beta_self, mul_one] using hd

/-- A transverse zero has the sign of displacement on a punctured
neighborhood. This is a consequence of the derivative, not a monotonicity
assumption on an entire branch. -/
theorem eventually_sign_of_hasDerivAt_pos {f : ℝ → ℝ} {e d : ℝ}
    (hf : HasDerivAt f d e) (hzero : f e = 0) (hd : 0 < d) :
    (∀ᶠ v in 𝓝[<] e, f v < 0) ∧ (∀ᶠ v in 𝓝[>] e, 0 < f v) := by
  have hs := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  constructor
  · filter_upwards [hs.1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with v hv hve
    rw [slope_def_field, hzero, sub_zero] at hv
    have hn : v - e < 0 := sub_neg.mpr hve
    rcases div_pos_iff.mp hv with hp | hn
    · linarith [hp.2]
    · exact hn.1
  · filter_upwards [hs.2.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with v hv hve
    rw [slope_def_field, hzero, sub_zero] at hv
    rcases div_pos_iff.mp hv with hp | hn
    · exact hp.1
    · have hev : e < v := hve
      linarith [hn.2]

/-- The premium slope selected by the actual coupling at fixed auxiliary
slope. Its denominator is the positive duration from a to beta. -/
def contactSlope (F gamma a beta auxSlope : ℝ) : ℝ :=
  1 + (ContactArea.A F beta + ContactArea.A F gamma - 2 * ContactArea.A F a +
    auxSlope * (ContactArea.E F beta - ContactArea.E F gamma)) /
      (ContactArea.E F beta - ContactArea.E F a)

/-- Actual contact defect derivative in the paper's slope-gap form. -/
theorem defect_hasDerivAt
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K : ℝ → ℝ} {dg dk cost : ℝ} (hG : G eta = g) (hK : K eta = k)
    (hdG : HasDerivAt G dg eta) (hdK : HasDerivAt K dk eta) :
    HasDerivAt (fun e => C.Q (e, G e, K e) - cost)
      ((ContactArea.E F beta - ContactArea.E F a) *
        (contactSlope F gamma a beta dk - dg)) eta := by
  have hJ : 0 < ContactArea.E F beta - ContactArea.E F a := by
    rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
    exact CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta
  convert (path_hasDerivAt C h hG hK hdG hdK).sub_const cost using 1
  unfold contactSlope
  field_simp [ne_of_gt hJ]
  ring

/-- A positive slope gap forces the actual defect to be negative to the
left and positive to the right of the contact. -/
theorem defect_sign
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K : ℝ → ℝ} {dg dk cost : ℝ} (hG : G eta = g) (hK : K eta = k)
    (hdG : HasDerivAt G dg eta) (hdK : HasDerivAt K dk eta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (hgap : dg < contactSlope F gamma a beta dk) :
    (∀ᶠ e in 𝓝[<] eta, C.Q (e, G e, K e) < cost) ∧
      (∀ᶠ e in 𝓝[>] eta, cost < C.Q (e, G e, K e)) := by
  have hJ : 0 < ContactArea.E F beta - ContactArea.E F a := by
    rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
    exact CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta
  have hs := eventually_sign_of_hasDerivAt_pos (defect_hasDerivAt C h (cost := cost) hG hK hdG hdK)
    (by simp only [hG, hK, C.Q_self, hQ, sub_self]) (mul_pos hJ (sub_pos.mpr hgap))
  exact ⟨hs.1.mono (fun _ hv => sub_neg.mp hv), hs.2.mono (fun _ hv => sub_pos.mp hv)⟩

/-- The gain implicit branch has the actual contact slope, obtained by
 differentiating its locally constant coupling equation. -/
theorem implicit_gain_hasDerivAt
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K : ℝ → ℝ} {dk cost : ℝ} (hG : G eta = g) (hK : K eta = k)
    (hdG : DifferentiableAt ℝ G eta) (hdK : HasDerivAt K dk eta)
    (heq : ∀ᶠ e in 𝓝 eta, C.Q (e, G e, K e) = cost) :
    HasDerivAt G (contactSlope F gamma a beta dk) eta := by
  have hd := path_hasDerivAt C h hG hK hdG.hasDerivAt hdK
  have hz : HasDerivAt (fun e => C.Q (e, G e, K e)) 0 eta :=
    (hasDerivAt_const eta cost).congr_of_eventuallyEq heq
  have he := hd.unique hz
  have hJ : 0 < ContactArea.E F beta - ContactArea.E F a := by
    rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
    exact CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta
  have heder : deriv G eta = contactSlope F gamma a beta dk := by
    unfold contactSlope
    field_simp [ne_of_gt hJ]
    nlinarith [he]
  exact heder ▸ hdG.hasDerivAt

/-- The constructed gain branch crosses the actual outer gain upward. -/
theorem gain_difference_sign
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G G₀ K : ℝ → ℝ} {dg dk cost : ℝ}
    (hG : G eta = g) (hG₀ : G₀ eta = g) (hK : K eta = k)
    (hdG : DifferentiableAt ℝ G eta) (hdG₀ : HasDerivAt G₀ dg eta)
    (hdK : HasDerivAt K dk eta)
    (heq : ∀ᶠ e in 𝓝 eta, C.Q (e, G e, K e) = cost)
    (hgap : dg < contactSlope F gamma a beta dk) :
    (∀ᶠ e in 𝓝[<] eta, G e < G₀ e) ∧
      (∀ᶠ e in 𝓝[>] eta, G₀ e < G e) := by
  have hd := (implicit_gain_hasDerivAt C h hG hK hdG hdK heq).sub hdG₀
  have hs := eventually_sign_of_hasDerivAt_pos hd
    (by simp only [Pi.sub_apply, hG, hG₀, sub_self]) (sub_pos.mpr hgap)
  exact ⟨hs.1.mono (fun _ hv => sub_neg.mp hv), hs.2.mono (fun _ hv => sub_pos.mp hv)⟩

/-- The auxiliary implicit branch lies above the actual middle-pair level
on the left of a positive-gap contact. -/
theorem aux_difference_sign
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K K₀ : ℝ → ℝ} {dg dk cost : ℝ}
    (hG : G eta = g) (hK : K eta = k) (hK₀ : K₀ eta = k)
    (hdG : HasDerivAt G dg eta) (hdK : DifferentiableAt ℝ K eta)
    (hdK₀ : HasDerivAt K₀ dk eta)
    (heq : ∀ᶠ e in 𝓝 eta, C.Q (e, G e, K e) = cost)
    (hgap : dg < contactSlope F gamma a beta dk) :
    (∀ᶠ e in 𝓝[<] eta, K₀ e < K e) ∧
      (∀ᶠ e in 𝓝[>] eta, K e < K₀ e) := by
  have hd := path_hasDerivAt C h hG hK hdG hdK.hasDerivAt
  have hz : HasDerivAt (fun e => C.Q (e, G e, K e)) 0 eta :=
    (hasDerivAt_const eta cost).congr_of_eventuallyEq heq
  have he := hd.unique hz
  have hJ : 0 < ContactArea.E F beta - ContactArea.E F a := by
    rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
    exact CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta
  have hH : 0 < ContactArea.E F beta - ContactArea.E F gamma := by
    rw [ContactArea.E_sub_eq_duration h.parameter h.gamma_pos h.beta_pos]
    exact CycleNumerator.duration_pos h.parameter h.gamma_pos h.gamma_lt_beta
  have hdpos : 0 < dk - deriv K eta := by
    unfold contactSlope at hgap
    have hg : (dg - 1) * (ContactArea.E F beta - ContactArea.E F a) <
        ContactArea.A F beta + ContactArea.A F gamma - 2 * ContactArea.A F a +
          dk * (ContactArea.E F beta - ContactArea.E F gamma) :=
      (lt_div_iff₀ hJ).mp (by linarith [hgap])
    nlinarith [he]
  have hs := eventually_sign_of_hasDerivAt_pos (hdK₀.sub hdK.hasDerivAt)
    (by simp only [Pi.sub_apply, hK, hK₀, sub_self]) hdpos
  exact ⟨hs.1.mono (fun _ hv => sub_neg.mp hv), hs.2.mono (fun _ hv => sub_pos.mp hv)⟩

/-- Every actual positive band has area at most twice the cost when its
proposed gain is at least the original optimal pair value. This uses the
proved feasible band objective, with no premium case split. -/
theorem bandArea_le_twice_cost {F eta cost i j v w q : ℝ}
    (hF : 1 < F) (hc : 0 ≤ cost) (hv : 0 < v) (hvw : v < w)
    (hq : PairPremiumRegularity.value F cost i j eta ≤ q) :
    PairArea.bandArea F eta i j v w q ≤ 2 * cost := by
  have hb := (PairBandValue.objective_le_full_value hF hc hv hvw eta i j).trans hq
  rw [PairBandValue.objective_eq_bandValue hF hv hvw] at hb
  have hh := (div_le_iff₀ (CycleNumerator.duration_pos hF hv hvw)).mp hb
  rw [PairArea.bandArea_eq hF hv hvw.le]
  linarith

/-- Any positive superlevel band has nonnegative actual area. -/
theorem bandArea_nonneg_of_roots {F eta i j q v w : ℝ}
    (hF : 1 < F) (he : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hv : 0 < v) (hvp : v < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hl : PairArea.curve F eta i j v = q) (hr : PairArea.curve F eta i j w = q) :
    0 ≤ PairArea.bandArea F eta i j v w q := by
  rw [← PairArea.area_eq_bandArea_of_roots hF he hij hm hv hvp hpw hl hr]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact PairArea.areaDensity_nonneg hF hx eta i j q

/-- Continuous endpoint and level paths give continuity of the actual area
integral; the primitive identity discharges moving-integral regularity. -/
theorem bandArea_path_continuousAt {F e i j : ℝ} {G V W : ℝ → ℝ}
    (hF : 1 < F) (hG : ContinuousAt G e) (hV : ContinuousAt V e)
    (hW : ContinuousAt W e) (hv : 0 < V e) (hw : 0 < W e) :
    ContinuousAt (fun z => PairArea.bandArea F z i j (V z) (W z) (G z)) e := by
  have hEV := (ContactArea.E_contDiffAt hF hv).continuousAt.comp hV
  have hEW := (ContactArea.E_contDiffAt hF hw).continuousAt.comp hW
  have hAV := (ContactArea.A_contDiffAt hF hv).continuousAt.comp hV
  have hAW := (ContactArea.A_contDiffAt hF hw).continuousAt.comp hW
  have hp : ContinuousAt (fun z => ContactArea.curvePrimitive F z i j (G z) (W z) -
      ContactArea.curvePrimitive F z i j (G z) (V z)) e := by
    unfold ContactArea.curvePrimitive PairCost.meanReward
    fun_prop
  apply hp.congr_of_eventuallyEq
  filter_upwards [hV.eventually (lt_mem_nhds hv), hW.eventually (lt_mem_nhds hw)] with z hzv hzw
  exact ContactArea.bandArea_eq_primitive hF hzv hzw z i j (G z)

/-- The actual pair branches constructed by the implicit theorem have the
required strict ordering on the two sides of a positive-gap contact. -/
theorem actual_branch_ordering {cost : ℝ}
    (B : ContactBranches.Branches F cost eta gamma a u zeta b beta)
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hgap : ContactBranches.outerSlope F cost eta <
      contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2)) :
    (∀ᶠ e in 𝓝[<] eta, ContactBranches.auxLevel F cost e < B.aux e) ∧
      (∀ᶠ e in 𝓝[>] eta, ContactBranches.outerGain F cost e < B.gain e) := by
  have hdG := ContactBranches.outerGain_hasDerivAt h.parameter hc h13
  have hdK := ContactBranches.auxLevel_hasDerivAt h.parameter hc h23
  exact ⟨(aux_difference_sign B.chart h rfl B.aux_self rfl hdG
    (B.aux_smooth.differentiableAt (by simp)) hdK (B.aux_spec.mono fun _ hh => hh.1) hgap).1,
    (gain_difference_sign B.chart h B.gain_self rfl rfl
      (B.gain_smooth.differentiableAt (by simp)) hdG hdK
      (B.gain_spec.mono fun _ hh => hh.1) hgap).2⟩

/-- Rewriting the lower adjacent area as the standard pair-band integral. -/
theorem area12_eq_bandArea (F eta g k u beta : ℝ) :
    area12 F eta g k u beta = PairArea.bandArea F eta 1 2 u beta (g - k) := by
  unfold area12 PairArea.bandArea
  congr 1
  funext y
  congr 1
  ring

/-- Rewriting the upper adjacent area with its actual total gain. -/
theorem area23_eq_bandArea (F eta k gamma zeta : ℝ) :
    area23 F eta k gamma zeta =
      PairArea.bandArea F eta 2 3 gamma zeta (PairCost.meanReward eta 2 + k) := by
  unfold area23 PairArea.bandArea middleIncrement
  congr 1
  funext y
  congr 1
  ring

/-- Root geometry and actual pair-value comparisons supply every non-strict
area bound. Only the two strict inequalities to be preserved by continuity
are left as inputs to this pointwise assembly lemma. -/
theorem fourBounds_of_value_comparisons {cost : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 ≤ cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h13 : PairPremiumRegularity.value F cost 1 3 eta ≤ g)
    (h23 : PairPremiumRegularity.value F cost 2 3 eta ≤ PairCost.meanReward eta 2 + k)
    (houter : cost ≤ area13 F eta g a b)
    (hlower : area12 F eta g k u beta ≤ 2 * cost) :
    FourBounds F eta cost g k gamma a u zeta b beta := by
  have h13le : area13 F eta g a b ≤ 2 * cost :=
    bandArea_le_twice_cost h.parameter hc h.a_pos h.a_lt_b h13
  have h12non : 0 ≤ area12 F eta g k u beta := by
    rw [area12_eq_bandArea]
    exact bandArea_nonneg_of_roots h.parameter h.premium (by norm_num) (by norm_num)
      h.u_pos (CompatibleBiasStrip.lower_peaks h).1 (CompatibleBiasStrip.lower_peaks h).2
      h.u_root h.beta_root
  have h23le : area23 F eta k gamma zeta ≤ 2 * cost := by
    rw [area23_eq_bandArea]
    exact bandArea_le_twice_cost h.parameter hc h.gamma_pos h.gamma_lt_zeta h23
  have h23non : 0 ≤ area23 F eta k gamma zeta := by
    rw [area23_eq_bandArea]
    apply bandArea_nonneg_of_roots h.parameter h.premium (by norm_num) (by norm_num)
      h.gamma_pos (CompatibleBiasStrip.upper_peaks h).1 (CompatibleBiasStrip.upper_peaks h).2
    · have hr := h.gamma_root
      unfold middleIncrement at hr
      linarith
    · have hr := h.zeta_root
      unfold middleIncrement at hr
      linarith
  exact ⟨by simpa only [hQ] using hc, hQ.le,
    by rw [hQ]; linarith, by rw [hQ]; linarith, h12non, hlower, h23non, h23le⟩

private theorem chart_path_continuousAt
    {R : Parameters → ℝ} {G K : ℝ → ℝ}
    (hR : ContDiffAt ℝ ∞ R (eta, g, k)) (hG : G eta = g) (hK : K eta = k)
    (hcG : ContinuousAt G eta) (hcK : ContinuousAt K eta) :
    ContinuousAt (fun e => R (e, G e, K e)) eta := by
  have hr : ContinuousAt R (eta, G eta, K eta) := by
    simpa only [hG, hK] using hR.continuousAt
  have hm : ContinuousAt (fun e : ℝ => (e, G e, K e)) eta :=
    continuousAt_id.prodMk (hcG.prodMk hcK)
  exact hr.comp (f := fun e : ℝ => (e, G e, K e)) hm

/-- The two initially strict bounds persist along any continuous path through
these actual root charts. The active outer pair gives area13=2cost at the
base, so cost<area13 persists without a new analytic hypothesis. -/
theorem strict_areas_eventually {cost : ℝ}
    (C : Chart F eta g k gamma a u zeta b beta)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    {G K : ℝ → ℝ} (hG : G eta = g) (hK : K eta = k)
    (hcG : ContinuousAt G eta) (hcK : ContinuousAt K eta)
    (hcost : 0 < cost) (houter : area13 F eta g a b = 2 * cost)
    (hlower : area12 F eta g k u beta < 2 * cost) :
    ∀ᶠ e in 𝓝 eta,
      cost < area13 F e (G e) (C.aRoot (e, G e, K e)) (C.bRoot (e, G e, K e)) ∧
      area12 F e (G e) (K e) (C.uRoot (e, G e, K e))
        (C.betaRoot (e, G e, K e)) < 2 * cost := by
  have ha := chart_path_continuousAt C.a_smooth hG hK hcG hcK
  have hb := chart_path_continuousAt C.b_smooth hG hK hcG hcK
  have hu := chart_path_continuousAt C.u_smooth hG hK hcG hcK
  have hβ := chart_path_continuousAt C.beta_smooth hG hK hcG hcK
  have hA13 : ContinuousAt (fun e => area13 F e (G e)
      (C.aRoot (e, G e, K e)) (C.bRoot (e, G e, K e))) eta :=
    bandArea_path_continuousAt h.parameter hcG ha hb
      (by simpa only [hG, hK, C.a_self] using h.a_pos)
      (by simpa only [hG, hK, C.b_self] using h.b_pos)
  have hA12 : ContinuousAt (fun e => area12 F e (G e) (K e)
      (C.uRoot (e, G e, K e)) (C.betaRoot (e, G e, K e))) eta := by
    simp_rw [area12_eq_bandArea]
    exact bandArea_path_continuousAt h.parameter (hcG.sub hcK) hu hβ
      (by simpa only [hG, hK, C.u_self] using h.u_pos)
      (by simpa only [hG, hK, C.beta_self] using h.beta_pos)
  apply Filter.Eventually.and
  · apply hA13.eventually (lt_mem_nhds ?_)
    simp only [hG, hK, C.a_self, C.b_self, houter]
    linarith
  · apply hA12.eventually (gt_mem_nhds ?_)
    simpa only [hG, hK, C.u_self, C.beta_self] using hlower

/-- The left implicit branch satisfies the full actual four-bound
certificate on a one-sided neighborhood of the contact. -/
theorem left_fourBounds_eventually {cost : ℝ}
    (B : ContactBranches.Branches F cost eta gamma a u zeta b beta)
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (h12 : area12 F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) u beta < 2 * cost)
    (hgap : ContactBranches.outerSlope F cost eta <
      contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2)) :
    ∀ᶠ e in 𝓝[<] eta,
      FourBounds F e cost (ContactBranches.outerGain F cost e) (B.aux e)
        (B.chart.gammaRoot (e, ContactBranches.outerGain F cost e, B.aux e))
        (B.chart.aRoot (e, ContactBranches.outerGain F cost e, B.aux e))
        (B.chart.uRoot (e, ContactBranches.outerGain F cost e, B.aux e))
        (B.chart.zetaRoot (e, ContactBranches.outerGain F cost e, B.aux e))
        (B.chart.bRoot (e, ContactBranches.outerGain F cost e, B.aux e))
        (B.chart.betaRoot (e, ContactBranches.outerGain F cost e, B.aux e)) := by
  have hs := (actual_branch_ordering B h hc h13 h23 hgap).1
  have ha := strict_areas_eventually B.chart h rfl B.aux_self
    (ContactBranches.outerGain_hasDerivAt h.parameter hc h13).continuousAt
    B.aux_smooth.continuousAt hc (ContactBranches.area13_eq_of_outerGain h hc h13) h12
  filter_upwards [hs, B.aux_spec.filter_mono nhdsWithin_le_nhds,
    ha.filter_mono nhdsWithin_le_nhds] with e he hspec harea
  apply fourBounds_of_value_comparisons hspec.2 hc.le hspec.1 le_rfl
  · have hh := he.le
    unfold ContactBranches.auxLevel at hh
    linarith
  · exact harea.1.le
  · exact harea.2.le

/-- The right implicit branch satisfies the full actual four-bound
certificate, with gain strictly above the optimal outer pair. -/
theorem right_fourBounds_eventually {cost : ℝ}
    (B : ContactBranches.Branches F cost eta gamma a u zeta b beta)
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (h12 : area12 F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) u beta < 2 * cost)
    (hgap : ContactBranches.outerSlope F cost eta <
      contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2)) :
    ∀ᶠ e in 𝓝[>] eta,
      FourBounds F e cost (B.gain e) (ContactBranches.auxLevel F cost e)
        (B.chart.gammaRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
        (B.chart.aRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
        (B.chart.uRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
        (B.chart.zetaRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
        (B.chart.bRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
        (B.chart.betaRoot (e, B.gain e, ContactBranches.auxLevel F cost e)) := by
  have hs := (actual_branch_ordering B h hc h13 h23 hgap).2
  have ha := strict_areas_eventually B.chart h B.gain_self rfl B.gain_smooth.continuousAt
    (ContactBranches.auxLevel_hasDerivAt h.parameter hc h23).continuousAt
    hc (ContactBranches.area13_eq_of_outerGain h hc h13) h12
  filter_upwards [hs, B.gain_spec.filter_mono nhdsWithin_le_nhds,
    ha.filter_mono nhdsWithin_le_nhds] with e he hspec harea
  apply fourBounds_of_value_comparisons hspec.2 hc.le hspec.1 he.le
  · unfold ContactBranches.auxLevel
    linarith
  · exact harea.1.le
  · exact harea.2.le

/-- A base contact and positive actual slope gap construct the two analytic
branches and their one-sided full certificates. All roots, area equations
and branch orderings are conclusions of the construction. -/
theorem exists_two_sided_certificate {cost : ℝ}
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) u beta < 2 * cost)
    (hgap : ContactBranches.outerSlope F cost eta <
      contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2)) :
    ∃ B : ContactBranches.Branches F cost eta gamma a u zeta b beta,
      (∀ᶠ e in 𝓝[<] eta, ContactBranches.auxLevel F cost e < B.aux e ∧
        FourBounds F e cost (ContactBranches.outerGain F cost e) (B.aux e)
          (B.chart.gammaRoot (e, ContactBranches.outerGain F cost e, B.aux e))
          (B.chart.aRoot (e, ContactBranches.outerGain F cost e, B.aux e))
          (B.chart.uRoot (e, ContactBranches.outerGain F cost e, B.aux e))
          (B.chart.zetaRoot (e, ContactBranches.outerGain F cost e, B.aux e))
          (B.chart.bRoot (e, ContactBranches.outerGain F cost e, B.aux e))
          (B.chart.betaRoot (e, ContactBranches.outerGain F cost e, B.aux e))) ∧
      (∀ᶠ e in 𝓝[>] eta, ContactBranches.outerGain F cost e < B.gain e ∧
        FourBounds F e cost (B.gain e) (ContactBranches.auxLevel F cost e)
          (B.chart.gammaRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
          (B.chart.aRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
          (B.chart.uRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
          (B.chart.zetaRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
          (B.chart.bRoot (e, B.gain e, ContactBranches.auxLevel F cost e))
          (B.chart.betaRoot (e, B.gain e, ContactBranches.auxLevel F cost e))) := by
  obtain ⟨B⟩ := ContactBranches.exists_branches h hc h13 h23 hQ
  have hs := actual_branch_ordering B h hc h13 h23 hgap
  exact ⟨B, hs.1.and (left_fourBounds_eventually B h hc h13 h23 h12 hgap),
    hs.2.and (right_fourBounds_eventually B h hc h13 h23 h12 hgap)⟩

/-- The actual right-hand branch has the manuscript's coupling-selected
premium slope at the contact. -/
theorem actual_gain_hasDerivAt {cost : ℝ}
    (B : ContactBranches.Branches F cost eta gamma a u zeta b beta)
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h23 : PairPremiumRegularity.Active F cost 2 3 eta) :
    HasDerivAt B.gain
      (contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2)) eta :=
  implicit_gain_hasDerivAt B.chart h B.gain_self rfl
    (B.gain_smooth.differentiableAt (by simp))
    (ContactBranches.auxLevel_hasDerivAt h.parameter hc h23)
    (B.gain_spec.mono fun _ he => he.1)

/-- The contact defect uses both actual optimal pair values; its derivative
is exactly positive duration times the actual slope gap. -/
theorem actual_defect_hasDerivAt {cost : ℝ}
    (C : Chart F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (h : RootOrder F eta (ContactBranches.outerGain F cost eta)
      (ContactBranches.auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) :
    HasDerivAt (fun e => C.Q (e, ContactBranches.outerGain F cost e,
      ContactBranches.auxLevel F cost e) - cost)
      ((ContactArea.E F beta - ContactArea.E F a) *
        (contactSlope F gamma a beta (ContactBranches.middleSlope F cost eta - 2) -
          ContactBranches.outerSlope F cost eta)) eta :=
  defect_hasDerivAt C h rfl rfl (ContactBranches.outerGain_hasDerivAt h.parameter hc h13)
    (ContactBranches.auxLevel_hasDerivAt h.parameter hc h23)

end ItoPort.ContactTransition
