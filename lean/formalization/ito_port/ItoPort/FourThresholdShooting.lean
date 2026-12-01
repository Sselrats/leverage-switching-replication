import ItoPort.CertifiedNNTransition
import ItoPort.FourThresholdControl
import ItoPort.CertifiedPairBrackets

/-!
# Actual gain shooting for the successor four-threshold policy

The auxiliary level is the actual optimal adjacent 2--3 value minus its
holding reward. All other roots are the actual inverse-branch roots at the
shooting gain. Local root charts prove differentiability and strict decrease
of the actual coupling. The scalar enclosure inputs in the final solver are
intended for separate finite rational cost-box certificates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.FourThresholdShooting
open Switching CompatibleAreas Set Filter MeasureTheory
open scoped Topology

def a (F eta _cost g : ℝ) : ℝ := CertifiedNNTransition.lowerAtLevel F eta 1 3 g
def b (F eta _cost g : ℝ) : ℝ := CertifiedNNTransition.upperAtLevel F eta 1 3 g
def u (F eta cost g : ℝ) : ℝ :=
  CertifiedNNTransition.lowerAtLevel F eta 1 2 (g - CertifiedNNTransition.auxiliary F eta cost)
def beta (F eta cost g : ℝ) : ℝ :=
  CertifiedNNTransition.upperAtLevel F eta 1 2 (g - CertifiedNNTransition.auxiliary F eta cost)

def Ordered (F eta cost g : ℝ) : Prop :=
  RootOrder F eta g (CertifiedNNTransition.auxiliary F eta cost)
    (CertifiedNNTransition.gamma F eta cost) (a F eta cost g) (u F eta cost g)
    (CertifiedNNTransition.zeta F eta cost) (b F eta cost g) (beta F eta cost g)

def Q (F eta cost g : ℝ) : ℝ :=
  coupling F eta g (CertifiedNNTransition.auxiliary F eta cost)
    (CertifiedNNTransition.gamma F eta cost) (a F eta cost g) (beta F eta cost g)

/-- The gain derivative is proved for the canonical inverse roots, rather
than assumed for an independently chosen local root parametrization. -/
theorem Q_hasDerivAt {F eta cost g : ℝ} (h : Ordered F eta cost g) :
    HasDerivAt (Q F eta cost)
      (-CycleNumerator.duration F (a F eta cost g) (beta F eta cost g)) g := by
  obtain ⟨C⟩ := ContactRootChart.exists_chart_of_rootOrder h
  have hd := C.Q_gain_hasDerivAt h
  have hp : Tendsto (fun v : ℝ => (eta, v, CertifiedNNTransition.auxiliary F eta cost))
      (𝓝 g) (𝓝 (eta, g, CertifiedNNTransition.auxiliary F eta cost)) := by
    exact (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt.tendsto
  have he : Q F eta cost =ᶠ[𝓝 g]
      (fun v => C.Q (eta, v, CertifiedNNTransition.auxiliary F eta cost)) := by
    filter_upwards [hp.eventually C.eventually_order] with v hv
    have hgamma : CertifiedNNTransition.gamma F eta cost =
        C.gammaRoot (eta, v, CertifiedNNTransition.auxiliary F eta cost) := by
      apply CertifiedNNTransition.lowerAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.gamma_pos hv.gamma_lt_peak
      have hh := hv.gamma_root
      change PairArea.curve F eta 2 3
        (C.gammaRoot (eta, v, CertifiedNNTransition.auxiliary F eta cost)) -
          PairCost.meanReward eta 2 = CertifiedNNTransition.pairValue F eta 2 3 cost -
            PairCost.meanReward eta 2 at hh
      linarith
    have ha : a F eta cost v =
        C.aRoot (eta, v, CertifiedNNTransition.auxiliary F eta cost) :=
      CertifiedNNTransition.lowerAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.a_pos (CompatibleBiasStrip.outer_peaks hv).1 hv.a_root
    have hbeta : beta F eta cost v =
        C.betaRoot (eta, v, CertifiedNNTransition.auxiliary F eta cost) :=
      CertifiedNNTransition.upperAtLevel_eq_of_root hv.parameter hv.premium
        (by norm_num) (by norm_num) hv.peak_lt_beta hv.beta_root
    simp only [Q, ContactRootChart.Chart.Q, hgamma, ha, hbeta]
  exact hd.congr_of_eventuallyEq he

theorem Q_strictAntiOn {F eta cost gL gU : ℝ}
    (ho : ∀ g ∈ Icc gL gU, Ordered F eta cost g) :
    StrictAntiOn (Q F eta cost) (Icc gL gU) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun g hg => (Q_hasDerivAt (ho g hg)).continuousAt.continuousWithinAt)
  intro g hg
  rw [interior_Icc] at hg
  have h := ho g ⟨hg.1.le, hg.2.le⟩
  rw [(Q_hasDerivAt h).deriv]
  exact neg_neg_of_pos (CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta)

/-- Opposite endpoint signs solve the actual gain shooting equation uniquely
inside the certified ordered box. -/
theorem exists_unique_gain {F eta cost gL gU : ℝ} (hgLU : gL < gU)
    (ho : ∀ g ∈ Icc gL gU, Ordered F eta cost g)
    (hleft : cost < Q F eta cost gL) (hright : Q F eta cost gU < cost) :
    ∃! g, g ∈ Ioo gL gU ∧ Q F eta cost g = cost := by
  have hm := Q_strictAntiOn ho
  have hcont : ContinuousOn (Q F eta cost) (Icc gL gU) := fun g hg =>
    (Q_hasDerivAt (ho g hg)).continuousAt.continuousWithinAt
  obtain ⟨g, hg, he⟩ := intermediate_value_Icc' hgLU.le hcont ⟨hright.le, hleft.le⟩
  have hLg : gL < g := lt_of_le_of_ne hg.1 (by
    intro heq
    exact hleft.ne' (by simpa only [← heq] using he))
  have hgU : g < gU := lt_of_le_of_ne hg.2 (by
    intro heq
    exact hright.ne (by simpa only [heq] using he))
  refine ⟨g, ⟨⟨hLg, hgU⟩, he⟩, ?_⟩
  intro g' hg'
  exact hm.injOn ⟨hg'.1.1.le, hg'.1.2.le⟩ hg (hg'.2.trans he.symm)

/-- The auxiliary area equation is inherited from the actual pair optimum;
it is independent of the unknown successor gain. -/
theorem area23_eq {F eta cost g : ℝ} (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost g) :
    area23 F eta (CertifiedNNTransition.auxiliary F eta cost)
      (CertifiedNNTransition.gamma F eta cost) (CertifiedNNTransition.zeta F eta cost) =
        2 * cost := by
  have hb := CanonicalDeletionCriterion.canonicalBand h.parameter hc
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) h23
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < (2 + 3) / 2)
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hh := hb.area_eq
  rw [he] at hh
  convert hh using 1
  unfold area23 PairArea.bandArea middleIncrement CertifiedNNTransition.auxiliary
    CertifiedNNTransition.pairValue
  congr 1
  funext y
  ring

theorem area12_nonneg {F eta cost g : ℝ} (h : Ordered F eta cost g) :
    0 ≤ area12 F eta g (CertifiedNNTransition.auxiliary F eta cost)
      (u F eta cost g) (beta F eta cost g) := by
  unfold area12
  apply intervalIntegral.integral_nonneg h.u_lt_beta.le
  intro x hx
  apply div_nonneg _ (GreenPoisson.flux_pos h.parameter (h.u_pos.trans_le hx.1)).le
  have hp := CompatibleBiasStrip.lower_peaks h
  have he : g - CertifiedNNTransition.auxiliary F eta cost ≤ PairArea.curve F eta 1 2 x := by
    rcases le_total x (PairArea.peak eta 1 2) with hxp | hpx
    · rw [← h.u_root]
      exact (PairArea.curve_strictMonoOn h.parameter h.premium
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)).monotoneOn
        ⟨h.u_pos.le, hp.1.le⟩ ⟨(h.u_pos.trans_le hx.1).le, hxp⟩ hx.1
    · rw [← h.beta_root]
      exact (PairArea.curve_strictAntiOn h.parameter h.premium
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)).antitoneOn
        hpx hp.2.le hx.2
  linarith

/-- Evaluating the successor shooting function at the adjacent gain recovers
the actual NN residual exactly. -/
theorem Q_at_adjacent_gain (F eta cost : ℝ) :
    Q F eta cost (CertifiedNNTransition.gain F eta cost) =
      CertifiedNNTransition.residual F eta cost + cost := by
  have hb : beta F eta cost (CertifiedNNTransition.gain F eta cost) =
      CertifiedNNTransition.beta F eta cost := by
    simp only [beta, CertifiedNNTransition.beta, CertifiedNNTransition.gain,
      add_sub_cancel_right]
  unfold Q
  rw [hb]
  change _ = (_ - cost) + cost
  simp only [a, CertifiedNNTransition.a]
  ring

/-- A positive actual NN residual forces the calibrated successor gain to
strictly exceed the adjacent gain, within one certified shooting interval. -/
theorem adjacent_gain_lt_of_residual_pos {F eta cost gL gU g : ℝ}
    (ho : ∀ y ∈ Icc gL gU, Ordered F eta cost y)
    (hN : CertifiedNNTransition.gain F eta cost ∈ Icc gL gU)
    (hg : g ∈ Icc gL gU) (hQ : Q F eta cost g = cost)
    (hr : 0 < CertifiedNNTransition.residual F eta cost) :
    CertifiedNNTransition.gain F eta cost < g := by
  by_contra hn
  have hh := (Q_strictAntiOn ho).antitoneOn hg hN (le_of_not_gt hn)
  rw [hQ, Q_at_adjacent_gain] at hh
  linarith

/-- The area-12 verification bound follows analytically from improvement
over the actual adjacent gain. This remains valid arbitrarily near contact,
where a finite box cannot supply a uniform strictly positive area margin. -/
theorem area12_le_of_adjacent_gain_le {F eta cost g : ℝ} (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta) (h : Ordered F eta cost g)
    (hgain : CertifiedNNTransition.gain F eta cost ≤ g) :
    area12 F eta g (CertifiedNNTransition.auxiliary F eta cost)
      (u F eta cost g) (beta F eta cost g) ≤ 2 * cost := by
  have hb := CanonicalDeletionCriterion.canonicalBand h.parameter hc
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) h12
  have hlevel : PairPremiumRegularity.value F cost 1 2 eta ≤
      g - CertifiedNNTransition.auxiliary F eta cost := by
    change PairPremiumRegularity.value F cost 1 2 eta +
      CertifiedNNTransition.auxiliary F eta cost ≤ g at hgain
    linarith
  have hvp : PairPremiumRegularity.value F cost 1 2 eta <
      PairArea.curve F eta 1 2 (PairArea.peak eta 1 2) := by
    rw [← hb.lower_root]
    exact PairArea.curve_strictMonoOn h.parameter h.premium
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)
      ⟨hb.lower_pos.le, hb.lower_lt_peak.le⟩
      ⟨(PairArea.peak_pos h.premium (by norm_num : (0 : ℝ) < (1 + 2) / 2)).le, le_rfl⟩
      hb.lower_lt_peak
  have hup := (CompatibleBiasStrip.lower_peaks h).1
  have hgp : g - CertifiedNNTransition.auxiliary F eta cost <
      PairArea.curve F eta 1 2 (PairArea.peak eta 1 2) := by
    rw [← h.u_root]
    exact PairArea.curve_strictMonoOn h.parameter h.premium
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)
      ⟨h.u_pos.le, hup.le⟩
      ⟨(PairArea.peak_pos h.premium (by norm_num : (0 : ℝ) < (1 + 2) / 2)).le, le_rfl⟩ hup
  have harea := (CertifiedPairBrackets.area_strictAntiOn h.parameter h.premium
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)).antitoneOn
    ⟨h12.2, hvp.le⟩ ⟨h12.2.trans_le hlevel, hgp.le⟩ hlevel
  rw [hb.area_eq] at harea
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)
    h.u_pos hup (CompatibleBiasStrip.lower_peaks h).2 h.u_root h.beta_root
  rw [he] at harea
  convert harea using 1
  unfold area12 PairArea.bandArea
  congr 1
  funext y
  ring

/-- At the solved shooting equation, three genuine area inequalities supply
all eight deterministic verification bounds. -/
theorem fourBounds_of_area_bounds {F eta cost g : ℝ} (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost g)
    (hQ : Q F eta cost g = cost)
    (h13 : cost ≤ area13 F eta g (a F eta cost g) (b F eta cost g) ∧
      area13 F eta g (a F eta cost g) (b F eta cost g) ≤ 2 * cost)
    (h12 : area12 F eta g (CertifiedNNTransition.auxiliary F eta cost)
      (u F eta cost g) (beta F eta cost g) ≤ 2 * cost) :
    FourBounds F eta cost g (CertifiedNNTransition.auxiliary F eta cost)
      (CertifiedNNTransition.gamma F eta cost) (a F eta cost g) (u F eta cost g)
      (CertifiedNNTransition.zeta F eta cost) (b F eta cost g) (beta F eta cost g) := by
  have h23eq := area23_eq hc h23 h
  change coupling F eta g (CertifiedNNTransition.auxiliary F eta cost)
    (CertifiedNNTransition.gamma F eta cost) (a F eta cost g) (beta F eta cost g) = cost at hQ
  refine ⟨?_, hQ.le, ?_, ?_, area12_nonneg h, h12, ?_, h23eq.le⟩
  · rw [hQ]
    exact hc.le
  · rw [hQ]
    exact sub_nonneg.mpr h13.1
  · rw [hQ]
    linarith [h13.2]
  · rw [h23eq]
    positivity

/-- Analytic shooting solver. Every geometric and scalar bound here is an
explicit intermediate input to be discharged by finite cost-box arithmetic. -/
theorem exists_calibrated_gain_of_bounds {F eta cost gL gU : ℝ}
    (hc : 0 < cost) (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hgLU : gL < gU) (ho : ∀ g ∈ Icc gL gU, Ordered F eta cost g)
    (hleft : cost < Q F eta cost gL) (hright : Q F eta cost gU < cost)
    (h13 : ∀ g ∈ Icc gL gU,
      cost ≤ area13 F eta g (a F eta cost g) (b F eta cost g) ∧
      area13 F eta g (a F eta cost g) (b F eta cost g) ≤ 2 * cost)
    (h12 : ∀ g ∈ Icc gL gU,
      area12 F eta g (CertifiedNNTransition.auxiliary F eta cost)
        (u F eta cost g) (beta F eta cost g) ≤ 2 * cost) :
    ∃ g ∈ Ioo gL gU, Ordered F eta cost g ∧ Q F eta cost g = cost ∧
      area23 F eta (CertifiedNNTransition.auxiliary F eta cost)
        (CertifiedNNTransition.gamma F eta cost) (CertifiedNNTransition.zeta F eta cost) =
          2 * cost ∧
      FourBounds F eta cost g (CertifiedNNTransition.auxiliary F eta cost)
        (CertifiedNNTransition.gamma F eta cost) (a F eta cost g) (u F eta cost g)
        (CertifiedNNTransition.zeta F eta cost) (b F eta cost g) (beta F eta cost g) := by
  obtain ⟨g, hg, _⟩ := exists_unique_gain hgLU ho hleft hright
  have hgcc : g ∈ Icc gL gU := ⟨hg.1.1.le, hg.1.2.le⟩
  exact ⟨g, hg.1, ho g hgcc, hg.2, area23_eq hc h23 (ho g hgcc),
    fourBounds_of_area_bounds hc h23 (ho g hgcc) hg.2 (h13 g hgcc) (h12 g hgcc)⟩

end ItoPort.FourThresholdShooting
