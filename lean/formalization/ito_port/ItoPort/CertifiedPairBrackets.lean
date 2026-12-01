import Switching.PairPremiumRegularity

/-!
# Analytic certificates for numerical pair-value and root brackets

Only literal curve and area inequalities are numerical inputs. Activity,
the actual pair value, and the canonical lower/upper roots are conclusions.
The cost-interval form certifies an entire tube from its two cost endpoints.
The result concerns the already defined actual balanced-measure pair value;
no floating-point calculation or numerical root finder is trusted.
-/

noncomputable section
namespace ItoPort.CertifiedPairBrackets

open Set MeasureTheory Switching
open scoped Topology

/-- The actual area is strictly decreasing on the common active-gain domain,
including both sides of the midpoint-premium distinction. -/
theorem area_strictAntiOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) :
    StrictAntiOn (PairArea.area F eta i j)
      (Ioc (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j))) := by
  by_cases hm : eta < (i + j) / 2
  · rw [PairCost.max_meanReward_eq_left hij hm]
    exact (PairArea.area_strictAntiOn hF heta hij hm).mono fun _ hx => ⟨hx.1.le, hx.2⟩
  · rw [HighPremiumArea.max_meanReward_eq_right hij (le_of_not_gt hm)]
    exact HighPremiumArea.area_strictAntiOn hF heta hi hij (le_of_not_gt hm)

/-- A test level above both holding rewards whose actual area covers the
cost already forces activity. In particular activity is not a premise. -/
theorem active_of_area_lower {F eta cost i j g : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hg : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < g)
    (hgp : g < PairArea.curve F eta i j (PairArea.peak eta i j))
    (harea : 2 * cost ≤ PairArea.area F eta i j g) :
    PairPremiumRegularity.Active F cost i j eta := by
  refine ⟨heta, ?_⟩
  by_cases hm : eta < (i + j) / 2
  · rw [PairCost.max_meanReward_eq_left hij hm] at hg ⊢
    have hanti := PairArea.area_strictAntiOn hF heta hij hm
      ⟨le_rfl, (PairArea.anchor_lt_peak hF heta hij (heta.trans hm)).le⟩
      ⟨hg.le, hgp.le⟩ hg
    rw [PairArea.area_at_anchor F hij hm] at hanti
    have hbelow : cost < PairCost.gammaCost F eta i j := by linarith
    change PairCost.meanReward eta i < BalancedPremium.value F 1
      (PairBandValue.levels i j) (fun _ => 0) cost eta
    rw [ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc hbelow]
    exact (PairAreaDerivative.activeLevel_spec hF heta hij hm hc hbelow).1.1
  · exact HighPremiumMeasureValue.bestHolding_lt_value hF heta hi hij
      (le_of_not_gt hm) hc

/-- Enclose the actual value by inverting two certified area inequalities. -/
theorem value_bounds_of_area {F eta cost i j gL gU : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hgL : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < gL)
    (hgLU : gL ≤ gU)
    (hgU : gU < PairArea.curve F eta i j (PairArea.peak eta i j))
    (hareaL : 2 * cost ≤ PairArea.area F eta i j gL)
    (hareaU : PairArea.area F eta i j gU ≤ 2 * cost) :
    PairPremiumRegularity.Active F cost i j eta ∧
      PairPremiumRegularity.value F cost i j eta ∈ Icc gL gU := by
  have ha := active_of_area_lower hF heta hc hi hij hgL (hgLU.trans_lt hgU) hareaL
  have hs := PairPremiumRegularity.roots_spec hF hc hi hij ha
  have hmid : 0 < (i + j) / 2 := by linarith
  have hvp : PairPremiumRegularity.value F cost i j eta <
      PairArea.curve F eta i j (PairArea.peak eta i j) := by
    rw [← hs.2.2.2.1]
    exact PairArea.curve_strictMonoOn hF heta hij hmid ⟨hs.1.le, hs.2.1.le⟩
      ⟨(PairArea.peak_pos heta hmid).le, le_rfl⟩ hs.2.1
  have hanti := area_strictAntiOn hF heta hi hij
  refine ⟨ha, ?_, ?_⟩
  · by_contra hn
    have hh := hanti ⟨ha.2, hvp.le⟩ ⟨hgL, (hgLU.trans_lt hgU).le⟩ (lt_of_not_ge hn)
    rw [hs.2.2.2.2.2] at hh
    exact (not_lt_of_ge hareaL) hh
  · by_contra hn
    have hh := hanti ⟨hgL.trans_le hgLU, hgU.le⟩ ⟨ha.2, hvp.le⟩ (lt_of_not_ge hn)
    rw [hs.2.2.2.2.2] at hh
    exact (not_lt_of_ge hareaU) hh

/-- A root on the increasing branch is enclosed by literal endpoint signs.
This helper also applies to nonoptimal test gains such as an adjacent sum. -/
theorem lower_root_bounds {F eta i j g u l r : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hu : u ∈ Icc 0 (PairArea.peak eta i j))
    (hroot : PairArea.curve F eta i j u = g)
    (hl : l ∈ Icc 0 (PairArea.peak eta i j))
    (hr : r ∈ Icc 0 (PairArea.peak eta i j))
    (hleft : PairArea.curve F eta i j l ≤ g)
    (hright : g ≤ PairArea.curve F eta i j r) : u ∈ Icc l r := by
  have hmono := PairArea.curve_strictMonoOn hF heta hij (show 0 < (i + j) / 2 by linarith)
  constructor
  · by_contra hn
    have hh := hmono hu hl (lt_of_not_ge hn)
    rw [hroot] at hh
    exact (not_lt_of_ge hleft) hh
  · by_contra hn
    have hh := hmono hr hu (lt_of_not_ge hn)
    rw [hroot] at hh
    exact (not_lt_of_ge hright) hh

/-- The corresponding literal-sign certificate on the decreasing branch. -/
theorem upper_root_bounds {F eta i j g w l r : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hw : PairArea.peak eta i j ≤ w)
    (hroot : PairArea.curve F eta i j w = g)
    (hl : PairArea.peak eta i j ≤ l) (hr : PairArea.peak eta i j ≤ r)
    (hleft : g ≤ PairArea.curve F eta i j l)
    (hright : PairArea.curve F eta i j r ≤ g) : w ∈ Icc l r := by
  have hanti := PairArea.curve_strictAntiOn hF heta hij (show 0 < (i + j) / 2 by linarith)
  constructor
  · by_contra hn
    have hh := hanti hw hl (lt_of_not_ge hn)
    rw [hroot] at hh
    exact (not_lt_of_ge hleft) hh
  · by_contra hn
    have hh := hanti hr hw (lt_of_not_ge hn)
    rw [hroot] at hh
    exact (not_lt_of_ge hright) hh

/-- Actual canonical root boxes follow from a certified gain box and four
curve evaluations. No approximate root is identified with an exact root. -/
theorem roots_bounds_of_value_bounds {F eta cost i j gL gU uL uU wL wU : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta)
    (hv : PairPremiumRegularity.value F cost i j eta ∈ Icc gL gU)
    (huL : uL ∈ Icc 0 (PairArea.peak eta i j))
    (huU : uU ∈ Icc 0 (PairArea.peak eta i j))
    (hwL : PairArea.peak eta i j ≤ wL) (hwU : PairArea.peak eta i j ≤ wU)
    (hlu : PairArea.curve F eta i j uL ≤ gL)
    (huu : gU ≤ PairArea.curve F eta i j uU)
    (hlw : gU ≤ PairArea.curve F eta i j wL)
    (huw : PairArea.curve F eta i j wU ≤ gL) :
    PairPremiumRegularity.lower F cost i j eta ∈ Icc uL uU ∧
      PairPremiumRegularity.upper F cost i j eta ∈ Icc wL wU := by
  have hs := PairPremiumRegularity.roots_spec hF hc hi hij ha
  exact ⟨lower_root_bounds hF ha.1 hi hij ⟨hs.1.le, hs.2.1.le⟩ hs.2.2.2.1
      huL huU (hlu.trans hv.1) (hv.2.trans huu),
    upper_root_bounds hF ha.1 hi hij hs.2.2.1.le hs.2.2.2.2.1 hwL hwU
      (hv.2.trans hlw) (huw.trans hv.1)⟩

/-- One finite collection of inequalities certifies every cost in a closed
interval. The area bounds use only the extreme costs. -/
theorem value_and_roots_on_cost_interval {F eta i j cL cU gL gU uL uU wL wU : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcL : 0 < cL) (hi : 0 ≤ i) (hij : i < j)
    (hgL : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < gL)
    (hgLU : gL ≤ gU)
    (hgU : gU < PairArea.curve F eta i j (PairArea.peak eta i j))
    (hareaL : 2 * cU ≤ PairArea.area F eta i j gL)
    (hareaU : PairArea.area F eta i j gU ≤ 2 * cL)
    (huL : uL ∈ Icc 0 (PairArea.peak eta i j))
    (huU : uU ∈ Icc 0 (PairArea.peak eta i j))
    (hwL : PairArea.peak eta i j ≤ wL) (hwU : PairArea.peak eta i j ≤ wU)
    (hlu : PairArea.curve F eta i j uL ≤ gL)
    (huu : gU ≤ PairArea.curve F eta i j uU)
    (hlw : gU ≤ PairArea.curve F eta i j wL)
    (huw : PairArea.curve F eta i j wU ≤ gL) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active F cost i j eta ∧
      PairPremiumRegularity.value F cost i j eta ∈ Icc gL gU ∧
      PairPremiumRegularity.lower F cost i j eta ∈ Icc uL uU ∧
      PairPremiumRegularity.upper F cost i j eta ∈ Icc wL wU := by
  intro cost hcost
  have hc := hcL.trans_le hcost.1
  have hv := value_bounds_of_area hF heta hc hi hij hgL hgLU hgU
    ((mul_le_mul_of_nonneg_left hcost.2 (by norm_num : (0 : ℝ) ≤ 2)).trans hareaL)
    (hareaU.trans (mul_le_mul_of_nonneg_left hcost.1 (by norm_num : (0 : ℝ) ≤ 2)))
  exact ⟨hv.1, hv.2, roots_bounds_of_value_bounds hF hc hi hij hv.1 hv.2
    huL huU hwL hwU hlu huu hlw huw⟩

/-- A signed area over any positive trial interval is a lower bound for the
actual positive-part area, in either premium regime. -/
theorem bandArea_le_area {F eta i j g a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hg : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < g)
    (ha : 0 < a) (hab : a ≤ b) :
    PairArea.bandArea F eta i j a b g ≤ PairArea.area F eta i j g := by
  by_cases hm : eta < (i + j) / 2
  · rw [PairCost.max_meanReward_eq_left hij hm] at hg
    exact PairArea.bandArea_le_area hF heta hij hm hg.le ha hab
  · rw [HighPremiumArea.max_meanReward_eq_right hij (le_of_not_gt hm)] at hg
    exact HighPremiumArea.bandArea_le_area hF heta hi hij (le_of_not_gt hm) hg ha hab

/-- An upper bound requiring only a fixed interval and four endpoint signs.
The curve lies below `g` outside `[a,b]` and above `g0` inside it, so the
positive-part area at `g` is bounded by the signed band area at `g0`.
In numerical use all of `a`, `b`, `g0`, and `g` may be rational. -/
theorem area_le_bandArea {F eta i j g0 g a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (ha : 0 < a) (hap : a ≤ PairArea.peak eta i j)
    (hpb : PairArea.peak eta i j ≤ b) (hg0 : g0 ≤ g)
    (hal : g0 ≤ PairArea.curve F eta i j a)
    (hau : PairArea.curve F eta i j a ≤ g)
    (hbl : g0 ≤ PairArea.curve F eta i j b)
    (hbu : PairArea.curve F eta i j b ≤ g) :
    PairArea.area F eta i j g ≤ PairArea.bandArea F eta i j a b g0 := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hab := hap.trans hpb
  have hmono := (PairArea.curve_strictMonoOn hF heta hij hm).monotoneOn
  have hanti := (PairArea.curve_strictAntiOn hF heta hij hm).antitoneOn
  have hsupport : PairArea.area F eta i j g =
      ∫ x in a..b, PairArea.areaDensity F eta i j g x := by
    have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans hx.1
    unfold PairArea.area
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
    · exact (intervalIntegral.integral_of_le hab).symm
    · intro x hx
      have hxg : PairArea.curve F eta i j x ≤ g := by
        rcases le_or_gt x a with hxa | hax
        · exact (hmono ⟨hx.1.le, hxa.trans hap⟩ ⟨ha.le, hap⟩ hxa).trans hau
        · have hbx : b < x := lt_of_not_ge fun hxb => hx.2 ⟨hax, hxb⟩
          exact (hanti hpb (hpb.trans hbx.le) hbx.le).trans hbu
      simp only [PairArea.areaDensity, max_eq_right (sub_nonpos.mpr hxg), zero_div]
  rw [hsupport]
  have hint : IntervalIntegrable (PairArea.areaDensity F eta i j g) volume a b :=
    ((PairArea.areaDensity_continuousOn hF eta i j g).mono
      (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  apply intervalIntegral.integral_mono_on hab hint (PairArea.bandArea_integrable hF ha hab eta i j g0)
  intro x hx
  have hlow : g0 ≤ PairArea.curve F eta i j x := by
    rcases le_total x (PairArea.peak eta i j) with hxp | hpx
    · exact hal.trans (hmono ⟨ha.le, hap⟩ ⟨(ha.trans_le hx.1).le, hxp⟩ hx.1)
    · exact hbl.trans (hanti hpx hpb hx.2)
  exact div_le_div_of_nonneg_right
    (max_le (sub_le_sub_left hg0 _) (sub_nonneg.mpr hlow))
    (GreenPoisson.flux_pos hF (ha.trans_le hx.1)).le

/-- Direct finite-band certificate for the actual value. The two integral
inequalities can be supplied by rational Taylor/logarithm enclosures; exact
superlevel roots and the whole-halfline area are absent from the premises. -/
theorem value_bounds_of_bandAreas {F eta cost i j gL gU g0 aL bL aU bU : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hgL : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < gL)
    (hgLU : gL ≤ gU)
    (hgU : gU < PairArea.curve F eta i j (PairArea.peak eta i j))
    (haL : 0 < aL) (habL : aL ≤ bL)
    (haU : 0 < aU) (haUp : aU ≤ PairArea.peak eta i j)
    (hpbU : PairArea.peak eta i j ≤ bU) (hg0 : g0 ≤ gU)
    (hal : g0 ≤ PairArea.curve F eta i j aU)
    (hau : PairArea.curve F eta i j aU ≤ gU)
    (hbl : g0 ≤ PairArea.curve F eta i j bU)
    (hbu : PairArea.curve F eta i j bU ≤ gU)
    (hbandL : 2 * cost ≤ PairArea.bandArea F eta i j aL bL gL)
    (hbandU : PairArea.bandArea F eta i j aU bU g0 ≤ 2 * cost) :
    PairPremiumRegularity.Active F cost i j eta ∧
      PairPremiumRegularity.value F cost i j eta ∈ Icc gL gU :=
  value_bounds_of_area hF heta hc hi hij hgL hgLU hgU
    (hbandL.trans (bandArea_le_area hF heta hi hij hgL haL habL))
    ((area_le_bandArea hF heta hi hij haU haUp hpbU hg0 hal hau hbl hbu).trans hbandU)

end ItoPort.CertifiedPairBrackets
