import Switching.ActivePairHuber
import Switching.PairRootChart
import Switching.ContactArea
import Switching.PairPremiumRegularity

/-!
# Smooth local premium charts of the actual active pair value
Actual simple-root charts and the area equation construct the value chart.
No smooth optimal-value or endpoint trajectory is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.PairValueChart
open Switching Set Filter
open scoped Topology ContDiff

/-- Joint smoothness of the actual area primitive along any smooth positive chart. -/
theorem primitive_contDiffAt {F eta g : ℝ} {r : ℝ × ℝ → ℝ}
    (hF : 1 < F) (hr : 0 < r (eta, g)) (hc : ContDiffAt ℝ ∞ r (eta, g)) (i j : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ContactArea.curvePrimitive F p.1 i j p.2 (r p))
      (eta, g) := by
  have hE := (ContactArea.E_contDiffAt hF hr).comp (eta, g) hc
  have hA := (ContactArea.A_contDiffAt hF hr).comp (eta, g) hc
  have he : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1) (eta, g) := contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2) (eta, g) := contDiffAt_snd
  unfold ContactArea.curvePrimitive PairCost.meanReward
  exact ((((he.mul contDiffAt_const).sub contDiffAt_const).sub hg).mul hE).add
    ((contDiffAt_const.mul (he.sub contDiffAt_const)).mul hA) |>.add
      (contDiffAt_const.mul hc)

/-- Moving-root terms cancel in the gain derivative of the actual primitive. -/
theorem primitive_gain_hasDerivAt {F eta g i j d : ℝ} {r : ℝ → ℝ}
    (hF : 1 < F) (hr : 0 < r g) (hd : HasDerivAt r d g)
    (he : PairArea.curve F eta i j (r g) = g) :
    HasDerivAt (fun z => ContactArea.curvePrimitive F eta i j z (r z))
      (-ContactArea.E F (r g)) g := by
  have hb := (ContactArea.curvePrimitive_hasDerivAt hF hr eta i j g).comp g hd
  rw [he, sub_self, zero_div, zero_mul] at hb
  have hE := (ContactArea.E_hasDerivAt hF hr).comp g hd
  have h := hb.add (((hasDerivAt_id g).const_sub g).mul hE)
  convert h using 1
  · funext z
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    unfold ContactArea.curvePrimitive
    ring
  · simp

/-- At every actual active band, gain and endpoint charts smooth at the base point
solve the original equations on one premium neighborhood. -/
theorem exists_smooth_band {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    ∃ gain lower upper : ℝ → ℝ,
      gain eta = g ∧ lower eta = u ∧ upper eta = w ∧
      ContDiffAt ℝ ∞ gain eta ∧ ContDiffAt ℝ ∞ lower eta ∧ ContDiffAt ℝ ∞ upper eta ∧
      ∀ᶠ e in 𝓝 eta, ActivePairHuber.Band F e cost i j (gain e) (lower e) (upper e) := by
  obtain ⟨l, hl, hcl, hel, _⟩ := PairRootChart.exists_root_chart_of_ne_peak hb.parameter
    hb.labels hb.midpoint hb.lower_pos hb.lower_lt_peak.ne hb.lower_root
  obtain ⟨r, hr, hcr, her, _⟩ := PairRootChart.exists_root_chart_of_ne_peak hb.parameter
    hb.labels hb.midpoint hb.upper_pos hb.peak_lt_upper.ne' hb.upper_root
  let area : ℝ × ℝ → ℝ := fun p =>
    ContactArea.curvePrimitive F p.1 i j p.2 (r p) -
      ContactArea.curvePrimitive F p.1 i j p.2 (l p)
  have hca : ContDiffAt ℝ ∞ area (eta, g) :=
    (primitive_contDiffAt hb.parameter (by simpa only [hr] using hb.upper_pos) hcr i j).sub
      (primitive_contDiffAt hb.parameter (by simpa only [hl] using hb.lower_pos) hcl i j)
  have harea : area (eta, g) = 2 * cost := by
    dsimp [area]
    rw [hr, hl, ← ContactArea.bandArea_eq_primitive hb.parameter hb.lower_pos hb.upper_pos]
    exact hb.bandArea_eq
  have hdl : DifferentiableAt ℝ (fun z => l (eta, z)) g :=
    (hcl.differentiableAt (by simp)).comp g ((differentiableAt_const eta).prodMk differentiableAt_id)
  have hdr : DifferentiableAt ℝ (fun z => r (eta, z)) g :=
    (hcr.differentiableAt (by simp)).comp g ((differentiableAt_const eta).prodMk differentiableAt_id)
  have hda : HasDerivAt (fun z => area (eta, z)) (-CycleNumerator.duration F u w) g := by
    have h := (primitive_gain_hasDerivAt hb.parameter
      (by simpa only [hr] using hb.upper_pos) hdr.hasDerivAt
      (by simpa only [hr] using hb.upper_root)).sub
      (primitive_gain_hasDerivAt hb.parameter
        (by simpa only [hl] using hb.lower_pos) hdl.hasDerivAt
        (by simpa only [hl] using hb.lower_root))
    convert h using 1
    rw [hr, hl, ← ContactArea.E_sub_eq_duration hb.parameter hb.lower_pos hb.upper_pos]
    ring
  have hpartial : fderiv ℝ area (eta, g) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (-CycleNumerator.duration F u w) • ContinuousLinearMap.id ℝ ℝ := by
    have hd := (hca.differentiableAt (by simp)).hasFDerivAt.comp g
      (hasFDerivAt_prodMk_right eta g)
    have he := hd.unique hda.hasFDerivAt
    calc
      _ = (1 : ℝ →L[ℝ] ℝ).smulRight (-CycleNumerator.duration F u w) := he
      _ = _ := by ext; simp [mul_comm]
  have hJ : CycleNumerator.duration F u w ≠ 0 :=
    (CycleNumerator.duration_pos hb.parameter hb.lower_pos hb.ordered).ne'
  have hinv : (fderiv ℝ area (eta, g) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (-CycleNumerator.duration F u w)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext; simp [hJ]
    · ext; simp [hJ]
  let gain := hca.implicitFunction (by simp) hinv
  have hg : gain eta = g := hca.implicitFunction_apply_self (by simp) hinv
  have hcg : ContDiffAt ℝ ∞ gain eta := hca.contDiffAt_implicitFunction (by simp) hinv
  have hearea : ∀ᶠ e in 𝓝 eta, area (e, gain e) = 2 * cost := by
    have he := hca.eventually_apply_implicitFunction (by simp) hinv
    simpa only [harea] using he
  have hmap : ContDiffAt ℝ ∞ (fun e => (e, gain e)) eta := contDiffAt_id.prodMk hcg
  have hmaplim : Tendsto (fun e => (e, gain e)) (𝓝 eta) (𝓝 (eta, g)) := by
    simpa only [hg] using hmap.continuousAt.tendsto
  have hcl' : ContDiffAt ℝ ∞ (fun e => l (e, gain e)) eta := by
    have hh : ContDiffAt ℝ ∞ l (eta, gain eta) := by simpa only [hg] using hcl
    exact hh.comp eta hmap
  have hcr' : ContDiffAt ℝ ∞ (fun e => r (e, gain e)) eta := by
    have hh : ContDiffAt ℝ ∞ r (eta, gain eta) := by simpa only [hg] using hcr
    exact hh.comp eta hmap
  refine ⟨gain, (fun e => l (e, gain e)), (fun e => r (e, gain e)), hg,
    by simpa only [hg] using hl, by simpa only [hg] using hr, hcg, hcl', hcr', ?_⟩
  have hpeak : ContinuousAt (fun e => PairArea.peak e i j) eta :=
    (PairPremiumRegularity.peak_continuous i j).continuousAt
  have hlow : ∀ᶠ e in 𝓝 eta, l (e, gain e) < PairArea.peak e i j :=
    hcl'.continuousAt.eventually_lt hpeak (by simpa only [hg, hl] using hb.lower_lt_peak)
  have hupp : ∀ᶠ e in 𝓝 eta, PairArea.peak e i j < r (e, gain e) :=
    hpeak.eventually_lt hcr'.continuousAt (by simpa only [hg, hr] using hb.peak_lt_upper)
  filter_upwards [hmaplim.eventually hel, hmaplim.eventually her, hlow, hupp,
    hearea, eventually_gt_nhds hb.premium] with e hel her hlow hupp harea hepos
  refine ⟨hb.parameter, hepos, hb.cost_pos, hb.labels, hb.midpoint,
    hel.1, hlow, hupp, hel.2, her.2, ?_⟩
  rw [PairArea.area_eq_bandArea_of_roots hb.parameter hepos hb.labels hb.midpoint
    hel.1 hlow hupp hel.2 her.2,
    ContactArea.bandArea_eq_primitive hb.parameter hel.1 her.1]
  exact harea

/-- The original optimal measure value itself is smooth at every active band. -/
theorem value_contDiffAt_of_band {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    ContDiffAt ℝ ∞ (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost) eta := by
  obtain ⟨gain, lower, upper, _, _, _, hc, _, _, he⟩ := exists_smooth_band hb
  apply hc.congr_of_eventuallyEq
  filter_upwards [he] with e h
  exact ActivePairMeasureValue.value_eq_of_roots h.parameter h.premium h.labels h.midpoint
    h.lower_pos h.lower_lt_peak h.peak_lt_upper h.lower_root h.upper_root h.area_eq

/-- Activity supplies every band/chart premise; this is actual value smoothness. -/
theorem value_contDiffAt {F eta cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) :
    ContDiffAt ℝ ∞ (PairPremiumRegularity.value F cost i j) eta := by
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq, harea⟩ :=
    PairPremiumRegularity.exists_roots hF hc hi hij ha
  exact value_contDiffAt_of_band ⟨hF, ha.1, hc, hij, by linarith, hu, hup, hpw, hueq, hweq, harea⟩

/-- The original value is smooth throughout its open active parameter set. -/
theorem value_contDiffOn_active {F cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j) :
    ContDiffOn ℝ ∞ (PairPremiumRegularity.value F cost i j)
      {eta | PairPremiumRegularity.Active F cost i j eta} := by
  intro eta ha
  exact (value_contDiffAt hF hc hi hij ha).contDiffWithinAt

end ItoPort.PairValueChart
