import ItoPort.CanonicalContactGeometry
import ItoPort.CanonicalMiddleRegularity

/-!
# Propagation of the canonical upper switching bound

The deterministic core makes every analytic input explicit: unimodal weighted
slopes, endpoint smooth fit, the active outer-band inequality, and the actual
interior derivative formulas. No location of a violating point is assumed.
The two-tail argument then localizes any strict upper-obstacle violation.
-/

noncomputable section
namespace ItoPort.CanonicalViolationLocalization
open Set Filter
open scoped Topology

/-- A unimodal function lies above the smaller endpoint value. -/
theorem min_le_of_unimodal {f : ℝ → ℝ} {p a b x : ℝ}
    (hup : MonotoneOn f (Icc 0 p)) (hdown : AntitoneOn f (Ici p))
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) : min (f a) (f b) ≤ f x := by
  by_cases hxp : x ≤ p
  · exact (min_le_left _ _).trans (hup ⟨ha, hax.trans hxp⟩ ⟨ha.trans hax, hxp⟩ hax)
  · exact (min_le_right _ _).trans (hdown (le_of_not_ge hxp)
      ((le_of_not_ge hxp).trans hxb) hxb)

/-- If a level set starts on the increasing branch, dropping below that level
has already passed the peak, so the entire remaining tail stays below it. -/
theorem below_level_right {f : ℝ → ℝ} {p gamma a k : ℝ}
    (hup : MonotoneOn f (Icc 0 p)) (hdown : AntitoneOn f (Ici p))
    (hgamma : 0 ≤ gamma) (hgp : gamma ≤ p) (hga : gamma ≤ a)
    (hlevel : f gamma = k) (ha : f a < k) : ∀ x, a ≤ x → f x < k := by
  have hpa : p < a := by
    by_contra hnot
    have hh := hup ⟨hgamma, hgp⟩ ⟨hgamma.trans hga, le_of_not_gt hnot⟩ hga
    rw [hlevel] at hh
    exact (not_lt_of_ge hh) ha
  intro x hx
  exact (hdown hpa.le (hpa.le.trans hx) hx).trans_lt ha

/-- The symmetric consequence for a level set ending on the decreasing branch. -/
theorem below_level_left {f : ℝ → ℝ} {p beta b k : ℝ}
    (hup : MonotoneOn f (Icc 0 p)) (hdown : AntitoneOn f (Ici p))
    (hpb : p ≤ beta) (hbb : b ≤ beta) (hlevel : f beta = k)
    (hb : f b < k) : ∀ x, 0 ≤ x → x ≤ b → f x < k := by
  have hbp : b < p := by
    by_contra hnot
    have hh := hdown (le_of_not_gt hnot) hpb hbb
    rw [hlevel] at hh
    exact (not_lt_of_ge hh) hb
  intro x hx hxb
  exact (hup ⟨hx, hxb.trans hbp.le⟩ ⟨hx.trans hxb, hbp.le⟩ hxb).trans_lt hb

private theorem mono_Icc {f d : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hs : ∀ x ∈ Ioo a b, 0 ≤ d x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
  · intro x hx
    exact (hd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
  · simpa only [interior_Icc] using hs

private theorem anti_Icc {f d : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hs : ∀ x ∈ Ioo a b, d x ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
  · intro x hx
    exact (hd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
  · simpa only [interior_Icc] using hs

/-- Transparent deterministic data for the two-tail argument. `K` and `G`
are the two weighted slopes, `q` the positive flux, and `H` the middle bias.
The contact and derivative fields are local analytic identities, not upper
switching bounds or localization conclusions. -/
structure Data (H Ur Uj K G q : ℝ → ℝ) (gamma beta a b pK pG cost g k : ℝ) : Prop where
  cost_nonneg : 0 ≤ cost
  gamma_nonneg : 0 ≤ gamma
  a_pos : 0 < a
  a_lt_b : a < b
  a_lt_beta : a < beta
  gamma_lt_b : gamma < b
  gamma_le_peak : gamma ≤ pK
  peak_le_beta : pG ≤ beta
  K_increasing : MonotoneOn K (Icc 0 pK)
  K_decreasing : AntitoneOn K (Ici pK)
  G_increasing : MonotoneOn G (Icc 0 pG)
  G_decreasing : AntitoneOn G (Ici pG)
  K_contact : K gamma = k
  G_contact : G beta = g - k
  band_curve : ∀ x ∈ Icc a b, g ≤ K x + G x
  flux_pos : ∀ x, 0 < x → 0 < q x
  H_continuous : ContinuousOn H (Ioi 0)
  Ur_continuous : ContinuousOn Ur (Ioi 0)
  Uj_continuous : ContinuousOn Uj (Ioi 0)
  left_contact : ∀ x, 0 < x → x ≤ gamma → H x = Uj x - cost
  right_contact : ∀ x, 0 < x → beta ≤ x → H x = Ur x - cost
  interior_strict : ∀ x, 0 < x → gamma < x → x < beta → max (Ur x) (Uj x) - cost < H x
  outer_left : Uj a - Ur a = cost
  outer_right : Ur b - Uj b = cost
  left_derivative : ∀ x, 0 < x → gamma < x → x < beta → x < b →
    HasDerivAt (fun y => H y - Uj y) ((K x - k) / q x) x
  right_derivative : ∀ x, 0 < x → gamma < x → x < beta → a < x →
    HasDerivAt (fun y => H y - Ur y) ((g - k - G x) / q x) x

namespace Data
variable {H Ur Uj K G q : ℝ → ℝ} {gamma beta a b pK pG cost g k : ℝ}
variable (D : Data H Ur Uj K G q gamma beta a b pK pG cost g k)
include D

/-- Bounds at the two outer switching endpoints force the favorable left
weighted-slope inequality whenever the middle continuation reaches left of `a`. -/
theorem left_slope_at_a (ha : H a ≤ Uj a) (_hb : H b ≤ Ur b) (hga : gamma < a) :
    k ≤ K a := by
  by_contra hnot
  have hK := below_level_right D.K_increasing D.K_decreasing D.gamma_nonneg
    D.gamma_le_peak hga.le D.K_contact (lt_of_not_ge hnot)
  have hbb : b < beta := by
    by_contra hnot
    have hband := D.band_curve beta ⟨D.a_lt_beta.le, le_of_not_gt hnot⟩
    have hk := hK beta D.a_lt_beta.le
    rw [D.G_contact] at hband
    linarith
  have hanti : AntitoneOn (fun y => H y - Uj y) (Icc a b) := by
    apply anti_Icc ((D.H_continuous.sub D.Uj_continuous).mono
      (fun x hx => D.a_pos.trans_le hx.1))
    · intro x hx
      exact D.left_derivative x (D.a_pos.trans hx.1) (hga.trans hx.1)
        (hx.2.trans hbb) hx.2
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hK x hx.1.le).le)
        (D.flux_pos x (D.a_pos.trans hx.1)).le
  have hdiff := hanti ⟨le_rfl, D.a_lt_b.le⟩ ⟨D.a_lt_b.le, le_rfl⟩ D.a_lt_b.le
  have hstrict := D.interior_strict b (D.a_pos.trans D.a_lt_b) D.gamma_lt_b hbb
  have hmax := le_max_left (Ur b) (Uj b)
  have hright := D.outer_right
  linarith

/-- The symmetric favorable weighted-slope inequality at the upper outer endpoint. -/
theorem right_slope_at_b (_ha : H a ≤ Uj a) (hb : H b ≤ Ur b) (hbb : b < beta) :
    g - k ≤ G b := by
  by_contra hnot
  have hG := below_level_left D.G_increasing D.G_decreasing D.peak_le_beta
    hbb.le D.G_contact (lt_of_not_ge hnot)
  have hga : gamma < a := by
    by_contra hnot
    have hag : a ≤ gamma := le_of_not_gt hnot
    have hband := D.band_curve gamma ⟨hag, D.gamma_lt_b.le⟩
    have hg := hG gamma D.gamma_nonneg D.gamma_lt_b.le
    rw [D.K_contact] at hband
    linarith
  have hmono : MonotoneOn (fun y => H y - Ur y) (Icc a b) := by
    apply mono_Icc ((D.H_continuous.sub D.Ur_continuous).mono
      (fun x hx => D.a_pos.trans_le hx.1))
    · intro x hx
      exact D.right_derivative x (D.a_pos.trans hx.1) (hga.trans hx.1)
        (hx.2.trans hbb) hx.1
    · intro x hx
      exact div_nonneg (sub_nonneg.mpr (hG x (D.a_pos.trans hx.1).le hx.2.le).le)
        (D.flux_pos x (D.a_pos.trans hx.1)).le
  have hdiff := hmono ⟨le_rfl, D.a_lt_b.le⟩ ⟨D.a_lt_b.le, le_rfl⟩ D.a_lt_b.le
  have hstrict := D.interior_strict a D.a_pos hga D.a_lt_beta
  have hmax := le_max_right (Ur a) (Uj a)
  have hleft := D.outer_left
  linarith

/-- The upper obstacle on the outer band propagates to the entire left tail. -/
theorem propagate_left (ha : H a ≤ Uj a) (hb : H b ≤ Ur b)
    {x : ℝ} (hx : 0 < x) (hxa : x ≤ a) : H x ≤ Uj x := by
  by_cases hxg : x ≤ gamma
  · rw [D.left_contact x hx hxg]
    linarith [D.cost_nonneg]
  have hgx : gamma < x := lt_of_not_ge hxg
  have hKa := D.left_slope_at_a ha hb (hgx.trans_le hxa)
  have hmono : MonotoneOn (fun y => H y - Uj y) (Icc x a) := by
    apply mono_Icc ((D.H_continuous.sub D.Uj_continuous).mono (fun y hy => hx.trans_le hy.1))
    · intro y hy
      exact D.left_derivative y (hx.trans hy.1) (hgx.trans hy.1)
        (hy.2.trans D.a_lt_beta) (hy.2.trans D.a_lt_b)
    · intro y hy
      have hmin := min_le_of_unimodal D.K_increasing D.K_decreasing D.gamma_nonneg
        (hgx.trans hy.1).le hy.2.le
      rw [D.K_contact, min_eq_left hKa] at hmin
      exact div_nonneg (sub_nonneg.mpr hmin) (D.flux_pos y (hx.trans hy.1)).le
  have hdiff := hmono ⟨le_rfl, hxa⟩ ⟨hxa, le_rfl⟩ hxa
  linarith

/-- The upper obstacle on the outer band propagates to the entire right tail. -/
theorem propagate_right (ha : H a ≤ Uj a) (hb : H b ≤ Ur b)
    {x : ℝ} (hx : b ≤ x) : H x ≤ Ur x := by
  have hx0 : 0 < x := (D.a_pos.trans D.a_lt_b).trans_le hx
  by_cases hbx : beta ≤ x
  · rw [D.right_contact x hx0 hbx]
    linarith [D.cost_nonneg]
  have hxb : x < beta := lt_of_not_ge hbx
  have hGb := D.right_slope_at_b ha hb (hx.trans_lt hxb)
  have hanti : AntitoneOn (fun y => H y - Ur y) (Icc b x) := by
    apply anti_Icc ((D.H_continuous.sub D.Ur_continuous).mono
      (fun y hy => (D.a_pos.trans D.a_lt_b).trans_le hy.1))
    · intro y hy
      exact D.right_derivative y ((D.a_pos.trans D.a_lt_b).trans hy.1)
        (D.gamma_lt_b.trans hy.1) (hy.2.trans hxb) (D.a_lt_b.trans hy.1)
    · intro y hy
      have hmin := min_le_of_unimodal D.G_increasing D.G_decreasing
        (D.a_pos.trans D.a_lt_b).le hy.1.le (hy.2.trans hxb).le
      rw [D.G_contact, min_eq_right hGb] at hmin
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmin)
        (D.flux_pos y ((D.a_pos.trans D.a_lt_b).trans hy.1)).le
  have hdiff := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

/-- The bound on the closed outer band implies the global upper switching
bound. The saturated outer differences are actual tail identities. -/
theorem upper_bound_of_band
    (hleft : ∀ x, 0 < x → x ≤ a → Uj x - Ur x = cost)
    (hright : ∀ x, b ≤ x → Ur x - Uj x = cost)
    (hband : ∀ x ∈ Icc a b, H x ≤ min (Ur x) (Uj x) + cost) :
    ∀ x, 0 < x → H x ≤ min (Ur x) (Uj x) + cost := by
  have ha : H a ≤ Uj a := by
    have hh := hband a ⟨le_rfl, D.a_lt_b.le⟩
    have hm := min_le_left (Ur a) (Uj a)
    linarith [D.outer_left]
  have hb : H b ≤ Ur b := by
    have hh := hband b ⟨D.a_lt_b.le, le_rfl⟩
    have hm := min_le_right (Ur b) (Uj b)
    linarith [D.outer_right]
  intro x hx
  by_cases hxa : x ≤ a
  · have hh := D.propagate_left ha hb hx hxa
    have he := hleft x hx hxa
    rw [min_eq_left (show Ur x ≤ Uj x by linarith [D.cost_nonneg])]
    linarith
  by_cases hbx : b ≤ x
  · have hh := D.propagate_right ha hb hbx
    have he := hright x hbx
    rw [min_eq_right (show Uj x ≤ Ur x by linarith [D.cost_nonneg])]
    linarith
  exact hband x ⟨(lt_of_not_ge hxa).le, (lt_of_not_ge hbx).le⟩

/-- Any strict upper-obstacle violation has a strict witness in the
intersection of the open outer band and the actual middle continuation
interval. The witness location follows from propagation and continuity. -/
theorem exists_interior_violation
    (hleft : ∀ x, 0 < x → x ≤ a → Uj x - Ur x = cost)
    (hright : ∀ x, b ≤ x → Ur x - Uj x = cost)
    (hstrip : ∀ x, 0 < x → |Ur x - Uj x| ≤ cost)
    (hviol : ∃ x, 0 < x ∧ min (Ur x) (Uj x) + cost < H x) :
    ∃ z, a < z ∧ z < b ∧ gamma < z ∧ z < beta ∧
      min (Ur z) (Uj z) + cost < H z := by
  have hz : ∃ z ∈ Ioo a b, min (Ur z) (Uj z) + cost < H z := by
    by_contra hn
    have hsafe : ∀ z ∈ Ioo a b, H z ≤ min (Ur z) (Uj z) + cost := by
      intro z hz
      exact le_of_not_gt (fun hh => hn ⟨z, hz, hh⟩)
    have hclosed : ∀ z ∈ Icc a b, H z ≤ min (Ur z) (Uj z) + cost := by
      have hsub : closure (Ioo a b) ⊆ Ioi (0 : ℝ) := by
        rw [closure_Ioo D.a_lt_b.ne]
        exact fun z hz => D.a_pos.trans_le hz.1
      intro z hz
      exact le_on_closure hsafe (D.H_continuous.mono hsub)
        (((D.Ur_continuous.inf D.Uj_continuous).add continuousOn_const).mono hsub)
        (by rwa [closure_Ioo D.a_lt_b.ne])
    obtain ⟨x, hx, hv⟩ := hviol
    exact (not_lt_of_ge (D.upper_bound_of_band hleft hright hclosed x hx)) hv
  obtain ⟨z, hz, hv⟩ := hz
  have hz0 := D.a_pos.trans hz.1
  have habs := abs_le.mp (hstrip z hz0)
  have hgamma : gamma < z := by
    by_contra hn
    have he := D.left_contact z hz0 (le_of_not_gt hn)
    have hh : H z ≤ min (Ur z) (Uj z) := by
      apply le_min <;> linarith [D.cost_nonneg]
    linarith [D.cost_nonneg]
  have hbeta : z < beta := by
    by_contra hn
    have he := D.right_contact z hz0 (le_of_not_gt hn)
    have hh : H z ≤ min (Ur z) (Uj z) := by
      apply le_min <;> linarith [D.cost_nonneg]
    linarith [D.cost_nonneg]
  exact ⟨z, hz.1, hz.2, hgamma, hbeta, hv⟩

end Data
open Switching CanonicalObstacleShape

/-- Tail saturation and the global strip are identities of the actual outer
pair biases, including arbitrary states outside the active band. -/
theorem outer_facts {F eta cost r j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Continuous (lower F eta cost r j) ∧ Continuous (upper F eta cost r j) ∧
      (∀ x, x ≤ PairPremiumRegularity.lower F cost r j eta →
        upper F eta cost r j x - lower F eta cost r j x = cost) ∧
      (∀ x, PairPremiumRegularity.upper F cost r j eta ≤ x →
        lower F eta cost r j x - upper F eta cost r j x = cost) ∧
      (∀ x, |lower F eta cost r j x - upper F eta cost r j x| ≤ cost) := by
  obtain ⟨ha, hap, hpb, hra, hrb, harea⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hab := hap.trans hpb
  have hm : 0 < (r + j) / 2 := by linarith
  rw [PairArea.area_eq_bandArea_of_roots hF hactive.1 hrj hm ha hap hpb hra hrb] at harea
  refine ⟨(ActivePairBias.lowerBias_C1 hF ha hra cost).continuous,
    (ActivePairBias.upperBias_C1 hF (ha.trans hab) hrb).continuous, ?_, ?_, ?_⟩
  · intro x hx
    exact ActivePairBias.difference_eq_cost_of_le ha hab.le hx
  · intro x hx
    have he := ActivePairBias.difference_eq_right_endpoint_of_ge
      (cost := cost) hF ha hab hra hrb hx
    rw [ActivePairBias.difference_right_endpoint hF ha hab hra hrb harea] at he
    change upper F eta cost r j x - lower F eta cost r j x = -cost at he
    linarith
  · intro x
    have hs := ActivePairBias.difference_mem_strip hF hactive.1 hrj hm ha hap hpb hra hrb harea x
    change -cost ≤ upper F eta cost r j x - lower F eta cost r j x ∧
      upper F eta cost r j x - lower F eta cost r j x ≤ cost at hs
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- An actual interior derivative, combined with the actual upper outer bias,
gives the left gap derivative without postulating any gap monotonicity. -/
theorem left_gap_hasDerivAt {F eta cost r i j x m : ℝ} {H : ℝ → ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (hx : 0 < x)
    (hxb : x ≤ PairPremiumRegularity.upper F cost r j eta)
    (hH : HasDerivAt H (ActivePairBias.entranceSlope F eta i
      (PairPremiumRegularity.value F cost r j eta) x + m / GreenPoisson.flux F x) x) :
    HasDerivAt (fun y => H y - upper F eta cost r j y)
      ((increment F eta i j x + m) / GreenPoisson.flux F x) x := by
  have hp := particular_hasDerivAt hF hx eta (PairPremiumRegularity.value F cost r j eta) i
  have hu := left_branch_hasDerivAt (i := i) hF hc hr hrj hactive hx hxb
  have he := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at he
  convert! ((hH.sub hp).sub hu).sub_const cost using 1
  · ext y
    simp only [Pi.sub_apply]
    ring
  · simp only [ActivePairBias.entranceSlope, he, leftSlope]
    ring

/-- The corresponding actual derivative against the lower outer bias. -/
theorem right_gap_hasDerivAt {F eta cost r i j x m : ℝ} {H : ℝ → ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (hx : 0 < x)
    (hax : PairPremiumRegularity.lower F cost r j eta ≤ x)
    (hH : HasDerivAt H (ActivePairBias.entranceSlope F eta i
      (PairPremiumRegularity.value F cost r j eta) x + m / GreenPoisson.flux F x) x) :
    HasDerivAt (fun y => H y - lower F eta cost r j y)
      ((PairPremiumRegularity.value F cost r j eta + m - PairArea.curve F eta r i x) /
        GreenPoisson.flux F x) x := by
  have hp := particular_hasDerivAt hF hx eta (PairPremiumRegularity.value F cost r j eta) i
  have hu := right_branch_hasDerivAt (i := i) hF hc hr hrj hactive hx hax
  have he := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at he
  convert! ((hH.sub hp).sub hu).sub_const cost using 1
  · ext y
    simp only [Pi.sub_apply]
    ring
  · simp only [ActivePairBias.entranceSlope, he, rightSlope]
    ring


open CanonicalMiddleRegularity

/-- All hypotheses of the deterministic propagation lemma hold for the
actual canonical middle lift and actual outer pair biases. -/
theorem canonical_data {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (D : IntervalData F eta cost r i j (CanonicalMajorantExistence.majorant hF eta cost r i j))
    (hgamma : D.gamma < min z (PairArea.peak eta i j))
    (hbeta : max z (PairArea.peak eta r i) < D.beta) :
    Data
      (lift F eta (PairPremiumRegularity.value F cost r j eta) i
        (CanonicalMajorantExistence.majorant hF eta cost r i j))
      (lower F eta cost r j) (upper F eta cost r j)
      (increment F eta i j) (PairArea.curve F eta r i) (GreenPoisson.flux F)
      D.gamma D.beta (PairPremiumRegularity.lower F cost r j eta)
      (PairPremiumRegularity.upper F cost r j eta)
      (PairArea.peak eta i j) (PairArea.peak eta r i)
      cost (PairPremiumRegularity.value F cost r j eta) (-D.slope) := by
  have hrj := hri.trans hij
  have hmri : 0 < (r + i) / 2 := by linarith
  have hmij : 0 < (i + j) / 2 := by linarith
  have hmrj : 0 < (r + j) / 2 := by linarith
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hab := hap.trans hpb
  have hz := ha.trans hG.tie_mem.1
  have hgz := hgamma.trans_le (min_le_left _ _)
  have hzb := (le_max_left _ _).trans_lt hbeta
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hD
  have hC := CanonicalMajorantExistence.majorant_concave hF hc hr hri hij hactive hD
  have hdom := CanonicalMajorantExistence.le_majorant hF hc hr hri hij hactive hD
  have hbounded := CanonicalMajorantExistence.majorant_left_bounded hF hc hr hri hij hactive hD
  have hend := lift_endpoint_slopes D hF hc hr hrj hactive hG hz hgz hzb hC hCc hdom
  obtain ⟨hlc, huc, hleft, hright, _⟩ := outer_facts hF hc hr hrj hactive
  refine {
    cost_nonneg := hc.le
    gamma_nonneg := D.gamma_nonneg
    a_pos := ha
    a_lt_b := hab
    a_lt_beta := hG.tie_mem.1.trans hzb
    gamma_lt_b := hgz.trans hG.tie_mem.2
    gamma_le_peak := (hgamma.trans_le (min_le_right _ _)).le
    peak_le_beta := ((le_max_right _ _).trans_lt hbeta).le
    K_increasing := ?_
    K_decreasing := ?_
    G_increasing := (PairArea.curve_strictMonoOn hF hactive.1 hri hmri).monotoneOn
    G_decreasing := (PairArea.curve_strictAntiOn hF hactive.1 hri hmri).antitoneOn
    K_contact := ?_
    G_contact := ?_
    band_curve := ?_
    flux_pos := fun x hx => GreenPoisson.flux_pos hF hx
    H_continuous := ?_
    Ur_continuous := hlc.continuousOn
    Uj_continuous := huc.continuousOn
    left_contact := fun x hx hxg => lift_eq_left D hF hG hgz hdom hx hxg
    right_contact := fun x hx hbx => lift_eq_right D hF hG hzb hdom hx hbx
    interior_strict := ?_
    outer_left := hleft _ le_rfl
    outer_right := hright _ le_rfl
    left_derivative := ?_
    right_derivative := ?_ }
  · intro x hx y hy hxy
    exact sub_le_sub_right ((PairArea.curve_strictMonoOn hF hactive.1 hij hmij).monotoneOn hx hy hxy) _
  · intro x hx y hy hxy
    exact sub_le_sub_right ((PairArea.curve_strictAntiOn hF hactive.1 hij hmij).antitoneOn hx hy hxy) _
  · by_cases hg : D.gamma = 0
    · have hm := slope_zero_of_gamma_zero D hF hg hbounded
      simp only [hg, increment, PairArea.curve_zero, sub_self, hm, neg_zero]
    · have hs := hend.1 (lt_of_le_of_ne D.gamma_nonneg (Ne.symm hg))
      dsimp only [leftSlope] at hs
      linarith
  · have hs := hend.2
    dsimp only [rightSlope] at hs
    linarith
  · intro x hx
    have hband := ActivePairBias.curve_ge_on_band hF hactive.1 hrj hmrj ha hap hpb hra hrb hx.1 hx.2
    have hid := jump_identity F eta (PairPremiumRegularity.value F cost r j eta) r i j x
    dsimp only [rightSlope, leftSlope] at hid
    linarith
  · exact (particular_continuousOn hF _ _ _).add
      (hCc.comp_continuousOn (CIRScaleCoordinate.E_continuousOn hF))
  · intro x hx hgx hxb
    have hn := (D.noncontact x hx).mpr ⟨hgx, hxb⟩
    dsimp only [transformed, obstacle] at hn
    dsimp only [lift]
    linarith
  · intro x hx hgx hxb hxo
    simpa only [sub_neg_eq_add] using left_gap_hasDerivAt hF hc hr hrj hactive hx hxo.le
      (lift_hasDerivAt_interior D hF hx hgx hxb)
  · intro x hx hgx hxb hox
    simpa only [sub_neg_eq_add] using right_gap_hasDerivAt hF hc hr hrj hactive hx hox.le
      (lift_hasDerivAt_interior D hF hx hgx hxb)

/-- The fully analytic localization theorem for any interval data obtained
from the actual canonical least majorant. No local violation or tail
switching inequality is an assumption. -/
theorem exists_localized_violation {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (D : IntervalData F eta cost r i j (CanonicalMajorantExistence.majorant hF eta cost r i j))
    (hgamma : D.gamma < min z (PairArea.peak eta i j))
    (hbeta : max z (PairArea.peak eta r i) < D.beta)
    (hviol : ∃ x, 0 < x ∧ min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
      lift F eta (PairPremiumRegularity.value F cost r j eta) i
        (CanonicalMajorantExistence.majorant hF eta cost r i j) x) :
    ∃ x, PairPremiumRegularity.lower F cost r j eta < x ∧
      x < PairPremiumRegularity.upper F cost r j eta ∧ D.gamma < x ∧ x < D.beta ∧
      min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
        lift F eta (PairPremiumRegularity.value F cost r j eta) i
          (CanonicalMajorantExistence.majorant hF eta cost r i j) x := by
  obtain ⟨_, _, hleft, hright, hstrip⟩ := outer_facts hF hc hr (hri.trans hij) hactive
  exact (canonical_data hF hc hr hri hij hactive hD hG D hgamma hbeta).exists_interior_violation
    (fun x _ hx => hleft x hx) hright (fun x _ => hstrip x) hviol

/-- Parameter-only localization for the actual canonical candidate. The
positive-state noncontact predicate is literal, so this conclusion is
independent of how its already proved endpoints are named. -/
theorem exists_canonical_violation {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hviol : ∃ x, 0 < x ∧ min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
      lift F eta (PairPremiumRegularity.value F cost r j eta) i
        (CanonicalMajorantExistence.majorant hF eta cost r i j) x) :
    ∃ x, 0 < x ∧ PairPremiumRegularity.lower F cost r j eta < x ∧
      x < PairPremiumRegularity.upper F cost r j eta ∧
      transformed F eta cost r i j x < CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) ∧
      min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
        lift F eta (PairPremiumRegularity.value F cost r j eta) i
          (CanonicalMajorantExistence.majorant hF eta cost r i j) x := by
  obtain ⟨z, hG, gamma, beta, m, c, hg0, hgamma, hbeta, hgb, hnon, haff⟩ :=
    CanonicalContactGeometry.exists_canonical_interval hF hc hr hri hij hactive hD
  let D : IntervalData F eta cost r i j (CanonicalMajorantExistence.majorant hF eta cost r i j) :=
    ⟨gamma, beta, m, c, hg0, hgb, hnon, haff⟩
  obtain ⟨x, hax, hxb, hgx, hxbeta, hv⟩ :=
    exists_localized_violation hF hc hr hri hij hactive hD hG D hgamma hbeta hviol
  have hx : 0 < x := (PairPremiumRegularity.roots_spec hF hc hr (hri.trans hij) hactive).1.trans hax
  exact ⟨x, hx, hax, hxb, (D.noncontact x hx).mpr ⟨hgx, hxbeta⟩, hv⟩

/-- The same parameter-only localization for the literal measurable
canonical middle bias used by the stochastic verification modules. -/
theorem middle_violation_localizes {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hviol : ∃ x, 0 < x ∧ min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
      middle hF eta cost r i j x) :
    ∃ x, 0 < x ∧ PairPremiumRegularity.lower F cost r j eta < x ∧
      x < PairPremiumRegularity.upper F cost r j eta ∧
      transformed F eta cost r i j x < CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) ∧
      min (lower F eta cost r j x) (upper F eta cost r j x) + cost < middle hF eta cost r i j x := by
  have hviol' : ∃ x, 0 < x ∧ min (lower F eta cost r j x) (upper F eta cost r j x) + cost <
      lift F eta (PairPremiumRegularity.value F cost r j eta) i
        (CanonicalMajorantExistence.majorant hF eta cost r i j) x := by
    obtain ⟨x, hx, hv⟩ := hviol
    exact ⟨x, hx, by simpa only [middle_positive hF eta cost r i j hx] using hv⟩
  obtain ⟨x, hx, hax, hxb, hn, hv⟩ := exists_canonical_violation hF hc hr hri hij hactive hD hviol'
  exact ⟨x, hx, hax, hxb, hn, by simpa only [middle_positive hF eta cost r i j hx] using hv⟩

end ItoPort.CanonicalViolationLocalization
