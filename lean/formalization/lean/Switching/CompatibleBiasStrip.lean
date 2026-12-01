import Switching.CompatibleBias

/-!
# Switching inequalities for the actual compatible three-label biases

The endpoint and extremum values below are obtained from the actual
oriented areas and derivatives. In particular the outer area is not
assumed equal to twice the switching cost.
-/

noncomputable section
namespace Switching.CompatibleBiasStrip
open Set Filter MeasureTheory CompatibleAreas
open scoped Topology

theorem roots_straddle_peak {F eta i j g u v : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (huv : u < v)
    (hu_root : PairArea.curve F eta i j u = g)
    (hv_root : PairArea.curve F eta i j v = g) :
    u < PairArea.peak eta i j ∧ PairArea.peak eta i j < v := by
  constructor
  · by_contra h
    have hpu := le_of_not_gt h
    have hh := PairArea.curve_strictAntiOn hF heta hij hm hpu (hpu.trans huv.le) huv
    rw [hu_root, hv_root] at hh
    exact (lt_irrefl g) hh
  · by_contra h
    have hvp := le_of_not_gt h
    have hh := PairArea.curve_strictMonoOn hF heta hij hm
      ⟨hu.le, huv.le.trans hvp⟩ ⟨(hu.trans huv).le, hvp⟩ huv
    rw [hu_root, hv_root] at hh
    exact (lt_irrefl g) hh

variable {F eta g k gamma a u zeta b beta : ℝ}

theorem outer_peaks (h : RootOrder F eta g k gamma a u zeta b beta) :
    a < PairArea.peak eta 1 3 ∧ PairArea.peak eta 1 3 < b :=
  roots_straddle_peak h.parameter h.premium (by norm_num) (by norm_num)
    h.a_pos h.a_lt_b h.a_root h.b_root

theorem lower_peaks (h : RootOrder F eta g k gamma a u zeta b beta) :
    u < PairArea.peak eta 1 2 ∧ PairArea.peak eta 1 2 < beta :=
  roots_straddle_peak h.parameter h.premium (by norm_num) (by norm_num)
    h.u_pos h.u_lt_beta h.u_root h.beta_root

theorem upper_peaks (h : RootOrder F eta g k gamma a u zeta b beta) :
    gamma < PairArea.peak eta 2 3 ∧ PairArea.peak eta 2 3 < zeta := by
  apply roots_straddle_peak h.parameter h.premium (by norm_num) (by norm_num)
    h.gamma_pos h.gamma_lt_zeta (g := k + PairCost.meanReward eta 2)
  · have hh := h.gamma_root
    unfold middleIncrement at hh
    linarith
  · have hh := h.zeta_root
    unfold middleIncrement at hh
    linarith

theorem curve_le_root_left {F eta i j g u x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hup : u ≤ PairArea.peak eta i j) (hroot : PairArea.curve F eta i j u = g)
    (hx : 0 ≤ x) (hxu : x ≤ u) : PairArea.curve F eta i j x ≤ g := by
  rw [← hroot]
  exact (PairArea.curve_strictMonoOn hF heta hij hm).monotoneOn
    ⟨hx, hxu.trans hup⟩ ⟨hx.trans hxu, hup⟩ hxu

theorem curve_le_root_right {F eta i j g v x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hpv : PairArea.peak eta i j ≤ v) (hroot : PairArea.curve F eta i j v = g)
    (hvx : v ≤ x) : PairArea.curve F eta i j x ≤ g := by
  rw [← hroot]
  exact (PairArea.curve_strictAntiOn hF heta hij hm).antitoneOn hpv (hpv.trans hvx) hvx

def d1 (F eta g k gamma a beta x : ℝ) : ℝ :=
  CompatibleBias.middle F eta g k gamma a beta x - CompatibleBias.lower F eta g k gamma a beta x

def d3 (F eta g k gamma a b beta x : ℝ) : ℝ :=
  CompatibleBias.middle F eta g k gamma a beta x - CompatibleBias.upper F eta g b x

def outerDifference (F eta g k gamma a b beta x : ℝ) : ℝ :=
  CompatibleBias.upper F eta g b x - CompatibleBias.lower F eta g k gamma a beta x

def kernel12 (F eta g k x : ℝ) : ℝ :=
  (PairArea.curve F eta 1 2 x - g + k) / GreenPoisson.flux F x

def kernel23 (F eta k x : ℝ) : ℝ :=
  (middleIncrement F eta x - k) / GreenPoisson.flux F x

theorem d1_C1 (h : RootOrder F eta g k gamma a u zeta b beta) :
    ContDiff ℝ 1 (d1 F eta g k gamma a beta) :=
  (CompatibleBias.middle_C1 h).sub
    (ActivePairBias.lowerBias_C1 h.parameter h.a_pos h.a_root _)

theorem d3_C1 (h : RootOrder F eta g k gamma a u zeta b beta) :
    ContDiff ℝ 1 (d3 F eta g k gamma a b beta) :=
  (CompatibleBias.middle_C1 h).sub
    (ActivePairBias.upperBias_C1 h.parameter h.b_pos h.b_root)

theorem d1_deriv (h : RootOrder F eta g k gamma a u zeta b beta) (x : ℝ) :
    deriv (d1 F eta g k gamma a beta) x =
      deriv (CompatibleBias.middle F eta g k gamma a beta) x - ActivePairBias.slope F eta 1 3 g a x := by
  exact ((CompatibleBias.middle_C1 h).differentiable one_ne_zero x).hasDerivAt.sub
    (ActivePairBias.lowerBias_hasDerivAt h.parameter h.a_pos h.a_root _ x) |>.deriv

theorem d3_deriv (h : RootOrder F eta g k gamma a u zeta b beta) (x : ℝ) :
    deriv (d3 F eta g k gamma a b beta) x =
      deriv (CompatibleBias.middle F eta g k gamma a beta) x - ActivePairBias.slope F eta 1 3 g b x := by
  exact ((CompatibleBias.middle_C1 h).differentiable one_ne_zero x).hasDerivAt.sub
    (ActivePairBias.upperBias_hasDerivAt h.parameter h.b_pos h.b_root x) |>.deriv

theorem middle_deriv_closed (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc gamma beta) :
    deriv (CompatibleBias.middle F eta g k gamma a beta) x = CompatibleBias.middleSlope F eta g k x := by
  rcases hx.1.eq_or_lt with rfl | hγx
  · rw [CompatibleBias.middle_deriv_of_le_gamma h le_rfl, CompatibleBias.slopes_match_gamma h]
  · exact CompatibleBias.middle_deriv_of_between h hγx hx.2

theorem d1_deriv_left (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ gamma) : deriv (d1 F eta g k gamma a beta) x = 0 := by
  rw [d1_deriv h, CompatibleBias.middle_deriv_of_le_gamma h hx]
  simp only [ActivePairBias.slope, ite_eq_left (hx.trans h.gamma_lt_a.le), sub_self]

theorem d3_deriv_left (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ gamma) : deriv (d3 F eta g k gamma a b beta) x = 0 := by
  rw [d3_deriv h, CompatibleBias.middle_deriv_of_le_gamma h hx]
  simp only [ActivePairBias.slope, ite_eq_left (hx.trans (h.gamma_lt_a.trans h.a_lt_b).le), sub_self]

theorem middle_deriv_tail (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta ≤ x) :
    deriv (CompatibleBias.middle F eta g k gamma a beta) x = ActivePairBias.tailSlope F eta 1 g x := by
  rcases hx.eq_or_lt with rfl | hβx
  · rw [middle_deriv_closed h ⟨h.gamma_lt_beta.le, le_rfl⟩, CompatibleBias.slopes_match_beta h]
  · exact CompatibleBias.middle_deriv_of_gt_beta h hβx

theorem d1_deriv_right (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta ≤ x) : deriv (d1 F eta g k gamma a beta) x = 0 := by
  rw [d1_deriv h, middle_deriv_tail h hx,
    ActivePairBias.slope_eq_tail_of_ge h.parameter h.a_pos h.a_root (h.a_lt_beta.le.trans hx), sub_self]

theorem d3_deriv_right (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta ≤ x) : deriv (d3 F eta g k gamma a b beta) x = 0 := by
  rw [d3_deriv h, middle_deriv_tail h hx,
    ActivePairBias.slope_eq_tail_of_ge h.parameter h.b_pos h.b_root (h.b_lt_beta.le.trans hx), sub_self]

theorem d1_deriv_gamma_a (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc gamma a) : deriv (d1 F eta g k gamma a beta) x = kernel23 F eta k x := by
  rw [d1_deriv h, middle_deriv_closed h ⟨hx.1, hx.2.trans h.a_lt_beta.le⟩]
  simp only [ActivePairBias.slope, ite_eq_left hx.2]
  exact CompatibleBias.middleSlope_sub_entrance h.parameter (h.gamma_pos.trans_le hx.1) eta g k

theorem d1_deriv_a_beta (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc a beta) : deriv (d1 F eta g k gamma a beta) x = -kernel12 F eta g k x := by
  rw [d1_deriv h, middle_deriv_closed h ⟨h.gamma_lt_a.le.trans hx.1, hx.2⟩,
    ActivePairBias.slope_eq_tail_of_ge h.parameter h.a_pos h.a_root hx.1,
    CompatibleBias.middleSlope_sub_tail h.parameter (h.a_pos.trans_le hx.1)]
  unfold kernel12
  ring

theorem d3_deriv_gamma_b (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc gamma b) : deriv (d3 F eta g k gamma a b beta) x = kernel23 F eta k x := by
  rw [d3_deriv h, middle_deriv_closed h ⟨hx.1, hx.2.trans h.b_lt_beta.le⟩]
  simp only [ActivePairBias.slope, ite_eq_left hx.2]
  exact CompatibleBias.middleSlope_sub_entrance h.parameter (h.gamma_pos.trans_le hx.1) eta g k

theorem d3_deriv_b_beta (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc b beta) : deriv (d3 F eta g k gamma a b beta) x = -kernel12 F eta g k x := by
  rw [d3_deriv h, middle_deriv_closed h ⟨(h.gamma_lt_a.trans h.a_lt_b).le.trans hx.1, hx.2⟩,
    ActivePairBias.slope_eq_tail_of_ge h.parameter h.b_pos h.b_root hx.1,
    CompatibleBias.middleSlope_sub_tail h.parameter (h.b_pos.trans_le hx.1)]
  unfold kernel12
  ring

theorem integral_deriv_C1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    (∫ x in a..b, deriv f x) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable a b)

theorem eq_endpoint_of_deriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (hz : ∀ x ∈ uIcc a b, deriv f x = 0) : f a = f b := by
  have he := integral_deriv_C1 hf a b
  have hzero : (∫ x in a..b, deriv f x) = 0 := by
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  rw [hzero] at he
  linarith

theorem d1_left_constant (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ gamma) : d1 F eta g k gamma a beta x = d1 F eta g k gamma a beta gamma := by
  apply eq_endpoint_of_deriv_zero (d1_C1 h)
  intro y hy
  rw [uIcc_of_le hx] at hy
  exact d1_deriv_left h hy.2

theorem d3_left_constant (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ gamma) : d3 F eta g k gamma a b beta x = d3 F eta g k gamma a b beta gamma := by
  apply eq_endpoint_of_deriv_zero (d3_C1 h)
  intro y hy
  rw [uIcc_of_le hx] at hy
  exact d3_deriv_left h hy.2

theorem d1_right_constant (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta ≤ x) : d1 F eta g k gamma a beta x = d1 F eta g k gamma a beta beta := by
  apply eq_endpoint_of_deriv_zero (d1_C1 h)
  intro y hy
  rw [uIcc_of_ge hx] at hy
  exact d1_deriv_right h hy.1

theorem d3_right_constant (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta ≤ x) : d3 F eta g k gamma a b beta x = d3 F eta g k gamma a b beta beta := by
  apply eq_endpoint_of_deriv_zero (d3_C1 h)
  intro y hy
  rw [uIcc_of_ge hx] at hy
  exact d3_deriv_right h hy.1

theorem integral_of_deriv_C1 {f f' : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, deriv f x = f' x) :
    (∫ x in a..b, f' x) = f b - f a := by
  rw [← integral_deriv_C1 hf]
  exact intervalIntegral.integral_congr (fun x hx => (hd x hx).symm)

@[simp] theorem d1_beta (F eta g k gamma a beta : ℝ) : d1 F eta g k gamma a beta beta = 0 := by
  simp only [d1, CompatibleBias.middle_beta, sub_self]

theorem d1_gamma (h : RootOrder F eta g k gamma a u zeta b beta) :
    d1 F eta g k gamma a beta gamma = coupling F eta g k gamma a beta := by
  have hga := integral_of_deriv_C1 (d1_C1 h) (a := gamma) (b := a)
    (fun x hx => d1_deriv_gamma_a h (by simpa only [uIcc_of_le h.gamma_lt_a.le] using hx))
  have hab := integral_of_deriv_C1 (d1_C1 h) (a := a) (b := beta)
    (fun x hx => d1_deriv_a_beta h (by simpa only [uIcc_of_le h.a_lt_beta.le] using hx))
  rw [intervalIntegral.integral_neg, d1_beta] at hab
  unfold coupling
  change d1 F eta g k gamma a beta gamma =
    (∫ x in a..beta, kernel12 F eta g k x) + ∫ x in a..gamma, kernel23 F eta k x
  rw [intervalIntegral.integral_symm gamma a]
  linarith

theorem d1_at_u (h : RootOrder F eta g k gamma a u zeta b beta) :
    d1 F eta g k gamma a beta u = area12 F eta g k u beta := by
  have hh := integral_of_deriv_C1 (d1_C1 h) (a := u) (b := beta)
    (fun x hx => d1_deriv_a_beta h (by
      rw [uIcc_of_le h.u_lt_beta.le] at hx
      exact ⟨h.a_lt_u.le.trans hx.1, hx.2⟩))
  rw [intervalIntegral.integral_neg, d1_beta] at hh
  change d1 F eta g k gamma a beta u = ∫ x in u..beta, kernel12 F eta g k x
  linarith

theorem outerDifference_left (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ a) :
    outerDifference F eta g k gamma a b beta x = coupling F eta g k gamma a beta :=
  ActivePairBias.difference_eq_cost_of_le h.a_pos h.a_lt_b.le hx

theorem outerDifference_at_b (h : RootOrder F eta g k gamma a u zeta b beta) :
    outerDifference F eta g k gamma a b beta b =
      coupling F eta g k gamma a beta - area13 F eta g a b := by
  have hh := ActivePairBias.integral_slope_difference h.parameter h.a_pos h.b_pos
    h.a_root h.b_root (coupling F eta g k gamma a beta) a b
  have hi : (∫ x in a..b, ActivePairBias.slope F eta 1 3 g b x -
      ActivePairBias.slope F eta 1 3 g a x) = -area13 F eta g a b := by
    unfold area13
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h.a_lt_b.le] at hx
    dsimp only
    rw [ActivePairBias.slope_difference_on_band h.parameter h.a_pos h.a_root hx.1 hx.2]
    ring
  rw [hi] at hh
  change -area13 F eta g a b = outerDifference F eta g k gamma a b beta b -
    outerDifference F eta g k gamma a b beta a at hh
  rw [outerDifference_left h le_rfl] at hh
  linarith

theorem outerDifference_right (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : b ≤ x) :
    outerDifference F eta g k gamma a b beta x =
      coupling F eta g k gamma a beta - area13 F eta g a b := by
  change ActivePairBias.difference F eta (coupling F eta g k gamma a beta) 1 3 g a b x = _
  rw [ActivePairBias.difference_eq_right_endpoint_of_ge h.parameter h.a_pos h.a_lt_b
    h.a_root h.b_root hx]
  exact outerDifference_at_b h

theorem d3_gamma (h : RootOrder F eta g k gamma a u zeta b beta) :
    d3 F eta g k gamma a b beta gamma = 0 := by
  have he : d3 F eta g k gamma a b beta gamma =
      d1 F eta g k gamma a beta gamma - outerDifference F eta g k gamma a b beta gamma := by
    unfold d3 d1 outerDifference
    ring
  rw [he, d1_gamma h, outerDifference_left h h.gamma_lt_a.le, sub_self]

theorem d3_beta (h : RootOrder F eta g k gamma a u zeta b beta) :
    d3 F eta g k gamma a b beta beta =
      area13 F eta g a b - coupling F eta g k gamma a beta := by
  have he : d3 F eta g k gamma a b beta beta =
      d1 F eta g k gamma a beta beta - outerDifference F eta g k gamma a b beta beta := by
    unfold d3 d1 outerDifference
    ring
  rw [he, d1_beta, outerDifference_right h h.b_lt_beta.le]
  ring

theorem d3_at_zeta (h : RootOrder F eta g k gamma a u zeta b beta) :
    d3 F eta g k gamma a b beta zeta = area23 F eta k gamma zeta := by
  have hh := integral_of_deriv_C1 (d3_C1 h) (a := gamma) (b := zeta)
    (fun x hx => d3_deriv_gamma_b h (by
      rw [uIcc_of_le h.gamma_lt_zeta.le] at hx
      exact ⟨hx.1, hx.2.trans h.zeta_lt_b.le⟩))
  rw [d3_gamma h, sub_zero] at hh
  exact hh.symm

theorem outerDifference_range (h : RootOrder F eta g k gamma a u zeta b beta) (x : ℝ) :
    coupling F eta g k gamma a beta - area13 F eta g a b ≤
      outerDifference F eta g k gamma a b beta x ∧
    outerDifference F eta g k gamma a b beta x ≤ coupling F eta g k gamma a beta := by
  have hant : Antitone (outerDifference F eta g k gamma a b beta) :=
    ActivePairBias.difference_antitone h.parameter h.premium (by norm_num) (by norm_num)
      h.a_pos (outer_peaks h).1 (outer_peaks h).2 h.a_root h.b_root
  constructor
  · by_cases hx : b ≤ x
    · exact (outerDifference_right h hx).ge
    · simpa only [outerDifference_at_b h] using hant (le_of_not_ge hx)
  · by_cases hx : x ≤ a
    · exact (outerDifference_left h hx).le
    · simpa only [outerDifference_left h le_rfl] using hant (le_of_not_ge hx)

theorem kernel12_nonneg (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc u beta) : 0 ≤ kernel12 F eta g k x := by
  have hc := ActivePairBias.curve_ge_on_band h.parameter h.premium (by norm_num : (1 : ℝ) < 2)
    (by norm_num) h.u_pos (lower_peaks h).1 (lower_peaks h).2 h.u_root h.beta_root hx.1 hx.2
  exact div_nonneg (by linarith) (GreenPoisson.flux_pos h.parameter (h.u_pos.trans_le hx.1)).le

theorem kernel12_nonpos_left (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : 0 < x) (hxu : x ≤ u) : kernel12 F eta g k x ≤ 0 := by
  have hc := curve_le_root_left h.parameter h.premium (by norm_num : (1 : ℝ) < 2)
    (by norm_num) (lower_peaks h).1.le h.u_root hx.le hxu
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (GreenPoisson.flux_pos h.parameter hx).le

theorem kernel23_nonneg (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc gamma zeta) : 0 ≤ kernel23 F eta k x := by
  have hg : PairArea.curve F eta 2 3 gamma = k + PairCost.meanReward eta 2 := by
    have he := h.gamma_root; unfold middleIncrement at he; linarith
  have hz : PairArea.curve F eta 2 3 zeta = k + PairCost.meanReward eta 2 := by
    have he := h.zeta_root; unfold middleIncrement at he; linarith
  have hc := ActivePairBias.curve_ge_on_band h.parameter h.premium (by norm_num : (2 : ℝ) < 3)
    (by norm_num) h.gamma_pos (upper_peaks h).1 (upper_peaks h).2 hg hz hx.1 hx.2
  apply div_nonneg _ (GreenPoisson.flux_pos h.parameter (h.gamma_pos.trans_le hx.1)).le
  unfold middleIncrement
  linarith

theorem kernel23_nonpos_right (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : zeta ≤ x) : kernel23 F eta k x ≤ 0 := by
  have hz : PairArea.curve F eta 2 3 zeta = k + PairCost.meanReward eta 2 := by
    have he := h.zeta_root; unfold middleIncrement at he; linarith
  have hc := curve_le_root_right h.parameter h.premium (by norm_num : (2 : ℝ) < 3)
    (by norm_num) (upper_peaks h).2.le hz hx
  apply div_nonpos_of_nonpos_of_nonneg _ (GreenPoisson.flux_pos h.parameter (h.zeta_pos.trans_le hx)).le
  unfold middleIncrement
  linarith

theorem d1_monotone_left (h : RootOrder F eta g k gamma a u zeta b beta) :
    MonotoneOn (d1 F eta g k gamma a beta) (Iic u) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _) (d1_C1 h).continuous.continuousOn
    ((d1_C1 h).differentiable one_ne_zero).differentiableOn
  intro x hx
  rw [interior_Iic] at hx
  by_cases hxγ : x ≤ gamma
  · rw [d1_deriv_left h hxγ]
  · have hγx : gamma < x := lt_of_not_ge hxγ
    by_cases hxa : x ≤ a
    · rw [d1_deriv_gamma_a h ⟨hγx.le, hxa⟩]
      exact kernel23_nonneg h ⟨hγx.le, hxa.trans (h.a_lt_u.trans h.u_lt_zeta).le⟩
    · rw [d1_deriv_a_beta h ⟨le_of_not_ge hxa, hx.le.trans h.u_lt_beta.le⟩]
      exact neg_nonneg.mpr (kernel12_nonpos_left h (h.gamma_pos.trans hγx) hx.le)

theorem d1_antitone_right (h : RootOrder F eta g k gamma a u zeta b beta) :
    AntitoneOn (d1 F eta g k gamma a beta) (Ici u) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (d1_C1 h).continuous.continuousOn
    ((d1_C1 h).differentiable one_ne_zero).differentiableOn
  intro x hx
  rw [interior_Ici] at hx
  by_cases hxβ : beta ≤ x
  · rw [d1_deriv_right h hxβ]
  · rw [d1_deriv_a_beta h ⟨h.a_lt_u.le.trans hx.le, le_of_not_ge hxβ⟩]
    exact neg_nonpos.mpr (kernel12_nonneg h ⟨hx.le, le_of_not_ge hxβ⟩)

theorem d3_monotone_left (h : RootOrder F eta g k gamma a u zeta b beta) :
    MonotoneOn (d3 F eta g k gamma a b beta) (Iic zeta) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _) (d3_C1 h).continuous.continuousOn
    ((d3_C1 h).differentiable one_ne_zero).differentiableOn
  intro x hx
  rw [interior_Iic] at hx
  by_cases hxγ : x ≤ gamma
  · rw [d3_deriv_left h hxγ]
  · rw [d3_deriv_gamma_b h ⟨le_of_not_ge hxγ, hx.le.trans h.zeta_lt_b.le⟩]
    exact kernel23_nonneg h ⟨le_of_not_ge hxγ, hx.le⟩

theorem d3_antitone_right (h : RootOrder F eta g k gamma a u zeta b beta) :
    AntitoneOn (d3 F eta g k gamma a b beta) (Ici zeta) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (d3_C1 h).continuous.continuousOn
    ((d3_C1 h).differentiable one_ne_zero).differentiableOn
  intro x hx
  rw [interior_Ici] at hx
  by_cases hxβ : beta ≤ x
  · rw [d3_deriv_right h hxβ]
  · by_cases hxb : x ≤ b
    · rw [d3_deriv_gamma_b h ⟨h.gamma_lt_zeta.le.trans hx.le, hxb⟩]
      exact kernel23_nonpos_right h hx.le
    · rw [d3_deriv_b_beta h ⟨le_of_not_ge hxb, le_of_not_ge hxβ⟩]
      exact neg_nonpos.mpr (kernel12_nonneg h ⟨h.u_lt_zeta.le.trans hx.le, le_of_not_ge hxβ⟩)

theorem range_of_unimodal_constant_tails {f : ℝ → ℝ} {l p r : ℝ}
    (hlp : l ≤ p) (hpr : p ≤ r)
    (hmono : MonotoneOn f (Iic p)) (hanti : AntitoneOn f (Ici p))
    (hl : ∀ x, x ≤ l → f x = f l) (hr : ∀ x, r ≤ x → f x = f r)
    (hfl : 0 ≤ f l) (hfr : 0 ≤ f r) (x : ℝ) : 0 ≤ f x ∧ f x ≤ f p := by
  constructor
  · by_cases hxl : x ≤ l
    · simpa only [hl x hxl] using hfl
    · by_cases hpx : p ≤ x
      · by_cases hrx : r ≤ x
        · simpa only [hr x hrx] using hfr
        · exact hfr.trans (hanti hpx hpr (le_of_not_ge hrx))
      · exact hfl.trans (hmono hlp (le_of_not_ge hpx) (le_of_not_ge hxl))
  · rcases le_total x p with hxp | hpx
    · exact hmono hxp (by simp only [mem_Iic, le_refl]) hxp
    · exact hanti (by simp only [mem_Ici, le_refl]) hpx hpx

theorem d1_range {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (x : ℝ) :
    0 ≤ d1 F eta g k gamma a beta x ∧ d1 F eta g k gamma a beta x ≤ area12 F eta g k u beta := by
  have hh := range_of_unimodal_constant_tails (h.gamma_lt_a.trans h.a_lt_u).le h.u_lt_beta.le
    (d1_monotone_left h) (d1_antitone_right h)
    (fun y hy => d1_left_constant h hy) (fun y hy => d1_right_constant h hy)
    (by simpa only [d1_gamma h] using hf.coupling_nonneg) (by simp only [d1_beta, le_refl]) x
  simpa only [d1_at_u h] using hh

theorem d3_range {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (x : ℝ) :
    0 ≤ d3 F eta g k gamma a b beta x ∧ d3 F eta g k gamma a b beta x ≤ area23 F eta k gamma zeta := by
  have hh := range_of_unimodal_constant_tails h.gamma_lt_zeta.le (h.zeta_lt_b.trans h.b_lt_beta).le
    (d3_monotone_left h) (d3_antitone_right h)
    (fun y hy => d3_left_constant h hy) (fun y hy => d3_right_constant h hy)
    (by simp only [d3_gamma h, le_refl]) (by simpa only [d3_beta h] using hf.outer_diff_nonneg) x
  simpa only [d3_at_zeta h] using hh

theorem outer_abs_le {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (x : ℝ) :
    |CompatibleBias.upper F eta g b x - CompatibleBias.lower F eta g k gamma a beta x| ≤ cost := by
  have hh := outerDifference_range h x
  change |outerDifference F eta g k gamma a b beta x| ≤ cost
  apply abs_le.mpr
  constructor <;> linarith [hf.outer_diff_le, hf.coupling_le]

theorem middle_lower_abs_le {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (x : ℝ) :
    |(CompatibleBias.middle F eta g k gamma a beta x - cost) -
      CompatibleBias.lower F eta g k gamma a beta x| ≤ cost := by
  have hh := d1_range h hf x
  unfold d1 at hh
  apply abs_le.mpr
  constructor <;> linarith [hf.area12_le]

theorem middle_upper_abs_le {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (x : ℝ) :
    |(CompatibleBias.middle F eta g k gamma a beta x - cost) - CompatibleBias.upper F eta g b x| ≤ cost := by
  have hh := d3_range h hf x
  unfold d3 at hh
  apply abs_le.mpr
  constructor <;> linarith [hf.area23_le]

/-- All six directed switching inequalities follow from the four actual
area bounds; no two-switch area equation for the outer pair is assumed. -/
theorem all_switching_abs_le {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (i j : Fin 3) (x : ℝ) :
    |CompatibleBias.bias F eta cost g k gamma a b beta j x -
      CompatibleBias.bias F eta cost g k gamma a b beta i x| ≤ cost := by
  have h13 := outer_abs_le h hf x
  have h12 := middle_lower_abs_le h hf x
  have h23 := middle_upper_abs_le h hf x
  fin_cases i <;> fin_cases j <;> first
    | simpa [CompatibleBias.bias, abs_sub_comm] using h13
    | simpa [CompatibleBias.bias, abs_sub_comm] using h12
    | simpa [CompatibleBias.bias, abs_sub_comm] using h23
    | simpa [CompatibleBias.bias] using hf.cost_nonneg

theorem all_switching_le {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (i j : Fin 3) (x : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta j x -
      CompatibleBias.bias F eta cost g k gamma a b beta i x ≤ cost :=
  (le_abs_self _).trans (all_switching_abs_le h hf i j x)

/-- Labels 1, 2, 3 are represented by indices 0, 1, 2. These five
oriented differences give both policies' calibration equations. -/
theorem switch13_at_a (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta 2 a -
      CompatibleBias.bias F eta cost g k gamma a b beta 0 a = coupling F eta g k gamma a beta := by
  exact outerDifference_left h le_rfl

theorem switch12_at_u (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta 1 u -
      CompatibleBias.bias F eta cost g k gamma a b beta 0 u = area12 F eta g k u beta - cost := by
  have hh := d1_at_u h
  unfold d1 at hh
  change (CompatibleBias.middle F eta g k gamma a beta u - cost) -
    CompatibleBias.lower F eta g k gamma a beta u = _
  linarith

theorem switch23_at_gamma (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta 2 gamma -
      CompatibleBias.bias F eta cost g k gamma a b beta 1 gamma = cost := by
  have hh := d3_gamma h
  unfold d3 at hh
  change CompatibleBias.upper F eta g b gamma -
    (CompatibleBias.middle F eta g k gamma a beta gamma - cost) = cost
  linarith

theorem switch32_at_zeta (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta 1 zeta -
      CompatibleBias.bias F eta cost g k gamma a b beta 2 zeta = area23 F eta k gamma zeta - cost := by
  have hh := d3_at_zeta h
  unfold d3 at hh
  change (CompatibleBias.middle F eta g k gamma a beta zeta - cost) -
    CompatibleBias.upper F eta g b zeta = _
  linarith

theorem switch21_at_beta (F eta cost g k gamma a b beta : ℝ) :
    CompatibleBias.bias F eta cost g k gamma a b beta 0 beta -
      CompatibleBias.bias F eta cost g k gamma a b beta 1 beta = cost := by
  change CompatibleBias.lower F eta g k gamma a beta beta -
    (CompatibleBias.middle F eta g k gamma a beta beta - cost) = cost
  rw [CompatibleBias.middle_beta]
  ring

theorem four_threshold_calibration {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    CompatibleBias.bias F eta cost g k gamma a b beta 2 a -
        CompatibleBias.bias F eta cost g k gamma a b beta 0 a = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 1 zeta -
        CompatibleBias.bias F eta cost g k gamma a b beta 2 zeta = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 2 gamma -
        CompatibleBias.bias F eta cost g k gamma a b beta 1 gamma = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 0 beta -
        CompatibleBias.bias F eta cost g k gamma a b beta 1 beta = cost := by
  refine ⟨(switch13_at_a h cost).trans hQ, ?_, switch23_at_gamma h cost,
    switch21_at_beta F eta cost g k gamma a b beta⟩
  rw [switch32_at_zeta h cost, h23]
  ring

theorem adjacent_calibration {cost : ℝ} (h : RootOrder F eta g k gamma a u zeta b beta)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    CompatibleBias.bias F eta cost g k gamma a b beta 1 u -
        CompatibleBias.bias F eta cost g k gamma a b beta 0 u = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 1 zeta -
        CompatibleBias.bias F eta cost g k gamma a b beta 2 zeta = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 2 gamma -
        CompatibleBias.bias F eta cost g k gamma a b beta 1 gamma = cost ∧
    CompatibleBias.bias F eta cost g k gamma a b beta 0 beta -
        CompatibleBias.bias F eta cost g k gamma a b beta 1 beta = cost := by
  refine ⟨?_, ?_, switch23_at_gamma h cost, switch21_at_beta F eta cost g k gamma a b beta⟩
  · rw [switch12_at_u h cost, h12]
    ring
  · rw [switch32_at_zeta h cost, h23]
    ring

end Switching.CompatibleBiasStrip
end
