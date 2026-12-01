import Switching.CompatibleBiasStrip

/-!
# Positive overlap decompositions of the actual neighboring-band areas

When the two neighboring areas agree, the coupling and its reverse outer
area split into integrals over intervals on which the actual kernels are
nonnegative. This removes lower-bound numerical tests near first contact;
the upper switching-cost tests still need genuine certificates.
-/

noncomputable section
namespace ItoPort.NNOverlapAreaIdentity

open Switching CompatibleAreas CompatibleBiasStrip Set MeasureTheory

def kernel13 (F eta g x : ℝ) : ℝ :=
  (PairArea.curve F eta 1 3 x - g) / GreenPoisson.flux F x

theorem kernel13_decomposition (F eta g k x : ℝ) :
    kernel13 F eta g x = kernel12 F eta g k x + kernel23 F eta k x := by
  unfold kernel13 kernel12 kernel23
  rw [curve_decomposition]
  ring

private theorem kernel_intervalIntegrable {F l r : ℝ} (hF : 1 < F)
    (hl : 0 < l) (hr : 0 < r) (eta i j g : ℝ) :
    IntervalIntegrable (fun x => (PairArea.curve F eta i j x - g) /
      GreenPoisson.flux F x) volume l r := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hxp : 0 < x := (lt_min hl hr).trans_le hx.1
  have hc : ContinuousAt (fun y => (PairArea.curve F eta i j y - g) /
      GreenPoisson.flux F y) x :=
    ((PairArea.curve_continuous hF eta i j).continuousAt.sub_const g).div
      (GreenPoisson.flux_hasDerivAt hF hxp).continuousAt (GreenPoisson.flux_pos hF hxp).ne'
  exact hc.continuousWithinAt

private theorem kernel12_integrable {F l r : ℝ} (hF : 1 < F)
    (hl : 0 < l) (hr : 0 < r) (eta g k : ℝ) :
    IntervalIntegrable (kernel12 F eta g k) volume l r := by
  have he : kernel12 F eta g k = fun x =>
      (PairArea.curve F eta 1 2 x - (g - k)) / GreenPoisson.flux F x := by
    funext x
    unfold kernel12
    ring
  rw [he]
  exact kernel_intervalIntegrable hF hl hr eta 1 2 (g - k)

private theorem kernel23_integrable {F l r : ℝ} (hF : 1 < F)
    (hl : 0 < l) (hr : 0 < r) (eta k : ℝ) :
    IntervalIntegrable (kernel23 F eta k) volume l r := by
  have he : kernel23 F eta k = fun x =>
      (PairArea.curve F eta 2 3 x - (PairCost.meanReward eta 2 + k)) /
        GreenPoisson.flux F x := by
    funext x
    unfold kernel23 middleIncrement
    ring
  rw [he]
  exact kernel_intervalIntegrable hF hl hr eta 2 3 (PairCost.meanReward eta 2 + k)

variable {F eta g k gamma a u zeta b beta : ℝ}

/-- The literal coupling splits at the two overlapping neighboring roots. -/
theorem coupling_eq_overlap (h : RootOrder F eta g k gamma a u zeta b beta)
    (harea : area12 F eta g k u beta = area23 F eta k gamma zeta) :
    coupling F eta g k gamma a beta =
      (∫ x in a..u, kernel13 F eta g x) + ∫ x in u..zeta, kernel23 F eta k x := by
  have h12au := kernel12_integrable h.parameter h.a_pos h.u_pos eta g k
  have h12ub := kernel12_integrable h.parameter h.u_pos h.beta_pos eta g k
  have h23ga := kernel23_integrable h.parameter h.gamma_pos h.a_pos eta k
  have h23au := kernel23_integrable h.parameter h.a_pos h.u_pos eta k
  have h23uz := kernel23_integrable h.parameter h.u_pos h.zeta_pos eta k
  have h12 := intervalIntegral.integral_add_adjacent_intervals h12au h12ub
  have h23 := intervalIntegral.integral_add_adjacent_intervals h23ga (h23au.trans h23uz)
  have h23' := intervalIntegral.integral_add_adjacent_intervals h23au h23uz
  have hs : (∫ x in a..u, kernel13 F eta g x) =
      (∫ x in a..u, kernel12 F eta g k x) + ∫ x in a..u, kernel23 F eta k x := by
    simp_rw [kernel13_decomposition F eta g k]
    exact intervalIntegral.integral_add h12au h23au
  change (∫ x in u..beta, kernel12 F eta g k x) =
      ∫ x in gamma..zeta, kernel23 F eta k x at harea
  change (∫ x in a..beta, kernel12 F eta g k x) +
      (∫ x in a..gamma, kernel23 F eta k x) = _
  rw [intervalIntegral.integral_symm gamma a]
  linarith

/-- The remaining outer area is the sum of two nonnegative overlap pieces. -/
theorem reverse_eq_overlap (h : RootOrder F eta g k gamma a u zeta b beta)
    (harea : area12 F eta g k u beta = area23 F eta k gamma zeta) :
    area13 F eta g a b - coupling F eta g k gamma a beta =
      (∫ x in u..zeta, kernel12 F eta g k x) + ∫ x in zeta..b, kernel13 F eta g x := by
  have h13au := kernel_intervalIntegrable h.parameter h.a_pos h.u_pos eta 1 3 g
  have h13uz := kernel_intervalIntegrable h.parameter h.u_pos h.zeta_pos eta 1 3 g
  have h13zb := kernel_intervalIntegrable h.parameter h.zeta_pos h.b_pos eta 1 3 g
  have h13 := intervalIntegral.integral_add_adjacent_intervals h13au (h13uz.trans h13zb)
  have h13' := intervalIntegral.integral_add_adjacent_intervals h13uz h13zb
  change (∫ x in a..u, kernel13 F eta g x) + (∫ x in u..b, kernel13 F eta g x) =
      ∫ x in a..b, kernel13 F eta g x at h13
  change (∫ x in u..zeta, kernel13 F eta g x) + (∫ x in zeta..b, kernel13 F eta g x) =
      ∫ x in u..b, kernel13 F eta g x at h13'
  have hs : (∫ x in u..zeta, kernel13 F eta g x) =
      (∫ x in u..zeta, kernel12 F eta g k x) + ∫ x in u..zeta, kernel23 F eta k x := by
    simp_rw [kernel13_decomposition F eta g k]
    exact intervalIntegral.integral_add
      (kernel12_integrable h.parameter h.u_pos h.zeta_pos eta g k)
      (kernel23_integrable h.parameter h.u_pos h.zeta_pos eta k)
  rw [coupling_eq_overlap h harea]
  change (∫ x in a..b, kernel13 F eta g x) - _ = _
  linarith

theorem kernel13_nonneg (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ kernel13 F eta g x := by
  have hc := ActivePairBias.curve_ge_on_band h.parameter h.premium
    (by norm_num : (1 : ℝ) < 3) (by norm_num) h.a_pos
    (outer_peaks h).1 (outer_peaks h).2 h.a_root h.b_root hx.1 hx.2
  exact div_nonneg (sub_nonneg.mpr hc)
    (GreenPoisson.flux_pos h.parameter (h.a_pos.trans_le hx.1)).le

/-- Equal neighboring areas imply both nonnegative strip quantities analytically. -/
theorem strip_nonneg (h : RootOrder F eta g k gamma a u zeta b beta)
    (harea : area12 F eta g k u beta = area23 F eta k gamma zeta) :
    0 ≤ coupling F eta g k gamma a beta ∧
      0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta := by
  constructor
  · rw [coupling_eq_overlap h harea]
    apply add_nonneg
    · apply intervalIntegral.integral_nonneg h.a_lt_u.le
      intro x hx
      exact kernel13_nonneg h ⟨hx.1, hx.2.trans (h.u_lt_zeta.trans h.zeta_lt_b).le⟩
    · apply intervalIntegral.integral_nonneg h.u_lt_zeta.le
      intro x hx
      exact kernel23_nonneg h ⟨(h.gamma_lt_a.trans h.a_lt_u).le.trans hx.1, hx.2⟩
  · rw [reverse_eq_overlap h harea]
    apply add_nonneg
    · apply intervalIntegral.integral_nonneg h.u_lt_zeta.le
      intro x hx
      exact kernel12_nonneg h ⟨hx.1, hx.2.trans (h.zeta_lt_b.trans h.b_lt_beta).le⟩
    · apply intervalIntegral.integral_nonneg h.zeta_lt_b.le
      intro x hx
      exact kernel13_nonneg h ⟨(h.a_lt_u.trans h.u_lt_zeta).le.trans hx.1, hx.2⟩

/-- In the adjacent case, only the two upper strip inequalities remain to
be numerically certified; nonnegativity follows from the actual roots. -/
theorem fourBounds_of_upper_tests {cost : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 ≤ cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (hQ : coupling F eta g k gamma a beta ≤ cost)
    (hR : area13 F eta g a b - coupling F eta g k gamma a beta ≤ cost) :
    FourBounds F eta cost g k gamma a u zeta b beta := by
  have hs := strip_nonneg h (h12.trans h23.symm)
  refine ⟨hs.1, hQ, hs.2, hR, ?_, h12.le, ?_, h23.le⟩
  · rw [h12]
    positivity
  · rw [h23]
    positivity

end ItoPort.NNOverlapAreaIdentity
