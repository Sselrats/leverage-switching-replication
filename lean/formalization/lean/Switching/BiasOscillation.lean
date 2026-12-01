import Switching.PairCost

/-!
# Oscillation bounds for the actual integral biases

The bias is the negative integral of the positive part of the anchor edge.
The forward bound follows from a single change of sign in the difference
of the two anchor positive parts. The reverse bound follows from the
subadditivity of the positive part. All costs are the explicit pair-cost
integrals, not assumed oscillation constants. The nonnegative extension is
used first; the final theorems give the exact suprema on the actual positive
state space. Only the reverse supremum is asserted to be attained there.

This file proves deterministic analytic inequalities. It does not prove
the generator inequality or stochastic verification of these biases.
-/

noncomputable section
namespace Switching.BiasOscillation
open MeasureTheory Set

/-- The normalized pair primitive `h_ab` from the manuscript. -/
def edge (F eta a b x : ℝ) : ℝ :=
  (b - a) * EdgeCeiling.residual (ThetaKernel.theta F) eta ((a + b) / 2) x

/-- The positive part of the normalized pair primitive. -/
def positiveEdge (F eta a b x : ℝ) : ℝ := max (edge F eta a b x) 0

/-- The actual anchored integral bias, including the zero anchor bias. -/
def bias (F eta anchor label x : ℝ) : ℝ :=
  -(∫ y in 0..x, positiveEdge F eta anchor label y)

@[simp] theorem edge_self (F eta a x : ℝ) : edge F eta a a x = 0 := by simp [edge]
@[simp] theorem positiveEdge_self (F eta a x : ℝ) : positiveEdge F eta a a x = 0 := by
  simp [positiveEdge]
@[simp] theorem bias_self (F eta a x : ℝ) : bias F eta a a x = 0 := by simp [bias]
@[simp] theorem bias_zero (F eta a b : ℝ) : bias F eta a b 0 = 0 := by simp [bias]

/-- The additive identity is an exact polynomial identity before taking positive parts. -/
theorem edge_add (F eta i a b x : ℝ) :
    edge F eta i b x = edge F eta i a x + edge F eta a b x := by
  unfold edge EdgeCeiling.residual
  ring

theorem positiveEdge_nonneg (F eta a b x : ℝ) : 0 ≤ positiveEdge F eta a b x :=
  le_max_right _ _

theorem positiveEdge_eq_scaled {F eta a b x : ℝ} (hab : a ≤ b) :
    positiveEdge F eta a b x = (b - a) *
      EdgeCeiling.positiveResidual (ThetaKernel.theta F) eta ((a + b) / 2) x := by
  unfold positiveEdge edge EdgeCeiling.positiveResidual
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hab), mul_zero]

theorem edge_continuous {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    Continuous (edge F eta a b) := by
  unfold edge EdgeCeiling.residual
  exact continuous_const.mul
    (continuous_const.sub (continuous_const.mul (ThetaKernel.theta_continuous hF)))

theorem positiveEdge_continuous {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    Continuous (positiveEdge F eta a b) :=
  (edge_continuous hF eta a b).max continuous_const

/-- The integral definition gives continuity at the excluded endpoint zero,
as well as at every state in the positive half-line. -/
theorem bias_continuous {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    Continuous (bias F eta a b) :=
  (intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => (positiveEdge_continuous hF eta a b).intervalIntegrable x y) 0).neg

theorem positiveEdge_integrable {F eta a b : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2) :
    IntegrableOn (positiveEdge F eta a b) (Ici 0) := by
  rcases hm with rfl | hm
  · have he : positiveEdge F eta a a = fun _ => 0 := funext (positiveEdge_self F eta a)
    rw [he]
    exact integrable_zero ℝ ℝ _
  · have hi := EdgeCeiling.sigma_integrable (ThetaKernel.theta F) eta (F / (F + 1))
      ((a + b) / 2) heta (ThetaKernel.tangent_coefficient_pos hF) hm
      (ThetaKernel.theta_continuousOn hF) (ThetaKernel.theta_zero hF)
      (ThetaKernel.theta_monotoneOn hF) (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)
    exact (hi.const_mul (b - a)).congr
      (Filter.Eventually.of_forall (fun _ => (positiveEdge_eq_scaled hab).symm))

/-- The total anchor area is twice the original Gamma-normalized pair cost. -/
theorem integral_positiveEdge_eq_twice_cost {F eta a b : ℝ}
    (hF : 1 < F) (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2) :
    (∫ x in Ici 0, positiveEdge F eta a b x) = 2 * PairCost.gammaCost F eta a b := by
  rcases hm with rfl | hm
  · simp [PairCost.gammaCost, PairCost.cost, PairCost.integrand, PairCost.pairCurve]
  · by_cases heq : a = b
    · subst b
      simp [PairCost.gammaCost, PairCost.cost, PairCost.integrand, PairCost.pairCurve]
    · have hab' : a < b := lt_of_le_of_ne hab heq
      rw [PairCost.twice_gammaCost_eq_sigma hF hab' hm]
      simp_rw [positiveEdge_eq_scaled hab]
      exact integral_const_mul _ _

private theorem max_sub_max_le (u v : ℝ) : max (u + v) 0 - max u 0 ≤ max v 0 := by
  have hu := le_max_left u 0
  have hv := le_max_left v 0
  have hu0 := le_max_right u 0
  have hv0 := le_max_right v 0
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

/-- Positive-part subadditivity directly controls the reverse difference. -/
theorem positiveEdge_sub_le (F eta i a b x : ℝ) :
    positiveEdge F eta i b x - positiveEdge F eta i a x ≤ positiveEdge F eta a b x := by
  unfold positiveEdge
  rw [edge_add F eta i a b x]
  exact max_sub_max_le _ _

private theorem prefix_le_total_of_nonneg_tail {g : ℝ → ℝ} {x : ℝ}
    (hg : IntegrableOn g (Ici 0)) (hx : 0 ≤ x) (htail : ∀ y, x ≤ y → 0 ≤ g y) :
    (∫ y in 0..x, g y) ≤ ∫ y in Ici 0, g y := by
  have htailInt : 0 ≤ ∫ y in Ici x, g y := setIntegral_nonneg measurableSet_Ici htail
  have heq := intervalIntegral.integral_Ici_sub_Ici' hg
    (hg.mono_set (Ici_subset_Ici.mpr hx))
  linarith

/-- A prefix of an integrable function which changes from nonpositive to
nonnegative is bounded by the larger of its two endpoint integrals. -/
theorem prefix_le_max_total {g : ℝ → ℝ} {z x : ℝ}
    (hg : IntegrableOn g (Ici 0)) (hcont : Continuous g) (hx : 0 ≤ x)
    (hbefore : ∀ y ∈ Icc 0 z, g y ≤ 0)
    (hafter : ∀ y, z ≤ y → 0 ≤ g y) :
    (∫ y in 0..x, g y) ≤ max (∫ y in Ici 0, g y) 0 := by
  by_cases hxz : x ≤ z
  · have hnonpos : (∫ y in 0..x, g y) ≤ 0 := by
      have hc := intervalIntegral.integral_mono_on (μ := volume) hx (hcont.intervalIntegrable 0 x)
        (continuous_const.intervalIntegrable 0 x) (fun y hy => hbefore y ⟨hy.1, hy.2.trans hxz⟩)
      simpa using hc
    exact hnonpos.trans (le_max_right _ _)
  · exact (prefix_le_total_of_nonneg_tail hg hx
      (fun y hy => hafter y ((le_of_not_ge hxz).trans hy))).trans (le_max_left _ _)

/-- The actual reverse pointwise oscillation bound. Only the pair `(a,b)`
needs the low-premium condition for this direction. -/
theorem bias_reverse_le {F eta i a b x : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hab : a < b) (hm : eta < (a + b) / 2) (hx : 0 ≤ x) :
    bias F eta i a x - bias F eta i b x ≤ 2 * PairCost.gammaCost F eta a b := by
  have hp := positiveEdge_continuous hF eta i b
  have hq := positiveEdge_continuous hF eta i a
  have hr := positiveEdge_continuous hF eta a b
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) hx
    ((hp.sub hq).intervalIntegrable 0 x) (hr.intervalIntegrable 0 x)
    (fun y _ => positiveEdge_sub_le F eta i a b y)
  have htotal := prefix_le_total_of_nonneg_tail
    (positiveEdge_integrable hF heta hab.le (Or.inr hm)) hx
    (fun y _ => positiveEdge_nonneg F eta a b y)
  rw [integral_positiveEdge_eq_twice_cost hF hab.le (Or.inr hm)] at htotal
  simp only [Pi.sub_apply] at hcmp
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable 0 x)
    (hq.intervalIntegrable 0 x)] at hcmp
  unfold bias
  linarith

/-- The positive parts of the anchor edges have the same single-crossing
order as their additive pair difference. No ordered-zero premise is needed. -/
theorem anchor_difference_sign {F eta i a b z : ℝ} (hF : 1 < F)
    (hab : a ≤ b) (hm : eta < (a + b) / 2) (hz : 0 ≤ z)
    (hcross : ThetaKernel.theta F z = ((a + b) / 2) / ((a + b) / 2 - eta)) :
    (∀ y ∈ Icc 0 z, positiveEdge F eta i a y - positiveEdge F eta i b y ≤ 0) ∧
    (∀ y, z ≤ y → 0 ≤ positiveEdge F eta i a y - positiveEdge F eta i b y) := by
  constructor
  · intro y hy
    have hs := EdgeCeiling.residual_nonneg_before (ThetaKernel.theta F) eta
      ((a + b) / 2) z y hm hz hy (ThetaKernel.theta_monotoneOn hF) hcross
    have he : 0 ≤ edge F eta a b y := mul_nonneg (sub_nonneg.mpr hab) hs
    have hadd := edge_add F eta i a b y
    have hm' : max (edge F eta i a y) 0 ≤ max (edge F eta i b y) 0 :=
      max_le_max_right 0 (by linarith)
    exact sub_nonpos.mpr hm'
  · intro y hy
    have hs := EdgeCeiling.residual_nonpos_after (ThetaKernel.theta F) eta
      ((a + b) / 2) z y hm hz hy (ThetaKernel.theta_monotoneOn hF) hcross
    have he : edge F eta a b y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hs
    have hadd := edge_add F eta i a b y
    have hm' : max (edge F eta i b y) 0 ≤ max (edge F eta i a y) 0 :=
      max_le_max_right 0 (by linarith)
    exact sub_nonneg.mpr hm'

/-- The actual forward pointwise oscillation bound. The disjunction permits
`a=anchor`, whose bias and pair cost are both exactly zero. -/
theorem bias_forward_le {F eta i a b x : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hma : i = a ∨ eta < (i + a) / 2)
    (hmb : eta < (i + b) / 2) (hx : 0 ≤ x) :
    bias F eta i b x - bias F eta i a x ≤
      2 * max (PairCost.gammaCost F eta i a - PairCost.gammaCost F eta i b) 0 := by
  have hmab : eta < (a + b) / 2 := by linarith
  obtain ⟨z, hz, _, hcross⟩ := EdgeCeiling.exists_positive_crossing
    (ThetaKernel.theta F) eta (F / (F + 1)) ((a + b) / 2) heta
    (ThetaKernel.tangent_coefficient_pos hF) hmab (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (fun _ hy => ThetaKernel.theta_strict_tangent hF hy)
  have hsign := anchor_difference_sign (i := i) hF hab.le hmab hz.le hcross
  have hiaInt := positiveEdge_integrable hF heta hia hma
  have hibInt := positiveEdge_integrable hF heta (hia.trans hab.le) (Or.inr hmb)
  have hpa := positiveEdge_continuous hF eta i a
  have hpb := positiveEdge_continuous hF eta i b
  have hbound := prefix_le_max_total (hiaInt.sub hibInt) (hpa.sub hpb) hx
    hsign.1 hsign.2
  simp only [Pi.sub_apply] at hbound
  rw [intervalIntegral.integral_sub (hpa.intervalIntegrable 0 x)
      (hpb.intervalIntegrable 0 x), integral_sub hiaInt hibInt,
      integral_positiveEdge_eq_twice_cost hF hia hma,
      integral_positiveEdge_eq_twice_cost hF (hia.trans hab.le) (Or.inr hmb)] at hbound
  have hmax : max (2 * PairCost.gammaCost F eta i a - 2 * PairCost.gammaCost F eta i b) 0 =
      2 * max (PairCost.gammaCost F eta i a - PairCost.gammaCost F eta i b) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
    congr 1
    ring
  rw [hmax] at hbound
  unfold bias
  linarith

/-- On the interval before the `(a,b)` crossing, both anchor primitives
are nonnegative, so taking positive parts preserves the additive identity. -/
theorem anchor_difference_eq_edge_before {F eta i a b z y : ℝ} (hF : 1 < F)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) (hz : 0 ≤ z)
    (hcross : ThetaKernel.theta F z = ((a + b) / 2) / ((a + b) / 2 - eta))
    (hy : y ∈ Icc 0 z) :
    positiveEdge F eta i b y - positiveEdge F eta i a y = edge F eta a b y := by
  have hs := EdgeCeiling.residual_nonneg_before (ThetaKernel.theta F) eta
    ((a + b) / 2) z y hm hz hy (ThetaKernel.theta_monotoneOn hF) hcross
  have hTheta : 1 ≤ ThetaKernel.theta F y := by
    have ho := ThetaKernel.theta_monotoneOn hF (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) hy.1 hy.1
    simpa [ThetaKernel.theta_zero hF] using ho
  have horder : (i + a) / 2 ≤ (a + b) / 2 := by linarith
  have hsia : 0 ≤ EdgeCeiling.residual (ThetaKernel.theta F) eta ((i + a) / 2) y := by
    unfold EdgeCeiling.residual at *
    nlinarith [mul_nonneg (sub_nonneg.mpr horder) (sub_nonneg.mpr hTheta)]
  have heia : 0 ≤ edge F eta i a y := mul_nonneg (sub_nonneg.mpr hia) hsia
  have heab : 0 ≤ edge F eta a b y := mul_nonneg (sub_nonneg.mpr hab.le) hs
  have hadd := edge_add F eta i a b y
  have heib : 0 ≤ edge F eta i b y := by linarith
  simp only [positiveEdge, max_eq_left heia, max_eq_left heib]
  linarith

/-- The reverse oscillation reaches its bound at the pair crossing. -/
theorem bias_reverse_eq_at_crossing {F eta i a b z : ℝ} (hF : 1 < F)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) (hz : 0 ≤ z)
    (hcross : ThetaKernel.theta F z = ((a + b) / 2) / ((a + b) / 2 - eta)) :
    bias F eta i a z - bias F eta i b z = 2 * PairCost.gammaCost F eta a b := by
  have heq : (∫ y in 0..z, positiveEdge F eta i b y - positiveEdge F eta i a y) =
      ∫ y in 0..z, edge F eta a b y := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Icc 0 z := by simpa [uIcc_of_le hz] using hy
    exact anchor_difference_eq_edge_before hF hia hab hm hz hcross hy'
  rw [intervalIntegral.integral_sub
    ((positiveEdge_continuous hF eta i b).intervalIntegrable 0 z)
    ((positiveEdge_continuous hF eta i a).intervalIntegrable 0 z)] at heq
  have harea : (∫ y in 0..z, edge F eta a b y) = 2 * PairCost.gammaCost F eta a b := by
    rw [PairCost.twice_gammaCost_eq_sigma hF hab hm]
    unfold edge
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact (EdgeCeiling.sigma_eq_truncated (ThetaKernel.theta F) eta ((a + b) / 2) z
      hm hz (ThetaKernel.theta_monotoneOn hF) hcross).symm
  unfold bias
  linarith

/-- The exact reverse oscillation, expressed as an attained greatest value. -/
theorem bias_reverse_isGreatest {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) :
    IsGreatest ((fun x => bias F eta i a x - bias F eta i b x) '' Ici 0)
      (2 * PairCost.gammaCost F eta a b) := by
  obtain ⟨z, hz, _, hcross⟩ := EdgeCeiling.exists_positive_crossing
    (ThetaKernel.theta F) eta (F / (F + 1)) ((a + b) / 2) heta
    (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (fun _ hy => ThetaKernel.theta_strict_tangent hF hy)
  refine ⟨⟨z, hz.le, bias_reverse_eq_at_crossing hF hia hab hm hz.le hcross⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact bias_reverse_le hF heta hab hm hx

/-- Every anchor bias is eventually constant at minus twice its pair cost. -/
theorem exists_bias_plateau {F eta a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ x, z ≤ x → bias F eta a b x = -2 * PairCost.gammaCost F eta a b := by
  rcases hm with rfl | hm
  · refine ⟨0, le_rfl, ?_⟩
    intro x _
    simp [PairCost.gammaCost, PairCost.cost, PairCost.integrand, PairCost.pairCurve]
  · obtain ⟨z, hz, _, hcross⟩ := EdgeCeiling.exists_positive_crossing
      (ThetaKernel.theta F) eta (F / (F + 1)) ((a + b) / 2) heta
      (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
      (ThetaKernel.theta_zero hF) (fun _ hy => ThetaKernel.theta_strict_tangent hF hy)
    refine ⟨z, hz.le, ?_⟩
    intro x hx
    have htail : (∫ y in Ici x, positiveEdge F eta a b y) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      rw [positiveEdge_eq_scaled hab, EdgeCeiling.positiveResidual_eq_zero_after
        (ThetaKernel.theta F) eta ((a + b) / 2) z y hm hz.le (hx.trans hy)
        (ThetaKernel.theta_monotoneOn hF) hcross, mul_zero]
    have hi := positiveEdge_integrable hF heta hab (Or.inr hm)
    have heq := intervalIntegral.integral_Ici_sub_Ici' hi
      (hi.mono_set (Ici_subset_Ici.mpr (hz.le.trans hx)))
    rw [htail, sub_zero, integral_positiveEdge_eq_twice_cost hF hab (Or.inr hm)] at heq
    unfold bias
    linarith

/-- The exact forward oscillation, including attainment at zero or on the
common constant tail of the two biases. -/
theorem bias_forward_isGreatest {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hma : i = a ∨ eta < (i + a) / 2)
    (hmb : eta < (i + b) / 2) :
    IsGreatest ((fun x => bias F eta i b x - bias F eta i a x) '' Ici 0)
      (2 * max (PairCost.gammaCost F eta i a - PairCost.gammaCost F eta i b) 0) := by
  constructor
  · by_cases hcost : PairCost.gammaCost F eta i a ≤ PairCost.gammaCost F eta i b
    · refine ⟨0, by simp, ?_⟩
      simp [max_eq_right (sub_nonpos.mpr hcost)]
    · obtain ⟨za, hza, hpa⟩ := exists_bias_plateau hF heta hia hma
      obtain ⟨zb, hzb, hpb⟩ := exists_bias_plateau hF heta (hia.trans hab.le) (Or.inr hmb)
      refine ⟨max za zb, hza.trans (le_max_left _ _), ?_⟩
      dsimp only
      rw [hpb _ (le_max_right _ _), hpa _ (le_max_left _ _),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge hcost))]
      ring
  · rintro _ ⟨x, hx, rfl⟩
    exact bias_forward_le hF heta hia hab hma hmb hx

private theorem isLUB_image_Ioi_of_isGreatest_Ici {f : ℝ → ℝ} {bound : ℝ}
    (hf : Continuous f) (hmax : IsGreatest (f '' Ici 0) bound) :
    IsLUB (f '' Ioi 0) bound := by
  apply (isLUB_iff_of_subset_of_subset_closure ?_ ?_).2 hmax.isLUB
  · exact image_mono (Ioi_subset_Ici (le_refl (0 : ℝ)))
  · simpa only [closure_Ioi] using (image_closure_subset_closure_image (s := Ioi 0) hf)

/-- On the actual state space `(0,infinity)`, the reverse oscillation is
attained at the strictly positive pair crossing. -/
theorem bias_reverse_isGreatest_Ioi {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) :
    IsGreatest ((fun x => bias F eta i a x - bias F eta i b x) '' Ioi 0)
      (2 * PairCost.gammaCost F eta a b) := by
  obtain ⟨z, hz, _, hcross⟩ := EdgeCeiling.exists_positive_crossing
    (ThetaKernel.theta F) eta (F / (F + 1)) ((a + b) / 2) heta
    (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (fun _ hy => ThetaKernel.theta_strict_tangent hF hy)
  refine ⟨⟨z, hz, bias_reverse_eq_at_crossing hF hia hab hm hz.le hcross⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact bias_reverse_le hF heta hab hm hx.le

theorem bias_reverse_isLUB_Ioi {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) :
    IsLUB ((fun x => bias F eta i a x - bias F eta i b x) '' Ioi 0)
      (2 * PairCost.gammaCost F eta a b) :=
  (bias_reverse_isGreatest_Ioi hF heta hia hab hm).isLUB

/-- The forward oscillation has the same least upper bound after removing
zero. Continuity supplies the endpoint limit; attainment is not claimed. -/
theorem bias_forward_isLUB_Ioi {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hma : i = a ∨ eta < (i + a) / 2)
    (hmb : eta < (i + b) / 2) :
    IsLUB ((fun x => bias F eta i b x - bias F eta i a x) '' Ioi 0)
      (2 * max (PairCost.gammaCost F eta i a - PairCost.gammaCost F eta i b) 0) :=
  isLUB_image_Ioi_of_isGreatest_Ici
    ((bias_continuous hF eta i b).sub (bias_continuous hF eta i a))
    (bias_forward_isGreatest hF heta hia hab hma hmb)

/-- The exact reverse supremum from the manuscript, on its open state space. -/
theorem bias_reverse_sSup_Ioi {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hm : eta < (a + b) / 2) :
    sSup ((fun x => bias F eta i a x - bias F eta i b x) '' Ioi 0) =
      2 * PairCost.gammaCost F eta a b :=
  (bias_reverse_isLUB_Ioi hF heta hia hab hm).csSup_eq
    ⟨_, ⟨1, by norm_num, rfl⟩⟩

/-- The exact forward supremum from the manuscript; it need not be a maximum. -/
theorem bias_forward_sSup_Ioi {F eta i a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hia : i ≤ a) (hab : a < b) (hma : i = a ∨ eta < (i + a) / 2)
    (hmb : eta < (i + b) / 2) :
    sSup ((fun x => bias F eta i b x - bias F eta i a x) '' Ioi 0) =
      2 * max (PairCost.gammaCost F eta i a - PairCost.gammaCost F eta i b) 0 :=
  (bias_forward_isLUB_Ioi hF heta hia hab hma hmb).csSup_eq
    ⟨_, ⟨1, by norm_num, rfl⟩⟩

end Switching.BiasOscillation
