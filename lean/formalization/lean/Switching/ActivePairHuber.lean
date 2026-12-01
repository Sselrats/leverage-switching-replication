import Switching.ActivePairBias
import Switching.HuberPositivePart

/-!
# Huber composition of the actual active-pair biases

The only packaged assumptions are the model parameters, the two actual
curve roots, their order, and the actual area equation. Strict decrease of
the bias difference proves that the Huber knot preimages are finite, rather
than transporting a scalar almost-everywhere assertion through composition.
The resulting statements are analytic generator and strip certificates;
extension of compact-test balance to this new bias is a separate step.
-/

noncomputable section
namespace Switching.ActivePairHuber
open Set MeasureTheory Filter ActivePairBias
open scoped Topology

structure Band (F eta cost i j g u w : ℝ) : Prop where
  parameter : 1 < F
  premium : 0 < eta
  cost_pos : 0 < cost
  labels : i < j
  midpoint : 0 < (i + j) / 2
  lower_pos : 0 < u
  lower_lt_peak : u < PairArea.peak eta i j
  peak_lt_upper : PairArea.peak eta i j < w
  lower_root : PairArea.curve F eta i j u = g
  upper_root : PairArea.curve F eta i j w = g
  area_eq : PairArea.area F eta i j g = 2 * cost

variable {F eta cost i j g u w : ℝ}

theorem Band.ordered (hb : Band F eta cost i j g u w) : u < w :=
  hb.lower_lt_peak.trans hb.peak_lt_upper

theorem Band.upper_pos (hb : Band F eta cost i j g u w) : 0 < w :=
  hb.lower_pos.trans hb.ordered

theorem Band.bandArea_eq (hb : Band F eta cost i j g u w) :
    PairArea.bandArea F eta i j u w g = 2 * cost := by
  rw [← PairArea.area_eq_bandArea_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root]
  exact hb.area_eq

theorem difference_C1 (hb : Band F eta cost i j g u w) :
    ContDiff ℝ 1 (difference F eta cost i j g u w) :=
  (upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).sub
    (lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost)

theorem difference_deriv_on_band (hb : Band F eta cost i j g u w) {x : ℝ}
    (hx : x ∈ Icc u w) : deriv (difference F eta cost i j g u w) x =
      (g - PairArea.curve F eta i j x) / GreenPoisson.flux F x := by
  rw [(difference_hasDerivAt hb.parameter hb.lower_pos hb.upper_pos hb.lower_root hb.upper_root cost x).deriv]
  exact slope_difference_on_band hb.parameter hb.lower_pos hb.lower_root hx.1 hx.2

theorem difference_strictAntiOn (hb : Band F eta cost i j g u w) :
    StrictAntiOn (difference F eta cost i j g u w) (Icc u w) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc u w) (difference_C1 hb).continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [difference_deriv_on_band hb ⟨hx.1.le, hx.2.le⟩]
  have hs := PairArea.superlevel_eq_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hgx : 0 < x ∧ g < PairArea.curve F eta i j x := by
    change x ∈ {x | 0 < x ∧ g < PairArea.curve F eta i j x}
    rw [hs]
    exact hx
  exact div_neg_of_neg_of_pos (sub_neg.mpr hgx.2) (GreenPoisson.flux_pos hb.parameter hgx.1)

theorem difference_level_mem_band (hb : Band F eta cost i j g u w) {x t : ℝ}
    (ht : t ∈ Ioo (-cost) cost) (hx : difference F eta cost i j g u w x = t) :
    x ∈ Ioo u w := by
  constructor
  · by_contra h
    have hd := difference_eq_cost_of_le (F := F) (eta := eta) (cost := cost)
      (i := i) (j := j) (g := g) hb.lower_pos hb.ordered.le (le_of_not_gt h)
    rw [hd] at hx
    exact ht.2.ne' hx
  · by_contra h
    have hd := difference_eq_right_endpoint_of_ge hb.parameter hb.lower_pos hb.ordered
      hb.lower_root hb.upper_root (le_of_not_gt h) (cost := cost)
    rw [difference_right_endpoint hb.parameter hb.lower_pos hb.ordered
      hb.lower_root hb.upper_root hb.bandArea_eq] at hd
    rw [hd] at hx
    exact ht.1.ne hx

theorem difference_level_subsingleton (hb : Band F eta cost i j g u w) {t : ℝ}
    (ht : t ∈ Ioo (-cost) cost) : {x | difference F eta cost i j g u w x = t}.Subsingleton := by
  intro x hx y hy
  have hxb := difference_level_mem_band hb ht hx
  have hyb := difference_level_mem_band hb ht hy
  exact (difference_strictAntiOn hb).injOn ⟨hxb.1.le, hxb.2.le⟩ ⟨hyb.1.le, hyb.2.le⟩
    (hx.trans hy.symm)

def knots (F eta cost i j g u w : ℝ) : Set ℝ :=
  {x | difference F eta cost i j g u w x = -HuberPositivePart.epsilon cost ∨
    difference F eta cost i j g u w x = HuberPositivePart.epsilon cost}

theorem knots_finite (hb : Band F eta cost i j g u w) : (knots F eta cost i j g u w).Finite := by
  have hl : -HuberPositivePart.epsilon cost ∈ Ioo (-cost) cost := by
    dsimp [HuberPositivePart.epsilon]
    constructor <;> linarith [hb.cost_pos]
  have hr : HuberPositivePart.epsilon cost ∈ Ioo (-cost) cost := by
    dsimp [HuberPositivePart.epsilon]
    constructor <;> linarith [hb.cost_pos]
  exact (difference_level_subsingleton hb hl).finite.union (difference_level_subsingleton hb hr).finite

theorem knots_volume_zero (hb : Band F eta cost i j g u w) : volume (knots F eta cost i j g u w) = 0 :=
  (knots_finite hb).measure_zero volume

theorem knots_gamma_zero (hb : Band F eta cost i j g u w) :
    GammaMeasure.law F (knots F eta cost i j g u w) = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (knots_finite hb).measurableSet]
  exact measure_mono_null inter_subset_left (knots_volume_zero hb)

/-- A generic smooth maximum shifted down by the intervention cost. -/
def smoothMaxBias (cost : ℝ) (lower upper : ℝ → ℝ) (x : ℝ) : ℝ :=
  lower x + HuberPositivePart.psi cost (upper x - lower x) - cost

def bias (F eta cost i j g u w : ℝ) : ℝ → ℝ :=
  smoothMaxBias cost (lowerBias F eta cost i j g u) (upperBias F eta i j g w)

theorem smoothMaxBias_C1 {cost : ℝ} (hcost : 0 < cost) {lower upper : ℝ → ℝ}
    (hl : ContDiff ℝ 1 lower) (hu : ContDiff ℝ 1 upper) :
    ContDiff ℝ 1 (smoothMaxBias cost lower upper) :=
  (hl.add ((HuberPositivePart.psi_contDiff_one hcost).comp (hu.sub hl))).sub contDiff_const

theorem bias_C1 (hb : Band F eta cost i j g u w) : ContDiff ℝ 1 (bias F eta cost i j g u w) :=
  smoothMaxBias_C1 hb.cost_pos (lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost)
    (upperBias_C1 hb.parameter hb.upper_pos hb.upper_root)

theorem smoothMaxBias_hasDerivAt {cost : ℝ} (hcost : 0 < cost) {lower upper : ℝ → ℝ}
    (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper) (x : ℝ) :
    HasDerivAt (smoothMaxBias cost lower upper)
      (deriv lower x + HuberPositivePart.slope cost (upper x - lower x) *
        (deriv upper x - deriv lower x)) x :=
  ((hl x).hasDerivAt.add ((HuberPositivePart.psi_hasDerivAt hcost _).comp x
    ((hu x).hasDerivAt.sub (hl x).hasDerivAt))).sub_const cost

theorem smoothMaxBias_deriv {cost : ℝ} (hcost : 0 < cost) {lower upper : ℝ → ℝ}
    (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper) :
    deriv (smoothMaxBias cost lower upper) = fun x =>
      deriv lower x + HuberPositivePart.slope cost (upper x - lower x) * (deriv upper x - deriv lower x) :=
  funext fun x => (smoothMaxBias_hasDerivAt hcost hl hu x).deriv

private theorem slope_differentiableAt_of_ne {cost t : ℝ} (hcost : 0 < cost)
    (hl : t ≠ -HuberPositivePart.epsilon cost) (hr : t ≠ HuberPositivePart.epsilon cost) :
    DifferentiableAt ℝ (HuberPositivePart.slope cost) t := by
  rcases lt_or_gt_of_ne hl with hl | hl
  · exact (HuberPositivePart.slope_hasDerivAt_left hcost hl).differentiableAt
  · rcases lt_or_gt_of_ne hr with hr | hr
    · exact (HuberPositivePart.slope_hasDerivAt_middle hcost ⟨hl, hr⟩).differentiableAt
    · exact (HuberPositivePart.slope_hasDerivAt_right hcost hr).differentiableAt

theorem smoothMaxBias_twice_differentiableAt {cost x : ℝ} (hcost : 0 < cost)
    {lower upper : ℝ → ℝ} (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper)
    (hl2 : DifferentiableAt ℝ (deriv lower) x) (hu2 : DifferentiableAt ℝ (deriv upper) x)
    (hkleft : upper x - lower x ≠ -HuberPositivePart.epsilon cost)
    (hkright : upper x - lower x ≠ HuberPositivePart.epsilon cost) :
    DifferentiableAt ℝ (deriv (smoothMaxBias cost lower upper)) x := by
  rw [smoothMaxBias_deriv hcost hl hu]
  have hs := (slope_differentiableAt_of_ne hcost hkleft hkright).comp x ((hu x).sub (hl x))
  simpa only [Pi.add_def, Pi.mul_def, Pi.sub_def, Function.comp_def] using
    hl2.add (hs.mul (hu2.sub hl2))

/-- The generator chain rule is pointwise and requires actual second
derivatives of both inputs and avoidance of both Huber knots. -/
theorem generator_smoothMaxBias {F cost x : ℝ} (hcost : 0 < cost) {lower upper : ℝ → ℝ}
    (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper)
    (hl2 : DifferentiableAt ℝ (deriv lower) x) (hu2 : DifferentiableAt ℝ (deriv upper) x)
    (hkleft : upper x - lower x ≠ -HuberPositivePart.epsilon cost)
    (hkright : upper x - lower x ≠ HuberPositivePart.epsilon cost) :
    GeneratorIdentity.generator F (smoothMaxBias cost lower upper) x =
      (1 - deriv (HuberPositivePart.psi cost) (upper x - lower x)) *
        GeneratorIdentity.generator F lower x +
      deriv (HuberPositivePart.psi cost) (upper x - lower x) * GeneratorIdentity.generator F upper x +
      (x / F) * deriv (deriv (HuberPositivePart.psi cost)) (upper x - lower x) *
        (deriv upper x - deriv lower x) ^ 2 := by
  have hs := (slope_differentiableAt_of_ne hcost hkleft hkright).hasDerivAt.comp x
    ((hu x).hasDerivAt.sub (hl x).hasDerivAt)
  have hd2 := hl2.hasDerivAt.add (hs.mul (hu2.hasDerivAt.sub hl2.hasDerivAt))
  have hsecond : deriv (deriv (smoothMaxBias cost lower upper)) x =
      deriv (deriv lower) x +
        (deriv (HuberPositivePart.slope cost) (upper x - lower x) *
          (deriv upper x - deriv lower x)) * (deriv upper x - deriv lower x) +
        HuberPositivePart.slope cost (upper x - lower x) *
          (deriv (deriv upper) x - deriv (deriv lower) x) := by
    rw [smoothMaxBias_deriv hcost hl hu]
    simpa only [Pi.add_def, Pi.mul_def, Pi.sub_def, Function.comp_def, add_assoc]
      using hd2.deriv
  unfold GeneratorIdentity.generator
  rw [(smoothMaxBias_hasDerivAt hcost hl hu x).deriv, hsecond, HuberPositivePart.psi_deriv hcost]
  ring

/-- The scalar error estimate in fact gives a stronger upper bound than
the strip endpoint: `h - max(lower,upper) ≤ -7*cost/8`. -/
theorem smoothMaxBias_mem_strip {cost : ℝ} (hcost : 0 < cost) (lower upper : ℝ → ℝ) (x : ℝ) :
    smoothMaxBias cost lower upper x ∈ Icc (max (lower x) (upper x) - cost) (max (lower x) (upper x)) := by
  have herror := HuberPositivePart.psi_sub_positivePart_mem_Icc hcost (upper x - lower x)
  have hmax : max (lower x) (upper x) = lower x + max (upper x - lower x) 0 := by
    rcases le_total (lower x) (upper x) with hlu | hul
    · rw [max_eq_right hlu, max_eq_left (sub_nonneg.mpr hlu)]
      ring
    · rw [max_eq_left hul, max_eq_right (sub_nonpos.mpr hul)]
      ring
  rw [hmax]
  unfold smoothMaxBias
  constructor <;> linarith [herror.1, herror.2]

theorem bias_mem_strip (hb : Band F eta cost i j g u w) (x : ℝ) :
    bias F eta cost i j g u w x ∈
      Icc (max (lowerBias F eta cost i j g u x) (upperBias F eta i j g w x) - cost)
        (max (lowerBias F eta cost i j g u x) (upperBias F eta i j g w x)) :=
  smoothMaxBias_mem_strip hb.cost_pos _ _ x

theorem knots_ae_avoid (hb : Band F eta cost i j g u w) {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, difference F eta cost i j g u w x ≠ -HuberPositivePart.epsilon cost ∧
      difference F eta cost i j g u w x ≠ HuberPositivePart.epsilon cost := by
  apply ae_iff.mpr
  apply hμ
  simp only [not_and_or, not_not]
  change (volume.restrict (Ioi 0)) (knots F eta cost i j g u w) = 0
  rw [Measure.restrict_apply (knots_finite hb).measurableSet]
  exact measure_mono_null inter_subset_left (knots_volume_zero hb)

theorem knots_gamma_ae_avoid (hb : Band F eta cost i j g u w) :
    ∀ᵐ x ∂GammaMeasure.law F,
      difference F eta cost i j g u w x ≠ -HuberPositivePart.epsilon cost ∧
      difference F eta cost i j g u w x ≠ HuberPositivePart.epsilon cost :=
  knots_ae_avoid hb (withDensity_absolutelyContinuous _ _)

theorem bias_twice_differentiable_ae (hb : Band F eta cost i j g u w) {μ : Measure ℝ}
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (bias F eta cost i j g u w)) x := by
  filter_upwards [lowerBias_twice_differentiable_ae hb.parameter hb.lower_pos hb.lower_root hμ,
    upperBias_twice_differentiable_ae hb.parameter hb.upper_pos hb.upper_root hμ,
    knots_ae_avoid hb hμ] with x hl2 hu2 hk
  exact smoothMaxBias_twice_differentiableAt hb.cost_pos
    ((lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost).differentiable (by norm_num))
    ((upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).differentiable (by norm_num))
    hl2 hu2 hk.1 hk.2

theorem bias_deriv (hb : Band F eta cost i j g u w) (x : ℝ) :
    deriv (bias F eta cost i j g u w) x =
      deriv (lowerBias F eta cost i j g u) x +
        HuberPositivePart.slope cost (difference F eta cost i j g u w x) *
          (deriv (upperBias F eta i j g w) x - deriv (lowerBias F eta cost i j g u) x) :=
  (smoothMaxBias_hasDerivAt hb.cost_pos
    (lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost |>.differentiable (by norm_num))
    (upperBias_C1 hb.parameter hb.upper_pos hb.upper_root |>.differentiable (by norm_num)) x).deriv

theorem bias_deriv_bounded (hb : Band F eta cost i j g u w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |deriv (bias F eta cost i j g u w) x| ≤ K := by
  obtain ⟨L, hL, hl⟩ := lowerBias_bounds hb.parameter hb.lower_pos hb.lower_root cost
  obtain ⟨U, hU, hu⟩ := upperBias_bounds hb.parameter hb.upper_pos hb.upper_root
  refine ⟨2 * L + U, by positivity, fun x hx => ?_⟩
  rw [bias_deriv hb]
  have hp0 := HuberPositivePart.slope_nonneg cost (difference F eta cost i j g u w x)
  have hp1 := HuberPositivePart.slope_le_one cost (difference F eta cost i j g u w x)
  calc
    _ ≤ |deriv (lowerBias F eta cost i j g u) x| +
        |HuberPositivePart.slope cost (difference F eta cost i j g u w x) *
          (deriv (upperBias F eta i j g w) x - deriv (lowerBias F eta cost i j g u) x)| := abs_add_le _ _
    _ ≤ L + (U + L) := by
      apply add_le_add (hl x hx).1
      rw [abs_mul, abs_of_nonneg hp0]
      apply (mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)).trans
      rw [one_mul]
      exact (abs_sub _ _).trans (add_le_add (hu x hx).1 (hl x hx).1)
    _ = _ := by ring

theorem lowerBias_twice_differentiable_on_band (hb : Band F eta cost i j g u w) {x : ℝ}
    (hx : x ∈ Ioo u w) : DifferentiableAt ℝ (deriv (lowerBias F eta cost i j g u)) x := by
  have heq : deriv (lowerBias F eta cost i j g u) = deriv (primitive F eta i j g u) :=
    deriv_const_add' (-cost)
  rw [heq]
  exact (primitive_second_hasDerivAt_of_gt hb.parameter hb.lower_pos hb.lower_root hx.1).differentiableAt

theorem upperBias_twice_differentiable_on_band (hb : Band F eta cost i j g u w) {x : ℝ}
    (hx : x ∈ Ioo u w) : DifferentiableAt ℝ (deriv (upperBias F eta i j g w)) x :=
  (primitive_second_hasDerivAt_of_lt hb.parameter hb.upper_pos hb.upper_root
    (hb.lower_pos.trans hx.1) hx.2).differentiableAt

theorem generator_bias_on_band (hb : Band F eta cost i j g u w) {x : ℝ}
    (hx : x ∈ Ioo u w)
    (hl : difference F eta cost i j g u w x ≠ -HuberPositivePart.epsilon cost)
    (hr : difference F eta cost i j g u w x ≠ HuberPositivePart.epsilon cost) :
    GeneratorIdentity.generator F (bias F eta cost i j g u w) x =
      (1 - deriv (HuberPositivePart.psi cost) (difference F eta cost i j g u w x)) *
        (g - GeneratorIdentity.reward eta i x) +
      deriv (HuberPositivePart.psi cost) (difference F eta cost i j g u w x) *
        (g - GeneratorIdentity.reward eta j x) +
      (x / F) * deriv (deriv (HuberPositivePart.psi cost)) (difference F eta cost i j g u w x) *
        (deriv (difference F eta cost i j g u w) x) ^ 2 := by
  have hdiff : deriv (difference F eta cost i j g u w) x =
      deriv (upperBias F eta i j g w) x - deriv (lowerBias F eta cost i j g u) x :=
    ((upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).differentiable (by norm_num) x).hasDerivAt.sub
      (((lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost).differentiable (by norm_num) x).hasDerivAt) |>.deriv
  have ht := generator_smoothMaxBias (F := F) hb.cost_pos
    ((lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost).differentiable (by norm_num))
    ((upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).differentiable (by norm_num))
    (lowerBias_twice_differentiable_on_band hb hx) (upperBias_twice_differentiable_on_band hb hx) hl hr
  rw [generator_lowerBias, generator_primitive_of_gt hb.parameter hb.lower_pos hb.lower_root hx.1] at ht
  have hupper : GeneratorIdentity.generator F (upperBias F eta i j g w) x =
      g - GeneratorIdentity.reward eta j x :=
    generator_primitive_of_lt hb.parameter hb.upper_pos hb.upper_root (hb.lower_pos.trans hx.1) hx.2
  rw [hupper, ← hdiff] at ht
  exact ht

theorem difference_deriv_abs_le (hb : Band F eta cost i j g u w) {x : ℝ}
    (hx : x ∈ Icc u w) :
    |deriv (difference F eta cost i j g u w) x| ≤
      (PairArea.curve F eta i j (PairArea.peak eta i j) - g) / GreenPoisson.flux F x := by
  rw [difference_deriv_on_band hb hx]
  have hxpos := hb.lower_pos.trans_le hx.1
  have hq := GreenPoisson.flux_pos hb.parameter hxpos
  have hg := curve_ge_on_band hb.parameter hb.premium hb.labels hb.midpoint hb.lower_pos
    hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hx.1 hx.2
  rw [abs_div, abs_of_pos hq, abs_of_nonpos (sub_nonpos.mpr hg)]
  apply div_le_div_of_nonneg_right _ hq.le
  have hp := PairArea.curve_le_peak hb.parameter hb.premium hb.labels hb.midpoint hxpos.le
  linarith

/-- Inactive-label residual bound on the actual active band. The supplied
gap is only a pointwise comparison of the three explicit running rewards. -/
theorem generator_bias_residual_le (hb : Band F eta cost i j g u w) {x k δ : ℝ}
    (hx : x ∈ Ioo u w)
    (hl : difference F eta cost i j g u w x ≠ -HuberPositivePart.epsilon cost)
    (hr : difference F eta cost i j g u w x ≠ HuberPositivePart.epsilon cost)
    (hgap_i : GeneratorIdentity.reward eta k x + δ ≤ GeneratorIdentity.reward eta i x)
    (hgap_j : GeneratorIdentity.reward eta k x + δ ≤ GeneratorIdentity.reward eta j x) :
    GeneratorIdentity.generator F (bias F eta cost i j g u w) x +
        GeneratorIdentity.reward eta k x - g ≤
      -δ + (x / F) / cost *
        ((PairArea.curve F eta i j (PairArea.peak eta i j) - g) / GreenPoisson.flux F x) ^ 2 := by
  have hp := HuberPositivePart.psi_deriv_mem_Icc hb.cost_pos (difference F eta cost i j g u w x)
  have hs := HuberPositivePart.psi_second_deriv_mem_Icc_of_ne hb.cost_pos hl hr
  have hderiv := difference_deriv_abs_le hb ⟨hx.1.le, hx.2.le⟩
  have hbnd0 : 0 ≤ (PairArea.curve F eta i j (PairArea.peak eta i j) - g) /
      GreenPoisson.flux F x := (abs_nonneg _).trans hderiv
  have hsq : (deriv (difference F eta cost i j g u w) x) ^ 2 ≤
      ((PairArea.curve F eta i j (PairArea.peak eta i j) - g) / GreenPoisson.flux F x) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hbnd0).mpr hderiv
  have hxF : 0 ≤ x / F := div_nonneg (hb.lower_pos.trans hx.1).le
    (ThetaKernel.parameter_pos hb.parameter).le
  have herror := mul_le_mul_of_nonneg_left
    (mul_le_mul hs.2 hsq (sq_nonneg _) (div_nonneg zero_le_one hb.cost_pos.le)) hxF
  have hgapL := mul_nonneg (sub_nonneg.mpr hp.2)
    (sub_nonneg.mpr hgap_i)
  have hgapU := mul_nonneg hp.1 (sub_nonneg.mpr hgap_j)
  rw [generator_bias_on_band hb hx hl hr]
  have hnorm : (x / F) * (1 / cost *
      ((PairArea.curve F eta i j (PairArea.peak eta i j) - g) / GreenPoisson.flux F x) ^ 2) =
      (x / F) / cost *
      ((PairArea.curve F eta i j (PairArea.peak eta i j) - g) / GreenPoisson.flux F x) ^ 2 := by ring
  rw [hnorm] at herror
  nlinarith

/-- All three biases share the intervention strip around the maximum of
the two original active biases. -/
theorem all_bias_mem_strip (hb : Band F eta cost i j g u w) (x : ℝ) :
    let lo := lowerBias F eta cost i j g u x
    let hi := upperBias F eta i j g w x
    lo ∈ Icc (max lo hi - cost) (max lo hi) ∧
    hi ∈ Icc (max lo hi - cost) (max lo hi) ∧
    bias F eta cost i j g u w x ∈ Icc (max lo hi - cost) (max lo hi) := by
  have hd := difference_abs_le_of_area hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq x
  rw [abs_le] at hd
  dsimp [difference] at hd
  dsimp
  refine ⟨⟨?_, le_max_left _ _⟩, ⟨?_, le_max_right _ _⟩, bias_mem_strip hb x⟩
  · rcases le_total (lowerBias F eta cost i j g u x) (upperBias F eta i j g w x) with h | h
    · rw [max_eq_right h]
      linarith [hd.2]
    · rw [max_eq_left h]
      linarith [hb.cost_pos]
  · rcases le_total (lowerBias F eta cost i j g u x) (upperBias F eta i j g w x) with h | h
    · rw [max_eq_right h]
      linarith [hb.cost_pos]
    · rw [max_eq_left h]
      linarith [hd.1]

end Switching.ActivePairHuber
end
