import Switching.GreenPoisson
import Switching.CycleNumerator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Green occupation measures on the positive state space

For an interior interval `0 < a ≤ b`, the upward and downward weights are
actual integrals of the reciprocal Gamma-normalized flux, with complementary
state indicators. Multiplying the explicit Gamma law by these weights gives
finite positive-state measures. Their sum is the reciprocal-flux duration
times the Gamma law, and adjacent integration intervals add as measures.
Fubini transport is proved for every signed Gamma-integrable reward using
an integrable product with a measurable half-plane indicator.

These are deterministic measure constructions; no hitting time, diffusion,
or stochastic occupation identity is asserted.
-/

noncomputable section
namespace Switching.GreenOccupationKernel

open MeasureTheory Set Filter
open scoped Topology

/-- Only values on the interior integration interval are used in the weights. -/
def reciprocalFlux (F t : ℝ) : ℝ := (GreenPoisson.flux F t)⁻¹

def upwardWeight (F a b x : ℝ) : ℝ :=
  ∫ t in Ioc a b, if x ≤ t then reciprocalFlux F t else 0

def downwardWeight (F a b x : ℝ) : ℝ :=
  ∫ t in Ioc a b, if t < x then reciprocalFlux F t else 0

def upwardMeasure (F a b : ℝ) : Measure ℝ :=
  (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (upwardWeight F a b x))

def downwardMeasure (F a b : ℝ) : Measure ℝ :=
  (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (downwardWeight F a b x))

theorem reciprocalFlux_measurable {F : ℝ} (hF : 1 < F) : Measurable (reciprocalFlux F) := by
  have hc : Continuous (GreenPoisson.flux F) :=
    (continuous_id.mul (GammaMeasure.density_continuous hF)).div_const F
  exact hc.measurable.inv

theorem reciprocalFlux_pos {F t : ℝ} (hF : 1 < F) (ht : 0 < t) :
    0 < reciprocalFlux F t := inv_pos.mpr (GreenPoisson.flux_pos hF ht)

theorem reciprocalFlux_intervalIntegrable {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (reciprocalFlux F) volume a b :=
  CycleNumerator.reciprocal_flux_intervalIntegrable hF ha hab

theorem upward_integrand_integrable {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntegrableOn (fun t => if x ≤ t then reciprocalFlux F t else 0) (Ioc a b) volume := by
  exact ((reciprocalFlux_intervalIntegrable hF ha hab).1.indicator measurableSet_Ici)

theorem downward_integrand_integrable {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntegrableOn (fun t => if t < x then reciprocalFlux F t else 0) (Ioc a b) volume := by
  exact ((reciprocalFlux_intervalIntegrable hF ha hab).1.indicator measurableSet_Iio)

theorem upwardWeight_measurable {F : ℝ} (hF : 1 < F) (a b : ℝ) :
    Measurable (upwardWeight F a b) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      if p.1 ≤ p.2 then reciprocalFlux F p.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((reciprocalFlux_measurable hF).comp measurable_snd) measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem downwardWeight_measurable {F : ℝ} (hF : 1 < F) (a b : ℝ) :
    Measurable (downwardWeight F a b) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then reciprocalFlux F p.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((reciprocalFlux_measurable hF).comp measurable_snd) measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem upwardWeight_nonneg {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (x : ℝ) :
    0 ≤ upwardWeight F a b x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  split_ifs
  · exact (reciprocalFlux_pos hF (ha.trans ht.1)).le
  · exact le_rfl

theorem downwardWeight_nonneg {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (x : ℝ) :
    0 ≤ downwardWeight F a b x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  split_ifs
  · exact (reciprocalFlux_pos hF (ha.trans ht.1)).le
  · exact le_rfl

/-- The complementary state indicators partition every reciprocal-flux slice. -/
theorem weights_add {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    upwardWeight F a b x + downwardWeight F a b x = CycleNumerator.duration F a b := by
  rw [upwardWeight, downwardWeight, ← integral_add
    (upward_integrand_integrable hF ha hab x) (downward_integrand_integrable hF ha hab x)]
  unfold CycleNumerator.duration
  rw [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    by_cases h : x ≤ t <;> simp [h, not_lt_of_ge, lt_of_not_ge, reciprocalFlux,
      GreenPoisson.flux]

theorem upwardWeight_le_duration {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    upwardWeight F a b x ≤ CycleNumerator.duration F a b := by
  rw [← weights_add hF ha hab x]
  exact le_add_of_nonneg_right (downwardWeight_nonneg hF ha x)

theorem downwardWeight_le_duration {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    downwardWeight F a b x ≤ CycleNumerator.duration F a b := by
  rw [← weights_add hF ha hab x]
  exact le_add_of_nonneg_left (upwardWeight_nonneg hF ha x)

/-- The two actual measures have exactly the Gamma marginal times duration. -/
theorem upward_add_downward {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    upwardMeasure F a b + downwardMeasure F a b =
      ENNReal.ofReal (CycleNumerator.duration F a b) • GammaMeasure.law F := by
  rw [upwardMeasure, downwardMeasure, ← withDensity_add_left
    (upwardWeight_measurable hF a b).ennreal_ofReal]
  have heq : (fun x => ENNReal.ofReal (upwardWeight F a b x)) +
      (fun x => ENNReal.ofReal (downwardWeight F a b x)) =
      fun _ => ENNReal.ofReal (CycleNumerator.duration F a b) := by
    funext x
    rw [Pi.add_apply, ← ENNReal.ofReal_add (upwardWeight_nonneg hF ha x)
      (downwardWeight_nonneg hF ha x), weights_add hF ha hab]
  rw [heq, withDensity_const]

theorem upwardMeasure_le {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    upwardMeasure F a b ≤ ENNReal.ofReal (CycleNumerator.duration F a b) • GammaMeasure.law F := by
  rw [← upward_add_downward hF ha hab]
  exact le_add_of_nonneg_right bot_le

theorem downwardMeasure_le {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    downwardMeasure F a b ≤ ENNReal.ofReal (CycleNumerator.duration F a b) • GammaMeasure.law F := by
  rw [← upward_add_downward hF ha hab]
  exact le_add_of_nonneg_left bot_le

theorem upwardMeasure_finite {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    IsFiniteMeasure (upwardMeasure F a b) := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have := (GammaMeasure.law F).smul_finite
    (c := ENNReal.ofReal (CycleNumerator.duration F a b)) ENNReal.ofReal_ne_top
  exact isFiniteMeasure_of_le _ (upwardMeasure_le hF ha hab)

theorem downwardMeasure_finite {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    IsFiniteMeasure (downwardMeasure F a b) := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have := (GammaMeasure.law F).smul_finite
    (c := ENNReal.ofReal (CycleNumerator.duration F a b)) ENNReal.ofReal_ne_top
  exact isFiniteMeasure_of_le _ (downwardMeasure_le hF ha hab)

theorem upwardMeasure_positive (F a b : ℝ) : ∀ᵐ x ∂upwardMeasure F a b, 0 < x := by
  apply (withDensity_absolutelyContinuous (GammaMeasure.law F) _).ae_le
  change ∀ᵐ x ∂GammaMeasure.law F, 0 < x
  rw [ae_iff]
  simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F

theorem downwardMeasure_positive (F a b : ℝ) : ∀ᵐ x ∂downwardMeasure F a b, 0 < x := by
  apply (withDensity_absolutelyContinuous (GammaMeasure.law F) _).ae_le
  change ∀ᵐ x ∂GammaMeasure.law F, 0 < x
  rw [ae_iff]
  simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F

theorem integrable_upward {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    Integrable r (upwardMeasure F a b) :=
  (hr.smul_measure ENNReal.ofReal_ne_top).mono_measure (upwardMeasure_le hF ha hab)

theorem integrable_downward {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    Integrable r (downwardMeasure F a b) :=
  (hr.smul_measure ENNReal.ofReal_ne_top).mono_measure (downwardMeasure_le hF ha hab)

theorem upwardWeight_add_adjacent {F a b c : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    upwardWeight F a b x + upwardWeight F b c x = upwardWeight F a c x := by
  have hiab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (upward_integrand_integrable hF ha hab x)
  have hibc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
    (upward_integrand_integrable hF (ha.trans_le hab) hbc x)
  simpa only [upwardWeight, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le (hab.trans hbc)] using
    intervalIntegral.integral_add_adjacent_intervals hiab hibc

theorem downwardWeight_add_adjacent {F a b c : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    downwardWeight F a b x + downwardWeight F b c x = downwardWeight F a c x := by
  have hiab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (downward_integrand_integrable hF ha hab x)
  have hibc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
    (downward_integrand_integrable hF (ha.trans_le hab) hbc x)
  simpa only [downwardWeight, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le (hab.trans hbc)] using
    intervalIntegral.integral_add_adjacent_intervals hiab hibc

theorem upward_add_adjacent {F a b c : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    upwardMeasure F a b + upwardMeasure F b c = upwardMeasure F a c := by
  rw [upwardMeasure, upwardMeasure, ← withDensity_add_left
    (upwardWeight_measurable hF a b).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (upwardWeight_nonneg hF ha x)
    (upwardWeight_nonneg hF (ha.trans_le hab) x), upwardWeight_add_adjacent hF ha hab hbc]

theorem downward_add_adjacent {F a b c : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    downwardMeasure F a b + downwardMeasure F b c = downwardMeasure F a c := by
  rw [downwardMeasure, downwardMeasure, ← withDensity_add_left
    (downwardWeight_measurable hF a b).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (downwardWeight_nonneg hF ha x)
    (downwardWeight_nonneg hF (ha.trans_le hab) x), downwardWeight_add_adjacent hF ha hab hbc]

theorem integral_upward_eq_weighted {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (r : ℝ → ℝ) :
    (∫ x, r x ∂upwardMeasure F a b) = ∫ x, r x * upwardWeight F a b x ∂GammaMeasure.law F := by
  rw [upwardMeasure, integral_withDensity_eq_integral_toReal_smul
    (upwardWeight_measurable hF a b).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (upwardWeight_nonneg hF ha x)]
    exact mul_comm _ _

theorem integral_downward_eq_weighted {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (r : ℝ → ℝ) :
    (∫ x, r x ∂downwardMeasure F a b) = ∫ x, r x * downwardWeight F a b x ∂GammaMeasure.law F := by
  rw [downwardMeasure, integral_withDensity_eq_integral_toReal_smul
    (downwardWeight_measurable hF a b).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (downwardWeight_nonneg hF ha x)]
    exact mul_comm _ _

/-- Fubini transport for a signed integrable reward, proved on the actual
product of the Gamma law and the interior reciprocal-flux interval. -/
theorem integral_upward {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    (∫ x, r x ∂upwardMeasure F a b) =
      ∫ t in a..b, (∫ x in Iic t, r x ∂GammaMeasure.law F) / GreenPoisson.flux F t := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have hint : Integrable (fun p : ℝ × ℝ =>
      r p.1 * (if p.1 ≤ p.2 then reciprocalFlux F p.2 else 0))
      ((GammaMeasure.law F).prod (volume.restrict (Ioc a b))) := by
    have hh := (hr.mul_prod (reciprocalFlux_intervalIntegrable hF ha hab).1).indicator
      (measurableSet_le measurable_fst measurable_snd)
    convert hh using 1
    funext p
    by_cases hp : p.1 ≤ p.2 <;> simp [indicator, hp]
  rw [integral_upward_eq_weighted hF ha, intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ x, (∫ t in Ioc a b,
        r x * (if x ≤ t then reciprocalFlux F t else 0)) ∂GammaMeasure.law F := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_const_mul _ _).symm
    _ = ∫ t in Ioc a b, ∫ x,
        r x * (if x ≤ t then reciprocalFlux F t else 0) ∂GammaMeasure.law F :=
      integral_integral_swap hint
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        have heq : (fun x => r x * (if x ≤ t then reciprocalFlux F t else 0)) =
            (Iic t).indicator (fun x => r x * reciprocalFlux F t) := by
          funext x
          by_cases hx : x ≤ t <;> simp [indicator, hx]
        rw [heq, integral_indicator measurableSet_Iic, integral_mul_const]
        rfl

/-- The downward transport uses the complementary upper tail. -/
theorem integral_downward {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    (∫ x, r x ∂downwardMeasure F a b) =
      ∫ t in a..b, (∫ x in Ioi t, r x ∂GammaMeasure.law F) / GreenPoisson.flux F t := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have hint : Integrable (fun p : ℝ × ℝ =>
      r p.1 * (if p.2 < p.1 then reciprocalFlux F p.2 else 0))
      ((GammaMeasure.law F).prod (volume.restrict (Ioc a b))) := by
    have hh := (hr.mul_prod (reciprocalFlux_intervalIntegrable hF ha hab).1).indicator
      (measurableSet_lt measurable_snd measurable_fst)
    convert hh using 1
    funext p
    by_cases hp : p.2 < p.1 <;> simp [indicator, hp]
  rw [integral_downward_eq_weighted hF ha, intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ x, (∫ t in Ioc a b,
        r x * (if t < x then reciprocalFlux F t else 0)) ∂GammaMeasure.law F := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_const_mul _ _).symm
    _ = ∫ t in Ioc a b, ∫ x,
        r x * (if t < x then reciprocalFlux F t else 0) ∂GammaMeasure.law F :=
      integral_integral_swap hint
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        have heq : (fun x => r x * (if t < x then reciprocalFlux F t else 0)) =
            (Ioi t).indicator (fun x => r x * reciprocalFlux F t) := by
          funext x
          by_cases hx : t < x <;> simp [indicator, hx]
        rw [heq, integral_indicator measurableSet_Ioi, integral_mul_const]
        rfl

end Switching.GreenOccupationKernel
end
