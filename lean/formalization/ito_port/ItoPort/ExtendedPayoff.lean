import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-!
# Finite-horizon payoff with infinite expected switching count

A pathwise finite, measurable natural-valued count may have infinite expectation.
For an integrable running reward and strictly positive cost, the actual net payoff
has integrable positive part and infinite negative-part integral. Its one-sided
extended expectation is therefore minus infinity.

At the pinned mathlib version the real Bochner integral is totalized and is not
an extended expectation. We explicitly define the latter using the existing
ENNReal lower integrals and EReal arithmetic, on the domain of measurable random
variables with integrable positive part. This excludes the indeterminate
infinity-minus-infinity case. Agreement with the ordinary integral is proved
when the entire random variable is integrable.

The result concerns one finite horizon. Instantiating `R` with the accumulated
running reward and `N` with the actual switch count requires those objects and
the stated measurability/integrability. No long-run objective or CIR process is
constructed in this module.
-/

noncomputable section

namespace ItoPort.ExtendedPayoff

open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A count is finite for every sample because its codomain is `ℕ`. -/
def payoff (c : ℝ) (R : Ω → ℝ) (N : Ω → ℕ) (ω : Ω) : ℝ :=
  R ω - c * (N ω : ℝ)

/-- A one-sided extended expectation on its mathematically unambiguous domain.
The proof arguments certify measurability and exclude an infinite positive part. -/
def expectation (μ : Measure Ω) (Y : Ω → ℝ)
    (_hY : AEStronglyMeasurable Y μ)
    (_hpos : Integrable (fun ω => max (Y ω) 0) μ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ) : EReal)

theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · have hle : r ≤ 0 := le_of_not_ge hr
    simp only [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hle]

/-- The domain proof forces the positive lower integral to be finite. -/
theorem positive_lintegral_ne_top {Y : Ω → ℝ}
    (hpos : Integrable (fun ω => max (Y ω) 0) μ) :
    (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) ≠ ∞ := by
  have hp := (lintegral_ofReal_ne_top_iff_integrable
    hpos.aestronglyMeasurable (Eventually.of_forall fun ω => le_max_right (Y ω) 0)).2 hpos
  simpa only [ofReal_max_zero] using hp

/-- On integrable variables this definition agrees with the ordinary real integral. -/
theorem expectation_eq_integral {Y : Ω → ℝ} (hY : Integrable Y μ) :
    expectation μ Y hY.aestronglyMeasurable hY.pos_part = ((∫ ω, Y ω ∂μ : ℝ) : EReal) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY, EReal.coe_sub,
    EReal.coe_ennreal_toReal (positive_lintegral_ne_top hY.pos_part),
    EReal.coe_ennreal_toReal (positive_lintegral_ne_top hY.neg_part)]
  rfl

/-- The count's measurability is required explicitly; its expectation need not be finite. -/
theorem payoff_aestronglyMeasurable {R : Ω → ℝ} {N : Ω → ℕ} (hR : Integrable R μ)
    (hN : Measurable N) (c : ℝ) : AEStronglyMeasurable (payoff c R N) μ := by
  have hn : Measurable (fun ω => (N ω : ℝ)) := by fun_prop
  exact hR.aestronglyMeasurable.sub (hn.aestronglyMeasurable.const_mul c)

/-- Charging a nonnegative switching cost cannot enlarge the positive reward part. -/
theorem positivePart_integrable {R : Ω → ℝ} {N : Ω → ℕ} {c : ℝ}
    (hR : Integrable R μ) (hN : Measurable N) (hc : 0 ≤ c) :
    Integrable (fun ω => max (payoff c R N ω) 0) μ := by
  apply hR.pos_part.mono'
    ((show Continuous (fun r : ℝ => max r 0) from continuous_id.max continuous_const).comp_aestronglyMeasurable
      (payoff_aestronglyMeasurable hR hN c))
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_self _ (mul_nonneg hc (Nat.cast_nonneg _))) le_rfl

/-- Positive cost preserves the infinite lower expectation of the finite-valued count. -/
theorem cost_lintegral_eq_top {N : Ω → ℕ} {c : ℝ} (hc : 0 < c)
    (hNinf : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∞) :
    (∫⁻ ω, ENNReal.ofReal (c * (N ω : ℝ)) ∂μ) = ∞ := by
  simp_rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hNinf,
    ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))]

/-- Infinite expected switching cost must appear in the negative part of the net payoff.
The proof integrates the pointwise inequality `c N ≤ R⁺ + (R-cN)⁻`. -/
theorem negative_lintegral_eq_top {R : Ω → ℝ} {N : Ω → ℕ} {c : ℝ}
    (hR : Integrable R μ) (hc : 0 < c)
    (hNinf : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∞) :
    (∫⁻ ω, ENNReal.ofReal (-payoff c R N ω) ∂μ) = ∞ := by
  have hdom : (∫⁻ ω, ENNReal.ofReal (c * (N ω : ℝ)) ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (R ω) ∂μ) +
        ∫⁻ ω, ENNReal.ofReal (-payoff c R N ω) ∂μ := by
    calc
      (∫⁻ ω, ENNReal.ofReal (c * (N ω : ℝ)) ∂μ) ≤
          (∫⁻ ω, (ENNReal.ofReal (R ω) + ENNReal.ofReal (-payoff c R N ω)) ∂μ) := by
        apply lintegral_mono
        intro ω
        have hr : c * (N ω : ℝ) ≤ max (R ω) 0 + max (-payoff c R N ω) 0 := by
          dsimp [payoff]
          linarith [le_max_left (R ω) 0, le_max_left (-(R ω - c * (N ω : ℝ))) 0]
        calc
          ENNReal.ofReal (c * (N ω : ℝ)) ≤
              ENNReal.ofReal (max (R ω) 0 + max (-payoff c R N ω) 0) :=
            ENNReal.ofReal_le_ofReal hr
          _ = _ := by rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
            ofReal_max_zero, ofReal_max_zero]
      _ = _ := lintegral_add_left' hR.aestronglyMeasurable.aemeasurable.ennreal_ofReal _
  rw [cost_lintegral_eq_top hc hNinf, top_le_iff, ENNReal.add_eq_top] at hdom
  exact hdom.resolve_left (positive_lintegral_ne_top hR.pos_part)

/-- In particular, the real-valued payoff is not Bochner integrable in this branch. -/
theorem payoff_not_integrable {R : Ω → ℝ} {N : Ω → ℕ} {c : ℝ}
    (hR : Integrable R μ) (hc : 0 < c)
    (hNinf : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∞) : ¬ Integrable (payoff c R N) μ := by
  intro hY
  exact (positive_lintegral_ne_top hY.neg_part) (negative_lintegral_eq_top hR hc hNinf)

/-- The mathematically defined extended expectation of the actual payoff is minus infinity. -/
theorem expectation_payoff_eq_bot {R : Ω → ℝ} {N : Ω → ℕ} {c : ℝ}
    (hR : Integrable R μ) (hN : Measurable N) (hc : 0 < c)
    (hNinf : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∞) :
    expectation μ (payoff c R N) (payoff_aestronglyMeasurable hR hN c)
      (positivePart_integrable hR hN hc.le) = ⊥ := by
  unfold expectation
  rw [negative_lintegral_eq_top hR hc hNinf, EReal.coe_ennreal_top, EReal.sub_top]

end ItoPort.ExtendedPayoff
