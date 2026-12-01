import Switching.PairBandOccupation
import Switching.BalancedPremium

/-!
# An actual four-threshold compact-balanced measure vector

Labels `0,1,2 : Fin 3` represent leverages `1,2,3`. The four positive
states are ordered `gamma < a < zeta < beta`. Middle occupation is defined
by an explicitly nonnegative Gamma density, not by subtracting measures.
The atomic flows are `1→3` at `a`, `3→2` at `zeta`, `2→3` at `gamma`,
and `2→1` at `beta`, normalized by the reciprocal-flux integral from
`a` to `beta`. These are original compact-balanced measure vectors,
without an assertion of diffusion or stochastic-policy realization.
-/

noncomputable section
namespace Switching.FourThresholdOccupation
open MeasureTheory Set Filter GreenOccupationKernel
open scoped BigOperators ENNReal

structure Ordered (gamma a zeta beta : ℝ) : Prop where
  gamma_pos : 0 < gamma
  gamma_lt_entry : gamma < a
  entry_lt_middle : a < zeta
  middle_lt_exit : zeta < beta

variable {F gamma a zeta beta : ℝ}

namespace Ordered

theorem entry_pos (ho : Ordered gamma a zeta beta) : 0 < a :=
  ho.gamma_pos.trans ho.gamma_lt_entry

theorem middle_pos (ho : Ordered gamma a zeta beta) : 0 < zeta :=
  ho.entry_pos.trans ho.entry_lt_middle

theorem exit_pos (ho : Ordered gamma a zeta beta) : 0 < beta :=
  ho.middle_pos.trans ho.middle_lt_exit

theorem gamma_lt_middle (ho : Ordered gamma a zeta beta) : gamma < zeta :=
  ho.gamma_lt_entry.trans ho.entry_lt_middle

theorem entry_lt_exit (ho : Ordered gamma a zeta beta) : a < beta :=
  ho.entry_lt_middle.trans ho.middle_lt_exit

end Ordered

def duration (F a beta : ℝ) : ℝ := CycleNumerator.duration F a beta

def mixingRatio (F gamma zeta beta : ℝ) : ℝ :=
  CycleNumerator.duration F zeta beta / CycleNumerator.duration F gamma zeta

def rawMiddleDensity (F gamma zeta beta x : ℝ) : ℝ :=
  upwardWeight F zeta beta x - mixingRatio F gamma zeta beta * upwardWeight F gamma zeta x

def rawMiddle (F gamma zeta beta : ℝ) : Measure ℝ :=
  (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (rawMiddleDensity F gamma zeta beta x))

def rawOccupation (F gamma a zeta beta : ℝ) : Fin 3 → Measure ℝ :=
  ![downwardMeasure F a beta, rawMiddle F gamma zeta beta,
    upwardMeasure F a zeta + ENNReal.ofReal (mixingRatio F gamma zeta beta) • upwardMeasure F gamma zeta]

def atomEdge : Fin 4 → OccupationGap.Edge (Fin 3) :=
  ![⟨(0, 2), by decide⟩, ⟨(2, 1), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 0), by decide⟩]

def atomPoint (gamma a zeta beta : ℝ) : Fin 4 → ℝ := ![a, zeta, gamma, beta]

def atomRate (F gamma zeta beta : ℝ) : Fin 4 → ℝ :=
  ![1, 1 + mixingRatio F gamma zeta beta, mixingRatio F gamma zeta beta, 1]

def rawSwitching (F gamma a zeta beta : ℝ) (e : OccupationGap.Edge (Fin 3)) : Measure ℝ :=
  ∑ r : Fin 4, if atomEdge r = e then
    ENNReal.ofReal (atomRate F gamma zeta beta r) • Measure.dirac (atomPoint gamma a zeta beta r)
    else 0

def occupation (F gamma a zeta beta : ℝ) (i : Fin 3) : Measure ℝ :=
  (ENNReal.ofReal (duration F a beta))⁻¹ • rawOccupation F gamma a zeta beta i

def switching (F gamma a zeta beta : ℝ) (e : OccupationGap.Edge (Fin 3)) : Measure ℝ :=
  (ENNReal.ofReal (duration F a beta))⁻¹ • rawSwitching F gamma a zeta beta e

theorem duration_pos (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    0 < duration F a beta := CycleNumerator.duration_pos hF ho.entry_pos ho.entry_lt_exit

theorem mixingRatio_pos (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    0 < mixingRatio F gamma zeta beta :=
  div_pos (CycleNumerator.duration_pos hF ho.middle_pos ho.middle_lt_exit)
    (CycleNumerator.duration_pos hF ho.gamma_pos ho.gamma_lt_middle)

theorem mixingRatio_mul_duration (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    mixingRatio F gamma zeta beta * CycleNumerator.duration F gamma zeta =
      CycleNumerator.duration F zeta beta := by
  exact div_mul_cancel₀ _ (CycleNumerator.duration_pos hF ho.gamma_pos ho.gamma_lt_middle).ne'

theorem rawMiddleDensity_nonneg (hF : 1 < F) (ho : Ordered gamma a zeta beta) (x : ℝ) :
    0 ≤ rawMiddleDensity F gamma zeta beta x := by
  unfold rawMiddleDensity
  by_cases hx : x ≤ zeta
  · rw [PairBandOccupation.upwardWeight_of_le ho.middle_lt_exit.le hx]
    have hh := mul_le_mul_of_nonneg_left
      (upwardWeight_le_duration hF ho.gamma_pos ho.gamma_lt_middle.le x)
      (mixingRatio_pos hF ho).le
    rw [mixingRatio_mul_duration hF ho] at hh
    exact sub_nonneg.mpr hh
  · rw [PairBandOccupation.upwardWeight_of_ge (le_of_not_ge hx), mul_zero, sub_zero]
    exact upwardWeight_nonneg hF ho.middle_pos x

theorem rawMiddleDensity_measurable (hF : 1 < F) (gamma zeta beta : ℝ) :
    Measurable (rawMiddleDensity F gamma zeta beta) :=
  (upwardWeight_measurable hF zeta beta).sub
    ((upwardWeight_measurable hF gamma zeta).const_mul _)

theorem rawMiddleDensity_eq_zero_of_le (hF : 1 < F)
    (ho : Ordered gamma a zeta beta) {x : ℝ} (hx : x ≤ gamma) :
    rawMiddleDensity F gamma zeta beta x = 0 := by
  unfold rawMiddleDensity
  rw [PairBandOccupation.upwardWeight_of_le ho.middle_lt_exit.le (hx.trans ho.gamma_lt_middle.le),
    PairBandOccupation.upwardWeight_of_le ho.gamma_lt_middle.le hx,
    PairBandOccupation.duration, PairBandOccupation.duration, mixingRatio_mul_duration hF ho, sub_self]

theorem rawMiddleDensity_eq_zero_of_ge (ho : Ordered gamma a zeta beta)
    {x : ℝ} (hx : beta ≤ x) : rawMiddleDensity F gamma zeta beta x = 0 := by
  simp [rawMiddleDensity, PairBandOccupation.upwardWeight_of_ge hx,
    PairBandOccupation.upwardWeight_of_ge (ho.middle_lt_exit.le.trans hx)]

/-- A positive-measure identity, avoiding subtraction of nonnegative measures. -/
theorem middle_add_upward (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    rawMiddle F gamma zeta beta +
      ENNReal.ofReal (mixingRatio F gamma zeta beta) • upwardMeasure F gamma zeta =
        upwardMeasure F zeta beta := by
  rw [rawMiddle, upwardMeasure, ← withDensity_smul _ (upwardWeight_measurable hF gamma zeta).ennreal_ofReal,
    ← withDensity_add_left (rawMiddleDensity_measurable hF gamma zeta beta).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (mixingRatio_pos hF ho).le,
    ← ENNReal.ofReal_add (rawMiddleDensity_nonneg hF ho x)
      (mul_nonneg (mixingRatio_pos hF ho).le (upwardWeight_nonneg hF ho.gamma_pos x))]
  congr 1
  unfold rawMiddleDensity
  ring

theorem rawMiddle_le (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    rawMiddle F gamma zeta beta ≤ upwardMeasure F zeta beta := by
  rw [← middle_add_upward hF ho]
  exact le_add_of_nonneg_right bot_le

theorem rawMiddle_finite (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    IsFiniteMeasure (rawMiddle F gamma zeta beta) := by
  have := upwardMeasure_finite hF ho.middle_pos ho.middle_lt_exit.le
  exact isFiniteMeasure_of_le _ (rawMiddle_le hF ho)

theorem integrable_rawMiddle (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    Integrable r (rawMiddle F gamma zeta beta) :=
  (integrable_upward hF ho.middle_pos ho.middle_lt_exit.le hr).mono_measure (rawMiddle_le hF ho)

theorem integral_rawMiddle (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    {r : ℝ → ℝ} (hr : Integrable r (GammaMeasure.law F)) :
    (∫ x, r x ∂rawMiddle F gamma zeta beta) =
      (∫ x, r x ∂upwardMeasure F zeta beta) -
        mixingRatio F gamma zeta beta * ∫ x, r x ∂upwardMeasure F gamma zeta := by
  have he := congrArg (fun μ : Measure ℝ => ∫ x, r x ∂μ) (middle_add_upward hF ho)
  rw [integral_add_measure (integrable_rawMiddle hF ho hr)
    ((integrable_upward hF ho.gamma_pos ho.gamma_lt_middle.le hr).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (mixingRatio_pos hF ho).le] at he
  linarith

theorem rawOccupation_sum (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    (∑ i, rawOccupation F gamma a zeta beta i) =
      ENNReal.ofReal (duration F a beta) • GammaMeasure.law F := by
  simp only [rawOccupation, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  calc
    _ = downwardMeasure F a beta + (upwardMeasure F a zeta +
        (rawMiddle F gamma zeta beta +
        ENNReal.ofReal (mixingRatio F gamma zeta beta) • upwardMeasure F gamma zeta)) := by ac_rfl
    _ = downwardMeasure F a beta + upwardMeasure F a beta := by
      rw [middle_add_upward hF ho, upward_add_adjacent hF ho.entry_pos
        ho.entry_lt_middle.le ho.middle_lt_exit.le]
    _ = _ := by rw [add_comm]; exact upward_add_downward hF ho.entry_pos ho.entry_lt_exit.le

theorem occupation_sum (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    (∑ i, occupation F gamma a zeta beta i) = GammaMeasure.law F := by
  unfold occupation
  rw [← Finset.smul_sum, rawOccupation_sum hF ho, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (duration_pos hF ho)).ne'
      ENNReal.ofReal_ne_top, one_smul]

theorem atomRate_nonneg (hF : 1 < F) (ho : Ordered gamma a zeta beta) (r : Fin 4) :
    0 ≤ atomRate F gamma zeta beta r := by
  have hr := (mixingRatio_pos hF ho).le
  fin_cases r <;> simp [atomRate, hr, add_nonneg zero_le_one hr]

instance rawSwitching_finite (F gamma a zeta beta : ℝ) (e : OccupationGap.Edge (Fin 3)) :
    IsFiniteMeasure (rawSwitching F gamma a zeta beta e) := by
  unfold rawSwitching
  have : ∀ r : Fin 4, IsFiniteMeasure (if atomEdge r = e then
      ENNReal.ofReal (atomRate F gamma zeta beta r) • Measure.dirac (atomPoint gamma a zeta beta r)
      else 0) := by
    intro r
    split_ifs
    · exact (Measure.dirac (atomPoint gamma a zeta beta r)).smul_finite ENNReal.ofReal_ne_top
    · infer_instance
  infer_instance

theorem rawSwitching_integral (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (e : OccupationGap.Edge (Fin 3)) (r : ℝ → ℝ) :
    (∫ x, r x ∂rawSwitching F gamma a zeta beta e) =
      ∑ t : Fin 4, if atomEdge t = e then atomRate F gamma zeta beta t *
        r (atomPoint gamma a zeta beta t) else 0 := by
  unfold rawSwitching
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp [integral_smul_measure, atomRate_nonneg hF ho t]
  · intro t _
    split_ifs
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · simp

theorem rawSwitching_test_sum (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (H : OccupationGap.Edge (Fin 3) → ℝ) (r : ℝ → ℝ) :
    (∑ e, H e * ∫ x, r x ∂rawSwitching F gamma a zeta beta e) =
      ∑ t : Fin 4, H (atomEdge t) * atomRate F gamma zeta beta t * r (atomPoint gamma a zeta beta t) := by
  simp_rw [rawSwitching_integral hF ho, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [mul_ite, mul_assoc]

theorem rawSwitching_incoming (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (i : Fin 3) (r : ℝ → ℝ) :
    (∑ e, if e.val.2 = i then ∫ x, r x ∂rawSwitching F gamma a zeta beta e else 0) =
      ![r beta, (1 + mixingRatio F gamma zeta beta) * r zeta,
        r a + mixingRatio F gamma zeta beta * r gamma] i := by
  have hh := rawSwitching_test_sum hF ho (fun e => if e.val.2 = i then 1 else 0) r
  simp only [ite_mul, one_mul, zero_mul] at hh
  rw [hh]
  fin_cases i <;> simp [atomEdge, atomRate, atomPoint, Fin.sum_univ_succ]

theorem rawSwitching_outgoing (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (i : Fin 3) (r : ℝ → ℝ) :
    (∑ e, if e.val.1 = i then ∫ x, r x ∂rawSwitching F gamma a zeta beta e else 0) =
      ![r a, mixingRatio F gamma zeta beta * r gamma + r beta,
        (1 + mixingRatio F gamma zeta beta) * r zeta] i := by
  have hh := rawSwitching_test_sum hF ho (fun e => if e.val.1 = i then 1 else 0) r
  simp only [ite_mul, one_mul, zero_mul] at hh
  rw [hh]
  fin_cases i <;> simp [atomEdge, atomRate, atomPoint, Fin.sum_univ_succ]

theorem rawSwitching_mass (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    (∑ e, (rawSwitching F gamma a zeta beta e).real univ) =
      3 + 2 * mixingRatio F gamma zeta beta := by
  have hh := rawSwitching_test_sum hF ho (fun _ => 1) (fun _ => 1)
  simp [atomRate, Fin.sum_univ_succ] at hh
  linarith

theorem rawSwitching_positive (ho : Ordered gamma a zeta beta)
    (e : OccupationGap.Edge (Fin 3)) : ∀ᵐ x ∂rawSwitching F gamma a zeta beta e, 0 < x := by
  unfold rawSwitching
  rw [ae_finsetSum_measure_iff]
  intro t _
  split_ifs
  · apply Measure.ae_smul_measure
    rw [ae_dirac_iff measurableSet_Ioi]
    fin_cases t <;> simp [atomPoint, ho.gamma_pos, ho.entry_pos, ho.middle_pos, ho.exit_pos]
  · simp

theorem rawOccupation_generator (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (i : Fin 3) (φ : CompactBalance.TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂rawOccupation F gamma a zeta beta i) =
      ![φ a - φ beta,
        φ beta + mixingRatio F gamma zeta beta * φ gamma - (1 + mixingRatio F gamma zeta beta) * φ zeta,
        (1 + mixingRatio F gamma zeta beta) * φ zeta - φ a - mixingRatio F gamma zeta beta * φ gamma] i := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have hi := φ.generator_integrable F (GammaMeasure.law F)
  fin_cases i
  · exact GreenOccupationIdentities.integral_generator_downward hF ho.entry_pos ho.entry_lt_exit.le φ
  · change (∫ x, GeneratorIdentity.generator F φ x ∂rawMiddle F gamma zeta beta) =
      φ beta + mixingRatio F gamma zeta beta * φ gamma - (1 + mixingRatio F gamma zeta beta) * φ zeta
    rw [integral_rawMiddle hF ho hi,
      GreenOccupationIdentities.integral_generator_upward hF ho.middle_pos ho.middle_lt_exit.le,
      GreenOccupationIdentities.integral_generator_upward hF ho.gamma_pos ho.gamma_lt_middle.le]
    ring
  · change (∫ x, GeneratorIdentity.generator F φ x ∂(upwardMeasure F a zeta +
        ENNReal.ofReal (mixingRatio F gamma zeta beta) • upwardMeasure F gamma zeta)) =
      (1 + mixingRatio F gamma zeta beta) * φ zeta - φ a - mixingRatio F gamma zeta beta * φ gamma
    rw [integral_add_measure (integrable_upward hF ho.entry_pos ho.entry_lt_middle.le hi)
      ((integrable_upward hF ho.gamma_pos ho.gamma_lt_middle.le hi).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (mixingRatio_pos hF ho).le,
      GreenOccupationIdentities.integral_generator_upward hF ho.entry_pos ho.entry_lt_middle.le,
      GreenOccupationIdentities.integral_generator_upward hF ho.gamma_pos ho.gamma_lt_middle.le]
    ring

theorem raw_satisfies (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    CompactBalance.Satisfies F (rawOccupation F gamma a zeta beta) (rawSwitching F gamma a zeta beta) := by
  intro i φ
  unfold CompactBalance.labelBalance
  rw [rawOccupation_generator hF ho, rawSwitching_incoming hF ho, rawSwitching_outgoing hF ho]
  fin_cases i <;> simp
  ring

theorem satisfies (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    CompactBalance.Satisfies F (occupation F gamma a zeta beta) (switching F gamma a zeta beta) := by
  intro i φ
  change CompactBalance.labelBalance F
    (fun j => (ENNReal.ofReal (duration F a beta))⁻¹ • rawOccupation F gamma a zeta beta j)
    (fun e => (ENNReal.ofReal (duration F a beta))⁻¹ • rawSwitching F gamma a zeta beta e) i φ = 0
  rw [PathCycleOccupation.labelBalance_smul, raw_satisfies hF ho i φ, mul_zero]

theorem switching_finite (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (e : OccupationGap.Edge (Fin 3)) : IsFiniteMeasure (switching F gamma a zeta beta e) := by
  apply Measure.smul_finite
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (duration_pos hF ho)).ne'

theorem switching_positive (ho : Ordered gamma a zeta beta)
    (e : OccupationGap.Edge (Fin 3)) : ∀ᵐ x ∂switching F gamma a zeta beta e, 0 < x :=
  Measure.ae_smul_measure (rawSwitching_positive ho e) _

theorem gammaFeasible (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    StationaryAnchor.GammaFeasible F (occupation F gamma a zeta beta) (switching F gamma a zeta beta) :=
  ⟨occupation_sum hF ho, switching_finite hF ho, switching_positive ho, satisfies hF ho⟩

/-- The original feasibility definition has no Gamma-marginal premise. -/
theorem feasible (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    BalancedOccupation.Feasible F (occupation F gamma a zeta beta) (switching F gamma a zeta beta) :=
  (BalancedOccupation.feasible_iff_gamma hF _ _).mpr (gammaFeasible hF ho)

def policy (hF : 1 < F) (ho : Ordered gamma a zeta beta) : BalancedPremium.Policy F 2 :=
  ⟨(occupation F gamma a zeta beta, switching F gamma a zeta beta), feasible hF ho⟩

theorem switching_mass (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    (∑ e, (switching F gamma a zeta beta e).real univ) =
      (3 + 2 * mixingRatio F gamma zeta beta) / duration F a beta := by
  simp only [switching, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (duration_pos hF ho).le]
  rw [← Finset.mul_sum, rawSwitching_mass hF ho]
  exact mul_comm _ _

end Switching.FourThresholdOccupation
end
