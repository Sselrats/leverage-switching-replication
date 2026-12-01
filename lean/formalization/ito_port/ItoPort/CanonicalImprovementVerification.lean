import ItoPort.CIRSwitchingIto
import ItoPort.CalibratedPolicyGain
import ItoPort.PolicyInitializationGain

/-!
# Actual improvement from a calibrated clock correction

Two finite-piecewise-C2 analytic families supply the candidate bias and clock.
Subtracting the positive entry excess divided by the clock jump calibrates
every actual intervention at the charged cost. Its holding generator adds
the same positive constant to the candidate reward rate. Actual CIR switching
Itô and the existing truncation argument then derive count integrability and
gain; neither finite Itô identities, count integrability, nor gain is an input.

The stochastic adapter states its holding and indexed jump identifications
explicitly. Concrete policy geometry and analytic bias constructions discharge
these identifications in consumers; this file does not assert them for an
unspecified candidate bias.
-/

noncomputable section
namespace ItoPort.CanonicalImprovementVerification
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {n : ℕ} {F : ℝ} {u w : Fin (n + 1) → ℝ → ℝ}

/-- The clock-corrected family, with scalar coefficient kept explicit. -/
def corrected (u w : Fin (n + 1) → ℝ → ℝ) (c : ℝ) (i : Fin (n + 1)) (y : ℝ) : ℝ :=
  u i y - c * w i y

theorem corrected_measurable (hu : ∀ i, Measurable (u i))
    (hw : ∀ i, Measurable (w i)) (c : ℝ) (i : Fin (n + 1)) :
    Measurable (corrected u w c i) := (hu i).sub (measurable_const.mul (hw i))

theorem corrected_deriv (Ru : CIRSwitchingIto.Regularity F u)
    (Rw : CIRSwitchingIto.Regularity F w) (c : ℝ) (i : Fin (n + 1))
    {y : ℝ} (hy : 0 < y) :
    deriv (corrected u w c i) y = deriv (u i) y - c * deriv (w i) y := by
  have hu := ((Ru.first i).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero
  have hw := ((Rw.first i).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero
  exact (hu.hasDerivAt.sub (hw.hasDerivAt.const_mul c)).deriv

/-- Actual generator linearity off the union of the finite contact sets. -/
theorem corrected_generator (Ru : CIRSwitchingIto.Regularity F u)
    (Rw : CIRSwitchingIto.Regularity F w) (c : ℝ) (i : Fin (n + 1))
    {y : ℝ} (hy : 0 < y) (hu : y ∉ Ru.knots i) (hw : y ∉ Rw.knots i) :
    GeneratorIdentity.generator F (corrected u w c i) y =
      GeneratorIdentity.generator F (u i) y - c * GeneratorIdentity.generator F (w i) y := by
  have hdu : DifferentiableAt ℝ (deriv (u i)) y :=
    (((Ru.second i).contDiffAt ((isOpen_Ioi.sdiff (Ru.knots i).finite_toSet.isClosed).mem_nhds
      ⟨hy, hu⟩)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdw : DifferentiableAt ℝ (deriv (w i)) y :=
    (((Rw.second i).contDiffAt ((isOpen_Ioi.sdiff (Rw.knots i).finite_toSet.isClosed).mem_nhds
      ⟨hy, hw⟩)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : deriv (corrected u w c i) =ᶠ[𝓝 y]
      (fun z => deriv (u i) z - c * deriv (w i) z) := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact corrected_deriv Ru Rw c i hz
  have hsecond := (hdu.hasDerivAt.sub (hdw.hasDerivAt.const_mul c)).congr_of_eventuallyEq he
  simp only [GeneratorIdentity.generator, corrected_deriv Ru Rw c i hy, hsecond.deriv]
  ring

/-- Finite contact sets and both global growth estimates are preserved by
actual scalar subtraction. This is derived from the two analytic records. -/
def corrected_regularity (Ru : CIRSwitchingIto.Regularity F u)
    (Rw : CIRSwitchingIto.Regularity F w) (c : ℝ) :
    CIRSwitchingIto.Regularity F (corrected u w c) where
  knots i := Ru.knots i ∪ Rw.knots i
  first i := (Ru.first i).sub (contDiffOn_const.mul (Rw.first i))
  second i := ((Ru.second i).mono (by
      intro y hy
      exact ⟨hy.1, fun h => hy.2 (Finset.mem_union_left _ h)⟩)).sub
    (contDiffOn_const.mul ((Rw.second i).mono (by
      intro y hy
      exact ⟨hy.1, fun h => hy.2 (Finset.mem_union_right _ h)⟩)))
  slopeConstant := Ru.slopeConstant + |c| * Rw.slopeConstant
  slope_nonneg := add_nonneg Ru.slope_nonneg (mul_nonneg (abs_nonneg c) Rw.slope_nonneg)
  slope_bound := by
    intro i y hy
    rw [corrected_deriv Ru Rw c i hy]
    exact (abs_sub _ _).trans (add_le_add (Ru.slope_bound i y hy)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Rw.slope_bound i y hy) (abs_nonneg c)))
  generatorConstant := Ru.generatorConstant + |c| * Rw.generatorConstant
  generator_nonneg := add_nonneg Ru.generator_nonneg (mul_nonneg (abs_nonneg c) Rw.generator_nonneg)
  generator_bound := by
    intro i y hy hd
    have hu : y ∉ Ru.knots i := fun h => hd (Finset.mem_union_left _ h)
    have hw : y ∉ Rw.knots i := fun h => hd (Finset.mem_union_right _ h)
    rw [corrected_generator Ru Rw c i hy hu hw]
    calc
      _ ≤ |GeneratorIdentity.generator F (u i) y| + |c * GeneratorIdentity.generator F (w i) y| :=
        abs_sub _ _
      _ ≤ Ru.generatorConstant * (1 + y) + |c| * (Rw.generatorConstant * (1 + y)) := by
        apply add_le_add (Ru.generator_bound i y hy hu)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Rw.generator_bound i y hy hw) (abs_nonneg c)
      _ = _ := by ring

section Stochastic
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {initial : Fin (n + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
  (Ru : CIRSwitchingIto.Regularity F u) (Rw : CIRSwitchingIto.Regularity F w)
  (hu : ∀ i, Measurable (u i)) (hw : ∀ i, Measurable (w i))
  (entry : Fin (n + 1)) (level fee : Fin (n + 1) → ℝ)
  (eta g cost delta J : ℝ) (hcost : 0 < cost) (hJ : 0 < J)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

/-- These four identifications are the exact interface discharged by actual
holding/transition geometry and the analytic candidate/clock formulas.
They contain no Itô, integrability, renewal, or long-run-value conclusion. -/
structure Calibration : Prop where
  candidate_holding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
    GeneratorIdentity.generator F (u (p.process z.1 z.2)) (X z.1 z.2) +
      SwitchingRewardIntegrability.rewardRate level fee eta p.process X z.1 z.2 = g
  clock_holding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
    GeneratorIdentity.generator F (w (p.process z.1 z.2)) (X z.1 z.2) = -1
  candidate_jump : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k → p.times k ω < ⊤ →
    SwitchingTelescoping.switchJump p.times p.labels X u k ω =
      cost + if p.labels k ω = entry then delta else 0
  clock_jump : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k → p.times k ω < ⊤ →
    SwitchingTelescoping.switchJump p.times p.labels X w k ω =
      if p.labels k ω = entry then J else 0

variable (hcal : Calibration (u := u) (w := w) hBF hBmeas hBcont F x hF hx p entry level fee eta g cost delta J)

include hnull Ru Rw hu hw hJ hcal in
/-- Actual corrected Itô calibration proves full count L1, the expected-average
limit, and the manuscript's actual liminf gain. Positive delta is needed only
for the strict improvement corollary, not for this exact identity. -/
theorem gain_eq_of_clock :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) level fee eta cost hcost.le p t.toNNReal /
          (t : EReal)) atTop (𝓝 ((g + delta / J : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain (S) level fee eta cost hcost.le p =
        ((g + delta / J : ℝ) : EReal) := by
  let c := delta / J
  let v := corrected u w c
  let R := corrected_regularity Ru Rw c
  have hjump : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k → p.times k ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels X v k ω = cost := by
    filter_upwards [hcal.candidate_jump, hcal.clock_jump] with ω huω hwω k hk hkt
    have hju := huω k hk hkt
    have hjw := hwω k hk hkt
    have he : SwitchingTelescoping.switchJump p.times p.labels X v k ω =
        SwitchingTelescoping.switchJump p.times p.labels X u k ω -
          c * SwitchingTelescoping.switchJump p.times p.labels X w k ω := by
      simp only [SwitchingTelescoping.switchJump, v, corrected]
      ring
    rw [he, hju, hjw]
    split_ifs
    · dsimp only [c]
      rw [div_mul_cancel₀ _ hJ.ne']
      ring
    · ring
  have hholding (T : ℝ≥0) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      CIRSwitchingIto.rate R (p.process z.1 z.2) (X z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process X z.1 z.2 = g + delta / J := by
    have havoid (i : Fin (n + 1)) := CIRSingletonOccupation.ae_avoid_countable
      hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx T
      (Ru.knots i ∪ Rw.knots i).finite_toSet.countable
    filter_upwards [ae_all_iff.mpr havoid,
      ae_all_iff.mpr (CIRSwitchingIto.rate_ae_eq hBF hBmeas hBcont F x hF hx R T),
      hcal.candidate_holding T, hcal.clock_holding T] with z hz hr hU hW
    let i := p.process z.1 z.2
    have hzu : X z.1 z.2 ∉ Ru.knots i := fun h => hz i (Finset.mem_union_left _ h)
    have hzw : X z.1 z.2 ∉ Rw.knots i := fun h => hz i (Finset.mem_union_right _ h)
    have hpos : 0 < X z.1 z.2 := (S).positive z.1 z.2
    rw [hr i, corrected_generator Ru Rw c i hpos hzu hzw]
    change GeneratorIdentity.generator F (u i) (X z.1 z.2) -
      c * GeneratorIdentity.generator F (w i) (X z.1 z.2) + _ = _
    rw [hW]
    dsimp only [c]
    linarith
  exact CalibratedPolicyGain.gain_eq_of_finite_ito (S) p v (CIRSwitchingIto.rate R)
    (corrected_measurable hu hw c)
    (fun i y hy => ((R.first i).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero)
    (fun i => ⟨R.slopeConstant, R.slope_nonneg, R.slope_bound i⟩)
    (CIRSwitchingIto.rate_measurable R)
    (fun i y _ => CIRSwitchingIto.rate_abs_le R i y)
    level fee eta (g + delta / J) cost hcost hjump
    (fun T m => (CIRSwitchingIto.expected_identity
      hBF hBmeas hBcont hnull F x hF hx R p T m).2) hholding

include hnull Ru Rw hu hw hJ hcal in
/-- Finite initialization transfers the genuinely improved policy to every
prescribed initial mode, proving strict improvement of the full control value. -/
theorem value_strict_all_initial (hdelta : 0 < delta) (initial' : Fin (n + 1)) :
    (g : EReal) < CIRSwitchingControl.value (S) level fee eta cost hcost.le 𝓕 initial' := by
  have hg := (gain_eq_of_clock hBF hBmeas hBcont hnull F x hF hx p Ru Rw hu hw
    entry level fee eta g cost delta J hcost hJ hcal).2.2
  have hq : CIRSwitchingControl.gain (S) level fee eta cost hcost.le
      (PolicyInitializationGain.transfer p initial') = ((g + delta / J : ℝ) : EReal) :=
    (PolicyInitializationGain.gain_transfer (S) level fee eta cost hcost.le p initial').trans hg
  have hle := CIRSwitchingControl.gain_le_value (S) level fee eta cost hcost.le
    (PolicyInitializationGain.transfer p initial')
  rw [hq] at hle
  have hlt : (g : EReal) < ((g + delta / J : ℝ) : EReal) := by
    exact_mod_cast (lt_add_of_pos_right g (div_pos hdelta hJ))
  exact hlt.trans_le hle

end Stochastic

end ItoPort.CanonicalImprovementVerification
