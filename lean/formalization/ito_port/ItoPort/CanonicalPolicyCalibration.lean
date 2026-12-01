import ItoPort.CanonicalDeletionVerification
import ItoPort.RelaxedFourThresholdPolicy

/-!
# Calibration of the canonical improving excursion

The deterministic middle continuation equation and its two contact values
calibrate both possible entry policies. The lower contact is used only when
the state is positive, so the entrance case needs no fictitious switch at zero.
These adapters retain the explicit analytic middle equations; the canonical
majorant construction supplies them in the final consumer.
-/

noncomputable section
namespace ItoPort.CanonicalPolicyCalibration
open Switching MeasureTheory ProbabilityTheory Set Filter
open CanonicalDeletionVerification FourThresholdPolicy RelaxedFourThresholdPolicy
open scoped NNReal ENNReal Topology

variable {F eta cost r i j g a b gamma beta z delta : ℝ} {middle : ℝ → ℝ}

theorem lower_generator_eq (hb : ActivePairHuber.Band F eta cost r j g a b)
    {y : ℝ} (hay : a < y) :
    GeneratorIdentity.generator F (ActivePairBias.lowerBias F eta cost r j g a) y +
      GeneratorIdentity.reward eta r y = g := by
  rw [ActivePairBias.generator_lowerBias,
    ActivePairBias.generator_primitive_of_gt hb.parameter hb.lower_pos hb.lower_root hay]
  ring

theorem upper_generator_eq (hb : ActivePairHuber.Band F eta cost r j g a b)
    {y : ℝ} (hy : 0 < y) (hyb : y < b) :
    GeneratorIdentity.generator F (ActivePairBias.upperBias F eta r j g b) y +
      GeneratorIdentity.reward eta j y = g := by
  change GeneratorIdentity.generator F (ActivePairBias.primitive F eta r j g b) y + _ = _
  rw [ActivePairBias.generator_primitive_of_lt hb.parameter hb.upper_pos hb.upper_root hy hyb]
  ring

theorem outer_jumps (hb : ActivePairHuber.Band F eta cost r j g a b) :
    ActivePairBias.upperBias F eta r j g b a -
        ActivePairBias.lowerBias F eta cost r j g a a = cost ∧
      ActivePairBias.lowerBias F eta cost r j g a b -
        ActivePairBias.upperBias F eta r j g b b = cost := by
  have hab : a < b := hb.lower_lt_peak.trans hb.peak_lt_upper
  have hleft := ActivePairBias.difference_eq_cost_of_le (cost := cost)
    (F := F) (eta := eta) (i := r) (j := j) (g := g) hb.lower_pos hab.le le_rfl
  have hright := ActivePairBias.difference_right_endpoint hb.parameter hb.lower_pos hab
    hb.lower_root hb.upper_root hb.bandArea_eq
  change _ - _ = cost at hleft
  change _ - _ = -cost at hright
  exact ⟨hleft, by linarith⟩

theorem generator_eq_of_holding (hb : ActivePairHuber.Band F eta cost r j g a b)
    (hzb : z < b)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    {k : Fin 3} {y : ℝ} (hy : 0 < y)
    (hh : ContinuationOpen gamma a z beta k y) :
    GeneratorIdentity.generator F (bias F eta cost r j g a b middle k) y +
      GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k) y = g := by
  fin_cases k
  · exact lower_generator_eq hb (hh.1 rfl)
  · exact hmiddle y hy (hh.2.1 rfl).1 (hh.2.1 rfl).2
  · exact upper_generator_eq hb hy ((hh.2.2 rfl).trans hzb)

theorem mirror_generator_eq_of_holding (hb : ActivePairHuber.Band F eta cost r j g a b)
    (haz : a < z)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    {k : Fin 3} {y : ℝ} (hy : 0 < y)
    (hh : MirrorContinuationOpen gamma z b beta k y) :
    GeneratorIdentity.generator F (bias F eta cost r j g a b middle k) y +
      GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k) y = g := by
  fin_cases k
  · exact lower_generator_eq hb (haz.trans (hh.1 rfl))
  · exact hmiddle y hy (hh.2.1 rfl).1 (hh.2.1 rfl).2
  · exact upper_generator_eq hb hy (hh.2.2 rfl)

theorem jump_eq_of_transition (hb : ActivePairHuber.Band F eta cost r j g a b)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (hentry : middle z - ActivePairBias.upperBias F eta r j g b z = cost + delta)
    {k l : Fin 3} {y : ℝ} (hy : 0 < y)
    (ht : Transition gamma a z beta k l y) :
    bias F eta cost r j g a b middle l y - bias F eta cost r j g a b middle k y =
      cost + if l = 1 then delta else 0 := by
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [bias] using (outer_jumps hb).1
  · simpa [bias] using hentry
  · simp [bias, hgamma hy]
  · simp [bias, hbeta]

theorem mirror_jump_eq_of_transition (hb : ActivePairHuber.Band F eta cost r j g a b)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (hentry : middle z - ActivePairBias.lowerBias F eta cost r j g a z = cost + delta)
    {k l : Fin 3} {y : ℝ} (hy : 0 < y)
    (ht : MirrorTransition gamma z b beta k l y) :
    bias F eta cost r j g a b middle l y - bias F eta cost r j g a b middle k y =
      cost + if l = 1 then delta else 0 := by
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [bias] using (outer_jumps hb).2
  · simpa [bias] using hentry
  · simp [bias, hbeta]
  · simp [bias, hgamma hy]

section Policy
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → ℝ)
  (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous fun t => X t ω)
  (hpos : ∀ t ω, 0 < X t ω) (x : ℝ)
  {gamma a z b beta : ℝ}

include hpos in
/-- Any deterministic transition law transports to all actual indexed jumps
of the relaxed policy. This includes positive-index interventions at time zero. -/
theorem policy_jump_law (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (u : Fin 3 → ℝ → ℝ) (J : Fin 3 → ℝ)
    (hJ : ∀ k l y, 0 < y → Transition gamma a z beta k l y → u l y - u k y = J l) :
    let p := policy (μ := μ) gamma a z beta hgz haz hzb X hX hcont x
    ∀ ω n, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels X u n ω = J (p.labels n ω) := by
  intro p ω n hn hfinite
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime p.times (m + 1) ω = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  have ht' := policy_transition gamma a z beta hgz haz hzb X hX hcont x ht.symm
  simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one] using
    hJ _ _ _ (hpos t ω) ht'

include hpos in
/-- The analogous transport for the opposite entry, in the original state
coordinate. Reflection is confined to the policy construction. -/
theorem mirror_policy_jump_law (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (u : Fin 3 → ℝ → ℝ) (J : Fin 3 → ℝ)
    (hJ : ∀ k l y, 0 < y → MirrorTransition gamma z b beta k l y → u l y - u k y = J l) :
    let p := mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x
    ∀ ω n, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels X u n ω = J (p.labels n ω) := by
  intro p ω n hn hfinite
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime p.times (m + 1) ω = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  have ht' := mirrorPolicy_transition gamma z b beta hgz hzb hzbeta X hX hcont x ht.symm
  simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one] using
    hJ _ _ _ (hpos t ω) ht'

end Policy

end ItoPort.CanonicalPolicyCalibration
