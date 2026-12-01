import ItoPort.CanonicalDeletionCriterion
import ItoPort.CanonicalViolationLocalization
import ItoPort.CanonicalEntranceImprovement
import ItoPort.CanonicalFiniteImprovement
import ItoPort.CanonicalMirrorImprovement

/-!
# The actual canonical deletion equivalence

The least middle candidate is constructed from the CIR parameters. A failed
upper obstacle is localized inside both the outer band and its actual
noncontact interval. The corresponding concrete excursion policy has a
strictly larger deterministic-time expected-average gain, including the
entrance case. Together with verification this proves the actual deletion
equivalence. Neither a majorant, an improving policy, a count bound, nor a
stochastic calibration identity is a final premise.

The improving-policy argument uses a corrected Poisson bias and the proved
finite-time switching Itô identities. It does not assert a strong Markov or
renewal theorem for the constructed CIR state.
-/

noncomputable section
namespace ItoPort.CanonicalDeletionTheorem
open Switching MeasureTheory ProbabilityTheory Filter Set
open CanonicalMiddleRegularity CanonicalDeletionCriterion
open scoped NNReal ENNReal Topology

section ContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost r i j : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "g" => PairPremiumRegularity.value F cost r j eta
local notation "M" => middle hF eta cost r i j
local notation "C" => CanonicalMajorantExistence.majorant hF eta cost r i j

include hnull in
/-- Any failure of the actual canonical upper obstacle strictly improves
the full three-label control value, for every initial mode and positive state. -/
theorem value_strict_of_not_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    (hupper : ¬ UpperObstacle hF eta cost r i j) (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value S
      (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 initial := by
  obtain ⟨tie, hG, gamma, beta, m, c, hg0, hleft, hright, hgb, hnon, haff⟩ :=
    CanonicalContactGeometry.exists_canonical_interval hF hc hr hri hij hactive hD
  let D : IntervalData F eta cost r i j C := ⟨gamma, beta, m, c, hg0, hgb, hnon, haff⟩
  have hviol : ∃ y, 0 < y ∧
      min (CanonicalObstacleShape.lower F eta cost r j y)
        (CanonicalObstacleShape.upper F eta cost r j y) + cost < lift F eta g i C y := by
    obtain ⟨y, hy, hv⟩ := (not_upperObstacle_iff_middle hF).mp hupper
    exact ⟨y, hy, by simpa only [middle_positive hF eta cost r i j hy] using hv⟩
  obtain ⟨z, haz, hzb, hgz, hzbeta, hv⟩ :=
    CanonicalViolationLocalization.exists_localized_violation
      hF hc hr hri hij hactive hD hG D hleft hright hviol
  have hb := canonicalBand hF hc hr (hri.trans hij) hactive
  have hz : 0 < z := hb.lower_pos.trans haz
  have hbp : 0 < beta := hg0.trans_lt hgb
  have hgt : D.gamma < tie := hleft.trans_le (min_le_left _ _)
  have htb : tie < D.beta := (le_max_left _ _).trans_lt hright
  have hdom := CanonicalMajorantExistence.le_majorant hF hc hr hri hij hactive hD
  obtain ⟨R, _⟩ := exists_middleRegularity hF hc hr hri hij hactive hD
  have hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F M y + GeneratorIdentity.reward eta i y = g := by
    intro y hy hgy hyb
    have he := middle_eventuallyEq hF eta cost r i j hy
    have hegen : GeneratorIdentity.generator F M y =
        GeneratorIdentity.generator F (lift F eta g i C) y := by
      simp only [GeneratorIdentity.generator, he.deriv_eq, he.deriv.deriv_eq]
    have hg := lift_generator_branches D hF hc hr (hri.trans hij) hactive hG
      hgt htb hdom hy hgy.ne' hyb.ne
    rw [hegen, hg, ite_eq_right (not_lt.mpr hgy.le), ite_eq_left hyb]
    ring
  have hgamma : 0 < gamma → M gamma =
      ActivePairBias.upperBias F eta r j g (PairPremiumRegularity.upper F cost r j eta) gamma - cost := by
    intro hg
    rw [middle_positive hF eta cost r i j hg]
    exact lift_eq_left D hF hG hgt hdom hg le_rfl
  have hbeta : M beta =
      ActivePairBias.lowerBias F eta cost r j g (PairPremiumRegularity.lower F cost r j eta) beta - cost := by
    rw [middle_positive hF eta cost r i j hbp]
    exact lift_eq_right D hF hG htb hdom hbp le_rfl
  have hv' : min (CanonicalObstacleShape.lower F eta cost r j z)
      (CanonicalObstacleShape.upper F eta cost r j z) + cost < M z := by
    simpa only [middle_positive hF eta cost r i j hz] using hv
  by_cases hmin : CanonicalObstacleShape.lower F eta cost r j z ≤
      CanonicalObstacleShape.upper F eta cost r j z
  · have hdelta : 0 < M z - CanonicalObstacleShape.lower F eta cost r j z - cost := by
      rw [min_eq_left hmin] at hv'
      linarith
    exact CanonicalMirrorImprovement.value_strict_all_initial hBF hBmeas hBcont hnull
      F x hF hx hb R hg0 hgz haz hzb hzbeta hmiddle hgamma hbeta hdelta initial
  · have hdelta : 0 < M z - CanonicalObstacleShape.upper F eta cost r j z - cost := by
      rw [min_eq_right (le_of_not_ge hmin)] at hv'
      linarith
    by_cases hg : gamma = 0
    · exact CanonicalEntranceImprovement.value_strict_all_initial hBF hBmeas hBcont hnull
        F x hF hx hb R haz hzb hzbeta
        (fun y hy hyb => hmiddle y hy (by simpa only [hg] using hy) hyb) hbeta hdelta initial
    · have hgp : 0 < gamma := lt_of_le_of_ne hg0 (Ne.symm hg)
      exact CanonicalFiniteImprovement.value_strict_all_initial hBF hBmeas hBcont hnull
        F x hF hx hb R hgp hgz haz hzb hzbeta hmiddle (hgamma hgp) hbeta hdelta initial

include hnull in
/-- Theorem 5.2 for an active outer pair with nonpositive left-pair gap:
the actual control value equals the outer gain exactly when the literal
canonical middle candidate satisfies the upper switching obstacle. -/
theorem value_eq_iff_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta - g ≤ 0) (initial : Fin 3) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial = (g : EReal) ↔ UpperObstacle hF eta cost r i j := by
  constructor
  · intro he
    by_contra hu
    exact (value_strict_of_not_upperObstacle hBF hBmeas hBcont hnull
      F x hF hx hc hr hri hij hactive hD hu initial).ne' he
  · exact fun hu => value_eq_of_upperObstacle hBF hBmeas hBcont hnull
      F x hF hx hc hr hri hij hactive hD hu initial

include hnull in
/-- Literal equality of the full-menu and outer-pair stochastic suprema,
with their initial labels chosen independently. -/
theorem deletion_iff_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
      CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
        eta cost hc.le 𝓕 outerInitial ↔ UpperObstacle hF eta cost r i j := by
  rw [outer_value_eq hBF hBmeas hBcont hnull F x hF hx hc hr (hri.trans hij) hactive]
  exact value_eq_iff_upperObstacle hBF hBmeas hBcont hnull F x hF hx
    hc hr hri hij hactive hD initial

end ContinuousDriver

section AlmostEverywhereDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost r i j : ℝ}

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Canonical deletion on the originally supplied filtered Brownian basis,
requiring only a.e. continuous driver paths. All analytic construction and
all stochastic verification/attainment obligations are derived internally. -/
theorem actual_deletion_iff_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
      CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
        eta cost hc.le 𝓕 outerInitial ↔ UpperObstacle hF eta cost r i j :=
  deletion_iff_upperObstacle (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hr hri hij hactive hD initial outerInitial

/-- Failure of the canonical test gives strict actual value improvement,
including the possible entrance noncontact interval. -/
theorem actual_value_strict_of_not_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hupper : ¬ UpperObstacle hF eta cost r i j) (initial : Fin 3) :
    (PairPremiumRegularity.value F cost r j eta : EReal) <
      CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial :=
  value_strict_of_not_upperObstacle (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hr hri hij hactive hD hupper initial

/-- The complete active-outer-pair criterion, combining the positive pair-gap
branch with the constructed canonical obstacle test. -/
theorem actual_deletion_iff (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
      CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
        eta cost hc.le 𝓕 outerInitial ↔
      PairPremiumRegularity.value F cost r i eta -
        PairPremiumRegularity.value F cost r j eta ≤ 0 ∧
      UpperObstacle hF eta cost r i j := by
  constructor
  · intro he
    have hD : PairPremiumRegularity.value F cost r i eta -
        PairPremiumRegularity.value F cost r j eta ≤ 0 := by
      by_contra hn
      have hp : 0 < ControlMenuMonotonicity.pairGap F eta cost r i j := lt_of_not_ge hn
      exact (ControlMenuMonotonicity.outer_value_lt_triple_of_pairGap_pos
        hBF hcont hnull F x hF hx hactive.1 hr hri hij hc hp outerInitial initial).ne' he
    exact ⟨hD, (actual_deletion_iff_upperObstacle hBF hcont hnull F x hF hx
      hc hr hri hij hactive hD initial outerInitial).mp he⟩
  · rintro ⟨hD, hu⟩
    exact (actual_deletion_iff_upperObstacle hBF hcont hnull F x hF hx
      hc hr hri hij hactive hD initial outerInitial).mpr hu

end AlmostEverywhereDriver
end ItoPort.CanonicalDeletionTheorem
