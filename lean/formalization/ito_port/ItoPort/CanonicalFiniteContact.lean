import ItoPort.CanonicalDeletionTheorem
import ItoPort.CanonicalLeastMiddle
import ItoPort.FiniteContactTest
import ItoPort.CanonicalContactFunctions

/-!
# Finite contact test for actual canonical deletion

The candidate states are exactly the endpoints, the two outer-band formula
changes, and the roots of the two actual contact-derivative numerators. Their
cardinality is at most eight. The contact functions use the continuous entrance
extension of the actual least middle candidate, including its normalization
constant at zero. The final control statements use no assumed continuity,
derivative formula, or value identification.
-/

noncomputable section
namespace ItoPort.CanonicalFiniteContact
open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- A positive-state bound extends to the entrance endpoint by actual
continuity, rather than by assigning a convenient value at zero. -/
theorem bound_on_closed_interval {f : ℝ → ℝ} {gamma beta M : ℝ}
    (hgamma : 0 ≤ gamma) (hgb : gamma < beta)
    (hcont : ContinuousOn f (Icc gamma beta))
    (hbound : ∀ y, 0 < y → y ∈ Icc gamma beta → f y ≤ M) :
    ∀ y ∈ Icc gamma beta, f y ≤ M := by
  intro y hy
  exact ContinuousWithinAt.closure_le
    (by rwa [closure_Ioo hgb.ne])
    ((hcont y hy).mono Ioo_subset_Icc_self) continuousWithinAt_const
    (fun z hz => hbound z (hgamma.trans_lt hz.1) ⟨hz.1.le, hz.2.le⟩)

variable {F eta cost r i j : ℝ} {hF : 1 < F}

/-- The literal paper set: the compact interval intersected with its two
endpoints, the two formula changes, and the two level-equation root sets. -/
def candidateSet (W : CanonicalLeastMiddle.Specification hF eta cost r i j) : Set ℝ :=
  FiniteContactTest.candidates F eta r i j W.gamma W.beta
    (PairPremiumRegularity.lower F cost r j eta)
    (PairPremiumRegularity.upper F cost r j eta)
    (PairPremiumRegularity.value F cost r j eta) W.k

/-- The global canonical obstacle is exactly the two compact contact tests.
Continuity supplies the entrance value when the interval begins at zero. -/
theorem upperObstacle_iff_compact_contact
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    CanonicalDeletionCriterion.UpperObstacle hF eta cost r i j ↔
      ∀ s y, y ∈ Icc W.gamma W.beta → CanonicalContactFunctions.contact W s y ≤ 2 * cost := by
  rw [CanonicalDeletionCriterion.upperObstacle_iff_middle]
  constructor
  · intro h s
    apply bound_on_closed_interval W.gamma_nonneg W.gamma_lt_beta
      (CanonicalContactFunctions.contact_continuousOn W hc hr (hri.trans hij) hactive s)
    intro y hy _
    have hm := h y hy
    have hs : min (CanonicalObstacleShape.lower F eta cost r j y)
        (CanonicalObstacleShape.upper F eta cost r j y) ≤
          CanonicalContactFunctions.outer F eta cost r j s y := by
      fin_cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [CanonicalContactFunctions.contact_positive W s hy]
    linarith
  · intro h y hy
    have hs (s : Fin 2) : CanonicalContactFunctions.contact W s y ≤ 2 * cost := by
      by_cases hin : y ∈ Icc W.gamma W.beta
      · exact h s y hin
      · have hout : y ≤ W.gamma ∨ W.beta ≤ y := by
          by_cases hgy : W.gamma ≤ y
          · exact Or.inr (le_of_not_ge (fun hby => hin ⟨hgy, hby⟩))
          · exact Or.inl (le_of_not_ge hgy)
        have hb := (CanonicalContactFunctions.contact_bounds_outside W hc hr
          (hri.trans hij) hactive s hy hout).2
        linarith
    have h0 := hs 0
    have h1 := hs 1
    rw [CanonicalContactFunctions.contact_positive W 0 hy] at h0
    rw [CanonicalContactFunctions.contact_positive W 1 hy] at h1
    change CanonicalMiddleRegularity.middle hF eta cost r i j y + cost -
      CanonicalObstacleShape.lower F eta cost r j y ≤ 2 * cost at h0
    change CanonicalMiddleRegularity.middle hF eta cost r i j y + cost -
      CanonicalObstacleShape.upper F eta cost r j y ≤ 2 * cost at h1
    apply (sub_le_iff_le_add).mp
    exact le_min (by linarith) (by linarith)

/-- Actual contact functions reduce the canonical test to at most eight
explicit candidate states. No analytic contact properties are premises. -/
theorem finite_test (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∃ P : Finset ℝ, P.card ≤ 8 ∧
      (∀ y, y ∈ P ↔ y ∈ candidateSet W) ∧
      (CanonicalDeletionCriterion.UpperObstacle hF eta cost r i j ↔
        ∀ s y, y ∈ P → CanonicalContactFunctions.contact W s y ≤ 2 * cost) := by
  obtain ⟨P, hcard, hmem, htest⟩ := FiniteContactTest.finite_contact_test
    (F := F) (eta := eta) (r := r) (i := i) (j := j)
    (gamma := W.gamma) (beta := W.beta)
    (a := PairPremiumRegularity.lower F cost r j eta)
    (bo := PairPremiumRegularity.upper F cost r j eta)
    (g := PairPremiumRegularity.value F cost r j eta) (k := W.k) (lambda := cost)
    (CanonicalContactFunctions.contact W) hF hactive.1 hr hri hij
    W.gamma_nonneg W.gamma_lt_beta.le
    (CanonicalContactFunctions.contact_continuousOn W hc hr (hri.trans hij) hactive)
    (fun s y hy _ _ => CanonicalContactFunctions.contact_derivative_disjunction
      W hc hr (hri.trans hij) hactive s y hy)
  exact ⟨P, hcard, hmem,
    (upperObstacle_iff_compact_contact W hc hr hri hij hactive).trans htest⟩

/-- Parameters alone produce both the actual least-middle specification and
the finite set; neither witness is an additional final hypothesis. -/
theorem exists_finite_test (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ W : CanonicalLeastMiddle.Specification hF eta cost r i j,
      ∃ P : Finset ℝ, P.card ≤ 8 ∧
        (∀ y, y ∈ P ↔ y ∈ candidateSet W) ∧
        (CanonicalDeletionCriterion.UpperObstacle hF eta cost r i j ↔
          ∀ s y, y ∈ P → CanonicalContactFunctions.contact W s y ≤ 2 * cost) := by
  obtain ⟨W⟩ := CanonicalLeastMiddle.exists_specification hF hc hr hri hij hactive hD
  exact ⟨W, finite_test W hc hr hri hij hactive⟩

section ContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull in
/-- Proposition 5.3 for the actual control values: one parameter-constructed
finite test works for all independently prescribed initial menu labels. -/
theorem exists_deletion_test (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ W : CanonicalLeastMiddle.Specification hF eta cost r i j,
      ∃ P : Finset ℝ, P.card ≤ 8 ∧
        (∀ y, y ∈ P ↔ y ∈ candidateSet W) ∧
        ∀ (initial : Fin 3) (outerInitial : Fin 2),
          (CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j)
            (fun _ => 0) eta cost hc.le 𝓕 initial =
           CIRSwitchingControl.value S (PairBandValue.levels r j)
            (fun _ => 0) eta cost hc.le 𝓕 outerInitial ↔
          ∀ s y, y ∈ P → CanonicalContactFunctions.contact W s y ≤ 2 * cost) := by
  obtain ⟨W, P, hcard, hmem, htest⟩ := exists_finite_test hF hc hr hri hij hactive hD
  refine ⟨W, P, hcard, hmem, ?_⟩
  intro initial outerInitial
  exact (CanonicalDeletionTheorem.deletion_iff_upperObstacle hBF hBmeas hBcont hnull
    F x hF hx hc hr hri hij hactive hD initial outerInitial).trans htest

end ContinuousDriver

section AlmostEverywhereDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The same complete finite-contact equivalence on the original filtered
Brownian basis with only a.e. continuous driver paths. -/
theorem actual_exists_deletion_test (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ W : CanonicalLeastMiddle.Specification hF eta cost r i j,
      ∃ P : Finset ℝ, P.card ≤ 8 ∧
        (∀ y, y ∈ P ↔ y ∈ candidateSet W) ∧
        ∀ (initial : Fin 3) (outerInitial : Fin 2),
          (CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j)
            (fun _ => 0) eta cost hc.le 𝓕 initial =
           CIRSwitchingControl.value S (PairBandValue.levels r j)
            (fun _ => 0) eta cost hc.le 𝓕 outerInitial ↔
          ∀ s y, y ∈ P → CanonicalContactFunctions.contact W s y ≤ 2 * cost) := by
  obtain ⟨W, P, hcard, hmem, htest⟩ := exists_finite_test hF hc hr hri hij hactive hD
  refine ⟨W, P, hcard, hmem, ?_⟩
  intro initial outerInitial
  exact (CanonicalDeletionTheorem.actual_deletion_iff_upperObstacle hBF hcont hnull
    F x hF hx hc hr hri hij hactive hD initial outerInitial).trans htest

end AlmostEverywhereDriver

end ItoPort.CanonicalFiniteContact
