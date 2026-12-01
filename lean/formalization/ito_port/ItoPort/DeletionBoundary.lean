import ItoPort.TransverseContactControl

/-!
# The actual local zero-deletion boundary

The zero-deletion set compares the original stochastic-control suprema of
the full three-mode menu and its outer pair. Actual left equality, contact
coattainment, and right strict inequality imply that this set agrees locally
with a closed half-line. Its topological frontier therefore has exactly one
point on an open interval around the contact. No value equality or boundary
property is assumed in the final contact theorem.
-/

noncomputable section
namespace ItoPort.DeletionBoundary
open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl ContactBranches
open scoped NNReal ENNReal Topology

/-- A set containing the contact and locally lying precisely on its left
has a unique frontier point in a genuine open interval. -/
theorem local_frontier_of_sides {Z : Set ℝ} {e : ℝ} (he : e ∈ Z)
    (hleft : ∀ᶠ v in 𝓝[<] e, v ∈ Z) (hright : ∀ᶠ v in 𝓝[>] e, v ∉ Z) :
    ∃ l r : ℝ, l < e ∧ e < r ∧
      Z ∩ Ioo l r = Iic e ∩ Ioo l r ∧ frontier Z ∩ Ioo l r = {e} := by
  have hn : ∀ᶠ v in 𝓝 e, v ∈ Z ↔ v ≤ e := by
    filter_upwards [eventually_nhdsWithin_iff.mp hleft,
      eventually_nhdsWithin_iff.mp hright] with v hl hr
    constructor
    · intro hz
      by_contra hv
      exact hr (lt_of_not_ge hv) hz
    · intro hv
      rcases lt_or_eq_of_le hv with hv | hv
      · exact hl hv
      · simpa only [hv] using he
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  have hlocal : Z ∩ Ioo l r = Iic e ∩ Ioo l r := by
    ext v
    constructor
    · rintro ⟨hz, hv⟩
      exact ⟨(hsub hv).mp hz, hv⟩
    · rintro ⟨hz, hv⟩
      exact ⟨(hsub hv).mpr hz, hv⟩
  refine ⟨l, r, hlr.1, hlr.2, hlocal, ?_⟩
  calc
    frontier Z ∩ Ioo l r = frontier (Z ∩ Ioo l r) ∩ Ioo l r :=
      (frontier_inter_open_inter isOpen_Ioo).symm
    _ = frontier (Iic e ∩ Ioo l r) ∩ Ioo l r := by rw [hlocal]
    _ = frontier (Iic e) ∩ Ioo l r := frontier_inter_open_inter isOpen_Ioo
    _ = {e} := by
      rw [frontier_Iic]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr hlr)

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {hBm : ∀ t, Measurable (B t)} {F x : ℝ}

/-- Literal equality of the actual full-menu and outer-pair control values.
Both values retain every admissible policy, including the infinite expected
count branch, and the two initial labels may be chosen independently. -/
def zeroDeletion (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    (𝓕 : Filtration ℝ≥0 mΩ) (cost : ℝ) (hc : 0 ≤ cost)
    (initial : Fin 3) (outerInitial : Fin 2) : Set ℝ :=
  {e | value S CompatibleMeasureCertificate.levels (fun _ => 0) e cost hc 𝓕 initial =
    value S (PairBandValue.levels 1 3) (fun _ => 0) e cost hc 𝓕 outerInitial}

variable
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull

/-- The actual zero-deletion set has the contact as its unique local
boundary point. Every analytic input is a base-contact hypothesis; the
left/right actual values and their strict separation are proved consumers. -/
theorem unique_local_boundary
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) (outerInitial : Fin 2) :
    ∃ l r : ℝ, l < eta ∧ eta < r ∧
      zeroDeletion S 𝓕 cost hc.le initial outerInitial ∩ Ioo l r = Iic eta ∩ Ioo l r ∧
      frontier (zeroDeletion S 𝓕 cost hc.le initial outerInitial) ∩ Ioo l r = {eta} := by
  obtain ⟨C, _, hleft, hright⟩ := TransverseContactControl.exists_two_sided_control
    hBF hBmeas hBcont hnull F x hF hx h hc h13 h23 hQ h12 hgap
  have hbase := ContactCoattainment.coattainment hBF hBmeas hBcont hnull F x hF hx h hc hQ
    (area13_eq_of_outerGain h hc h13) (area23_eq_of_auxLevel h hc h23) h12.le initial
  apply local_frontier_of_sides
  · exact hbase.1.trans (hbase.2.1 outerInitial).symm
  · filter_upwards [hleft] with e he
    exact (he.1 initial).trans (he.2.1 outerInitial).symm
  · filter_upwards [hright] with e he
    change ¬ value S CompatibleMeasureCertificate.levels (fun _ => 0) e cost hc.le 𝓕 initial = _
    rw [he.1 initial]
    exact (he.2.1 outerInitial).ne'

/-- The same literal boundary theorem for an almost-surely continuous
supplied Brownian driver, repaired on its proved common null event. -/
theorem unique_local_boundary_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) (outerInitial : Fin 2) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    ∃ l r : ℝ, l < eta ∧ eta < r ∧
      zeroDeletion S' 𝓕 cost hc.le initial outerInitial ∩ Ioo l r = Iic eta ∩ Ioo l r ∧
      frontier (zeroDeletion S' 𝓕 cost hc.le initial outerInitial) ∩ Ioo l r = {eta} :=
  unique_local_boundary (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc h13 h23 hQ h12 hgap initial outerInitial

end ActualControl
end ItoPort.DeletionBoundary
