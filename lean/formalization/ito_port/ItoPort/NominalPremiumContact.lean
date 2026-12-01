import ItoPort.Shape124ContactNumerics

/-!
# The actual nominal premium contact and value kink

The rational certificates construct the unique contact in the printed
premium bracket at the exact logarithmic wealth cost. Root order, active
pair areas, the remaining-area inequality, and the positive leverage gap
are consequences of those certificates. The final consumers give the
actual stochastic control transition and value kink on any supplied
filtered Brownian basis, including merely a.e. continuous drivers.
The physical premium bracket uses the stated theta=1/25 normalization;
no additional time-change assertion is made in this module.
-/
noncomputable section
namespace ItoPort.NominalPremiumContact
open Switching CompatibleAreas ContactBranches CertifiedPremiumContact
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

def shape : ℝ := 124 / 45
def lowerPremium : ℝ := 34907951 / 25000000
def upperPremium : ℝ := 69815903 / 50000000

theorem shape_gt_one : 1 < shape := by norm_num [shape]
theorem premium_interval_nonempty : lowerPremium < upperPremium := by
  norm_num [lowerPremium, upperPremium]

theorem exists_unique_contact :
    ∃! eta, eta ∈ Ioo lowerPremium upperPremium ∧
      residual shape NominalLogCost.cost eta = 0 := by
  apply CertifiedPremiumContact.exists_unique_contact NominalLogCost.cost_pos
    premium_interval_nonempty
  · exact fun _ he => Shape124ContactNumerics.active13 he
  · exact fun _ he => Shape124ContactNumerics.active23 he
  · exact fun _ he => Shape124ContactNumerics.ordered he
  · intro eta he
    have hg := (Shape124ContactNumerics.slope_gap_bounds he).1
    exact lt_trans (by norm_num : (0 : ℝ) < 37978 / 1000000) hg
  · exact Shape124ContactNumerics.left_residual_neg
  · exact Shape124ContactNumerics.right_residual_pos

/-- A concrete classical choice from the certified unique actual zero. -/
def premium : ℝ := Classical.choose exists_unique_contact

theorem premium_mem : premium ∈ Ioo lowerPremium upperPremium :=
  (Classical.choose_spec exists_unique_contact).1.1

theorem residual_zero : residual shape NominalLogCost.cost premium = 0 :=
  (Classical.choose_spec exists_unique_contact).1.2

theorem eq_premium_of_contact {eta : ℝ} (he : eta ∈ Ioo lowerPremium upperPremium)
    (hz : residual shape NominalLogCost.cost eta = 0) : eta = premium :=
  (Classical.choose_spec exists_unique_contact).2 eta ⟨he, hz⟩

theorem premium_bounds : premium ∈ Icc (34907951 / 25000000) (69815903 / 50000000) :=
  ⟨premium_mem.1.le, premium_mem.2.le⟩

def physicalPremium : ℝ := NominalLogCost.theta * premium

theorem physicalPremium_bounds :
    physicalPremium ∈ Icc (558527216 / 10 ^ 10) (558527224 / 10 ^ 10) :=
  CertifiedPremiumContact.physical_bracket premium_bounds

theorem active13 : PairPremiumRegularity.Active shape NominalLogCost.cost 1 3 premium :=
  Shape124ContactNumerics.active13 premium_bounds

theorem active23 : PairPremiumRegularity.Active shape NominalLogCost.cost 2 3 premium :=
  Shape124ContactNumerics.active23 premium_bounds

theorem ordered : Ordered shape NominalLogCost.cost premium :=
  Shape124ContactNumerics.ordered premium_bounds

theorem coupling_eq : coupling shape premium (outerGain shape NominalLogCost.cost premium)
    (auxLevel shape NominalLogCost.cost premium)
    (gamma shape NominalLogCost.cost premium) (a shape NominalLogCost.cost premium)
    (beta shape NominalLogCost.cost premium) = NominalLogCost.cost :=
  sub_eq_zero.mp residual_zero

theorem pair_area_equations :
    area13 shape premium (outerGain shape NominalLogCost.cost premium)
      (a shape NominalLogCost.cost premium) (b shape NominalLogCost.cost premium) = 2 * NominalLogCost.cost ∧
    area23 shape premium (auxLevel shape NominalLogCost.cost premium)
      (gamma shape NominalLogCost.cost premium) (zeta shape NominalLogCost.cost premium) = 2 * NominalLogCost.cost :=
  CertifiedPremiumContact.pair_areas NominalLogCost.cost_pos active13 active23 ordered

theorem remaining_area_lt : remainingArea shape NominalLogCost.cost premium < 2 * NominalLogCost.cost :=
  Shape124ContactNumerics.remaining_area_lt premium_bounds

theorem slope_gap_bounds : slopeGap shape NominalLogCost.cost premium ∈
    Ioo (37978 / 1000000) (37990 / 1000000) :=
  Shape124ContactNumerics.slope_gap_bounds premium_bounds

theorem slope_gap_pos : 0 < slopeGap shape NominalLogCost.cost premium :=
  lt_trans (by norm_num : (0 : ℝ) < 37978 / 1000000) slope_gap_bounds.1

def outerLeverage : ℝ := outerSlope shape NominalLogCost.cost premium
def contactLeverage : ℝ := FourThresholdLeverage.ellQ shape
  (gamma shape NominalLogCost.cost premium) (a shape NominalLogCost.cost premium)
  (zeta shape NominalLogCost.cost premium) (beta shape NominalLogCost.cost premium)

theorem leverage_gap_bounds : contactLeverage - outerLeverage ∈
    Ioo (37978 / 1000000) (37990 / 1000000) := by
  unfold contactLeverage outerLeverage
  rw [← TransverseContactRegret.contactSlope_eq_ellQ ordered NominalLogCost.cost_pos active23]
  exact slope_gap_bounds

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull shape x shape_gt_one hx

/-- The actual left outer-pair and right four-threshold control regimes,
with every numerical contact condition discharged. -/
theorem actual_control_transition :
    ∃ C : Branches shape NominalLogCost.cost premium
        (gamma shape NominalLogCost.cost premium) (a shape NominalLogCost.cost premium)
        (u shape NominalLogCost.cost premium) (zeta shape NominalLogCost.cost premium)
        (b shape NominalLogCost.cost premium) (beta shape NominalLogCost.cost premium),
      HasDerivAt C.gain contactLeverage premium ∧
      (∀ᶠ eta in 𝓝[<] premium, TransverseContactControl.OuterRegion S 𝓕 eta NominalLogCost.cost
        (outerGain shape NominalLogCost.cost eta) NominalLogCost.cost_pos) ∧
      (∀ᶠ eta in 𝓝[>] premium, TransverseContactControl.FourRegion S 𝓕 eta NominalLogCost.cost
        (C.gain eta) NominalLogCost.cost_pos) := by
  obtain ⟨C, hd, hL, hR⟩ := TransverseContactControl.exists_two_sided_control
    (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
    ActualCIRControl.driver_continuous hnull shape x shape_gt_one hx ordered NominalLogCost.cost_pos
    active13 active23 coupling_eq remaining_area_lt (sub_pos.mp slope_gap_pos)
  refine ⟨C, ?_, hL, hR⟩
  simpa only [contactLeverage, TransverseContactRegret.contactSlope_eq_ellQ
    ordered NominalLogCost.cost_pos active23] using hd

/-- Literal one-sided derivatives of the actual full-menu value and its
non-differentiability, for every prescribed initial mode and positive state. -/
theorem actual_value_kink (initial : Fin 3) :
    ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial premium =
      outerGain shape NominalLogCost.cost premium ∧
    Tendsto (fun eta =>
      (ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial eta -
       ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial premium) /
        (eta - premium)) (𝓝[<] premium) (𝓝 outerLeverage) ∧
    Tendsto (fun eta =>
      (ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial eta -
       ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial premium) /
        (eta - premium)) (𝓝[>] premium) (𝓝 contactLeverage) ∧
    ¬ DifferentiableAt ℝ
      (ContactValueKink.realValue S NominalLogCost.cost NominalLogCost.cost_pos 𝓕 initial) premium :=
  ContactValueKink.actual_one_sided_derivatives_ae hBF hcont hnull shape x shape_gt_one hx
    ordered NominalLogCost.cost_pos active13 active23 coupling_eq remaining_area_lt
    (sub_pos.mp slope_gap_pos) initial

end ActualControl
end ItoPort.NominalPremiumContact
end
