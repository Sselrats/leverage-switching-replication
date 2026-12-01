import ItoPort.ShapeTwoNNGeometry
import ItoPort.ShapeTwoNNEndpoint
import ItoPort.ShapeTwoNNStripBounds
import ItoPort.CompatibleAdjacentUpper
import ItoPort.CertifiedNNControl
import ItoPort.ShapeTwoNNPreciseEndpoint

/-!
# Certified local NN transition for the shape-two model

All scalar premises are discharged by rational kernel certificates. The
policy classification holds on `[0.0607, 0.0608]`, and finer endpoint
certificates locate its same boundary in the manuscript's 22-place bracket.
The conclusions do not assert a global cost classification.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNTransition

open Switching CompatibleAreas CertifiedNNTransition
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- The actual residual is strictly increasing throughout the certified
closed interval, including comparisons with either endpoint. -/
theorem residual_strictMono :
    StrictMonoOn (residual 2 (3 / 2)) (Icc (607 / 10000) (38 / 625)) :=
  residual_strictMonoOn (by norm_num)
    (fun _ hc => (ShapeTwoNNGeometry.actual_boxes hc).active12)
    (fun _ hc => (ShapeTwoNNGeometry.actual_boxes hc).active23)
    (fun _ hc => ShapeTwoNNGeometry.ordered hc)
    (fun _ hc => ShapeTwoNNGeometry.slope_positive hc)

/-- A unique actual residual zero lies strictly between the two certified
rational endpoints; no numerical root is assumed. -/
theorem exists_unique_contact :
    ∃! c : ℝ, c ∈ Ioo (607 / 10000) (38 / 625) ∧ residual 2 (3 / 2) c = 0 :=
  exists_unique_zero (by norm_num) (by norm_num)
    (fun _ hc => (ShapeTwoNNGeometry.actual_boxes hc).active12)
    (fun _ hc => (ShapeTwoNNGeometry.actual_boxes hc).active23)
    (fun _ hc => ShapeTwoNNGeometry.ordered hc)
    (fun _ hc => ShapeTwoNNGeometry.slope_positive hc)
    ShapeTwoNNEndpoint.residual_left_neg ShapeTwoNNEndpoint.residual_right_pos

theorem cost_pos {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) : 0 < c := by
  linarith [hc.1]

/-- The unique zero in the coarse interval lies in the exact manuscript
bracket, using actual residual signs at its two rational endpoints. -/
theorem precise_bracket_of_zero {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hz : residual 2 (3 / 2) c = 0) :
    c ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost := by
  have hl : ShapeTwoNNPreciseEndpoint.leftCost ∈ Icc (607 / 10000 : ℝ) (38 / 625) := by
    norm_num [ShapeTwoNNPreciseEndpoint.leftCost]
  have hh : ShapeTwoNNPreciseEndpoint.rightCost ∈ Icc (607 / 10000 : ℝ) (38 / 625) := by
    norm_num [ShapeTwoNNPreciseEndpoint.rightCost]
  constructor
  · by_contra hn
    have he := residual_strictMono.monotoneOn hc hl (le_of_not_gt hn)
    rw [hz] at he
    exact (not_le_of_gt ShapeTwoNNPreciseEndpoint.residual_left_neg) he
  · by_contra hn
    have he := residual_strictMono.monotoneOn hh hc (le_of_not_gt hn)
    rw [hz] at he
    exact (not_le_of_gt ShapeTwoNNPreciseEndpoint.residual_right_pos) he

/-- The actual neighboring areas equal twice the cost on the entire tube. -/
theorem neighboring_areas {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) :
    area12 2 (3 / 2) (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
        (u 2 (3 / 2) c) (beta 2 (3 / 2) c) = 2 * c ∧
      area23 2 (3 / 2) (auxiliary 2 (3 / 2) c)
        (gamma 2 (3 / 2) c) (zeta 2 (3 / 2) c) = 2 * c :=
  ⟨area12_eq (cost_pos hc) (ShapeTwoNNGeometry.actual_boxes hc).active12
      (ShapeTwoNNGeometry.ordered hc),
    area23_eq (cost_pos hc) (ShapeTwoNNGeometry.actual_boxes hc).active23
      (ShapeTwoNNGeometry.ordered hc)⟩

/-- The actual one-way coupling is nonnegative, while the reverse area
difference is nonnegative and strictly below every cost in this tube. -/
theorem actual_strip {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) :
    0 ≤ coupling 2 (3 / 2) (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
        (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (beta 2 (3 / 2) c) ∧
      0 ≤ area13 2 (3 / 2) (gain 2 (3 / 2) c) (a 2 (3 / 2) c) (b 2 (3 / 2) c) -
        coupling 2 (3 / 2) (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
          (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (beta 2 (3 / 2) c) ∧
      area13 2 (3 / 2) (gain 2 (3 / 2) c) (a 2 (3 / 2) c) (b 2 (3 / 2) c) -
        coupling 2 (3 / 2) (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
          (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (beta 2 (3 / 2) c) < c := by
  have h := ShapeTwoNNGeometry.actual_boxes hc
  have hstrip := ShapeTwoNNStripBounds.strip_bounds
    (g12 := pairValue 2 (3 / 2) 1 2 c) (g23 := pairValue 2 (3 / 2) 2 3 c)
    (gamma := gamma 2 (3 / 2) c) (a := a 2 (3 / 2) c)
    (b := b 2 (3 / 2) c) (beta := beta 2 (3 / 2) c)
    (by convert h.gain12 using 1; norm_num)
    h.gain23 (by convert h.gamma using 1; norm_num)
    (by convert h.a using 1; norm_num)
    (by convert h.b using 1; norm_num)
    (by convert h.beta using 1; norm_num) hc
  have hg : gain 2 (3 / 2) c =
      pairValue 2 (3 / 2) 1 2 c + pairValue 2 (3 / 2) 2 3 c - 1 := by
    norm_num [gain, auxiliary, PairCost.meanReward]
    ring
  have hk : auxiliary 2 (3 / 2) c = pairValue 2 (3 / 2) 2 3 c - 1 := by
    norm_num [auxiliary, PairCost.meanReward]
  simpa only [hg, hk, area13, PairArea.bandArea] using hstrip

theorem fourBounds_of_nonpos {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hr : residual 2 (3 / 2) c ≤ 0) :
    FourBounds 2 (3 / 2) c (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
      (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (u 2 (3 / 2) c)
      (zeta 2 (3 / 2) c) (b 2 (3 / 2) c) (beta 2 (3 / 2) c) := by
  have hs := actual_strip hc
  have ha := neighboring_areas hc
  have hcp := cost_pos hc
  refine ⟨hs.1, ?_, hs.2.1, hs.2.2.le, ?_, ha.1.le, ?_, ha.2.le⟩
  · exact sub_nonpos.mp hr
  · rw [ha.1]
    positivity
  · rw [ha.2]
    positivity

section Statements
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Genuine finite-horizon count integrability and expected-average
convergence, together with the actual liminf objective, for the same policy. -/
def Performance (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (c : ℝ) (hc : 0 ≤ c) {initial : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (g : ℝ) : Prop :=
  (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S CompatibleMeasureCertificate.levels
      (fun _ => 0) (3 / 2) c hc p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
    CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
      (3 / 2) c hc p = (g : EReal)

/-- Both actual values equal the NN gain, which is attained by an actual
adjacent policy with a genuine average limit. -/
def LeftOptimal (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (c : ℝ) (hc : 0 ≤ c) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Fin 3) : Prop :=
  CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
      (3 / 2) c hc 𝓕 initial = (gain 2 (3 / 2) c : EReal) ∧
    CompatibleAdjacentUpper.value S (3 / 2) c hc 𝓕 initial = (gain 2 (3 / 2) c : EReal) ∧
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CompatibleAdjacentUpper.Adjacent p ∧ Performance S c hc p (gain 2 (3 / 2) c)

/-- The actual adjacent supremum is strictly below the full value. Every
policy in the adjacent class is therefore strictly suboptimal, even when
its expected finite-horizon intervention count is infinite. -/
def RightExcluded (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (c : ℝ) (hc : 0 ≤ c) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Fin 3) : Prop :=
  CompatibleAdjacentUpper.value S (3 / 2) c hc 𝓕 initial = (gain 2 (3 / 2) c : EReal) ∧
    CompatibleAdjacentUpper.value S (3 / 2) c hc 𝓕 initial <
      CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
        (3 / 2) c hc 𝓕 initial ∧
    (∀ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CompatibleAdjacentUpper.Adjacent p →
      CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
        (3 / 2) c hc p < CIRSwitchingControl.value S CompatibleMeasureCertificate.levels
          (fun _ => 0) (3 / 2) c hc 𝓕 initial) ∧
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      Performance S c hc p (gain 2 (3 / 2) c + residual 2 (3 / 2) c / A 2 (3 / 2) c) ∧
      (gain 2 (3 / 2) c : EReal) < CIRSwitchingControl.gain S
        CompatibleMeasureCertificate.levels (fun _ => 0) (3 / 2) c hc p
end Statements

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "hF" => (by norm_num : (1 : ℝ) < 2)
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont 2 x hF hx

include hnull

/-- Actual optimality on the nonpositive side of the certified residual. -/
theorem left_optimal {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hr : residual 2 (3 / 2) c ≤ 0) (initial : Fin 3) :
    LeftOptimal (S) c (cost_pos hc).le 𝓕 initial := by
  have ho := ShapeTwoNNGeometry.ordered hc
  have hs := actual_strip hc
  have ha := neighboring_areas hc
  refine ⟨CompatibleAdjacentControl.value_eq hBF hBmeas hBcont hnull 2 x hF hx
      ho (fourBounds_of_nonpos hc hr) (cost_pos hc) ha.1 ha.2 initial, ?_⟩
  exact CompatibleAdjacentUpper.value_eq_and_attainment hBF hBmeas hBcont hnull 2 x hF hx
    ho hs.1 hs.2.1 (cost_pos hc) ha.1 ha.2 initial

/-- At the actual contact, the named four-threshold policy has the same
gain as the adjacent optimizer, with its own expected-average limit. -/
theorem contact_four_performance {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hr : residual 2 (3 / 2) c = 0) (initial : Fin 3) :
    Performance (S) c (cost_pos hc).le
      (FourThresholdControl.initializedPolicy hBF hBmeas hBcont hnull 2 x hF hx
        (ShapeTwoNNGeometry.ordered hc) initial) (gain 2 (3 / 2) c) :=
  FourThresholdControl.initialized_policy_gain hBF hBmeas hBcont hnull 2 x hF hx
    (ShapeTwoNNGeometry.ordered hc) (cost_pos hc) (sub_eq_zero.mp hr)
    (neighboring_areas hc).2 initial

/-- Positive residual exhibits an actual improving policy and excludes
every actual adjacent policy from full-class optimality. -/
theorem right_excluded {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hr : 0 < residual 2 (3 / 2) c) (initial : Fin 3) :
    RightExcluded (S) c (cost_pos hc).le 𝓕 initial := by
  have ho := ShapeTwoNNGeometry.ordered hc
  have hb := ShapeTwoNNGeometry.actual_boxes hc
  refine ⟨CertifiedNNControl.adjacent_value_eq hBF hBmeas hBcont hnull 2 x hF hx
      (cost_pos hc) hb.active12 hb.active23 ho initial,
    CertifiedNNControl.value_lt_full_of_residual_pos hBF hBmeas hBcont hnull 2 x hF hx
      (cost_pos hc) hb.active12 hb.active23 ho hr initial,
    fun p hp => CertifiedNNControl.gain_lt_full_of_residual_pos hBF hBmeas hBcont hnull 2 x hF hx
      (cost_pos hc) hb.active12 hb.active23 ho hr p hp, ?_⟩
  obtain ⟨p, hcount, hlim, hg, hgt⟩ := CertifiedNNControl.exists_improving_policy
    hBF hBmeas hBcont hnull 2 x hF hx (cost_pos hc) hb.active23 ho hr initial
  exact ⟨p, ⟨hcount, hlim, hg⟩, hgt⟩

/-- Local stochastic classification with a unique actual cost boundary.
The left assertion covers `[0.0607,cNN]`, and the right assertion covers
`(cNN,0.0608]`. At the boundary both the adjacent optimizer and the named
four-threshold policy attain the full value. All numeric and stochastic
obligations are proved from the supplied Brownian basis. -/
theorem exists_unique_local_transition :
    ∃! cNN : ℝ, cNN ∈ Ioo (607 / 10000) (38 / 625) ∧
      residual 2 (3 / 2) cNN = 0 ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), c ≤ cNN →
        ∀ initial : Fin 3, LeftOptimal (S) c (cost_pos hc).le 𝓕 initial) ∧
      (∀ (hc : cNN ∈ Icc (607 / 10000) (38 / 625)) (initial : Fin 3),
        Performance (S) cNN (cost_pos hc).le
          (FourThresholdControl.initializedPolicy hBF hBmeas hBcont hnull 2 x hF hx
            (ShapeTwoNNGeometry.ordered hc) initial) (gain 2 (3 / 2) cNN)) ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), cNN < c →
        ∀ initial : Fin 3, RightExcluded (S) c (cost_pos hc).le 𝓕 initial) := by
  obtain ⟨cNN, ⟨hcNN, hz⟩, hunique⟩ := exists_unique_contact
  have hclosed : cNN ∈ Icc (607 / 10000) (38 / 625) := ⟨hcNN.1.le, hcNN.2.le⟩
  refine ⟨cNN, ⟨hcNN, hz, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc hle initial
    apply left_optimal hBF hBmeas hBcont hnull x hx hc
    simpa only [hz] using residual_strictMono.monotoneOn hc hclosed hle
  · intro hc initial
    exact contact_four_performance hBF hBmeas hBcont hnull x hx hc hz initial
  · intro c hc hlt initial
    apply right_excluded hBF hBmeas hBcont hnull x hx hc
    simpa only [hz] using residual_strictMono hclosed hc hlt
  · intro d hd
    exact hunique d ⟨hd.1, hd.2.1⟩

/-- The same actual stochastic transition, now located in the exact
22-place rational bracket. The classified policy interval remains the
certified coarse interval on both sides of this same boundary. -/
theorem exists_unique_precise_local_transition :
    ∃! cNN : ℝ,
      cNN ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost ∧
      residual 2 (3 / 2) cNN = 0 ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), c ≤ cNN →
        ∀ initial : Fin 3, LeftOptimal (S) c (cost_pos hc).le 𝓕 initial) ∧
      (∀ (hc : cNN ∈ Icc (607 / 10000) (38 / 625)) (initial : Fin 3),
        Performance (S) cNN (cost_pos hc).le
          (FourThresholdControl.initializedPolicy hBF hBmeas hBcont hnull 2 x hF hx
            (ShapeTwoNNGeometry.ordered hc) initial) (gain 2 (3 / 2) cNN)) ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), cNN < c →
        ∀ initial : Fin 3, RightExcluded (S) c (cost_pos hc).le 𝓕 initial) := by
  obtain ⟨cNN, hcNN, hunique⟩ := exists_unique_local_transition hBF hBmeas hBcont hnull x hx
  refine ⟨cNN, ⟨precise_bracket_of_zero ⟨hcNN.1.1.le, hcNN.1.2.le⟩ hcNN.2.1, hcNN.2⟩, ?_⟩
  intro d hd
  apply hunique d
  refine ⟨⟨?_, ?_⟩, hd.2⟩
  · exact lt_trans (by norm_num [ShapeTwoNNPreciseEndpoint.leftCost]) hd.1.1
  · exact lt_trans hd.1.2 (by norm_num [ShapeTwoNNPreciseEndpoint.rightCost])

end Control

/-- The same local classification for an a.e.-continuous supplied driver.
Its filtration, initial label and full admissible class are retained. -/
theorem exists_unique_local_transition_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) :
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    ∃! cNN : ℝ, cNN ∈ Ioo (607 / 10000) (38 / 625) ∧
      residual 2 (3 / 2) cNN = 0 ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), c ≤ cNN →
        ∀ initial : Fin 3, LeftOptimal S c (cost_pos hc).le 𝓕 initial) ∧
      (∀ (hc : cNN ∈ Icc (607 / 10000) (38 / 625)) (initial : Fin 3),
        Performance S cNN (cost_pos hc).le
          (FourThresholdControl.initializedPolicy
            (ActualCIRControl.driver_filtered hBF hcont hnull)
            (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
            hnull 2 x (by norm_num) hx (ShapeTwoNNGeometry.ordered hc) initial)
          (gain 2 (3 / 2) cNN)) ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), cNN < c →
        ∀ initial : Fin 3, RightExcluded S c (cost_pos hc).le 𝓕 initial) :=
  exists_unique_local_transition (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull x hx

/-- Precise-bracket local classification on the supplied a.e.-continuous
Brownian basis, with the original filtration and full policy class. -/
theorem exists_unique_precise_local_transition_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) :
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    ∃! cNN : ℝ,
      cNN ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost ∧
      residual 2 (3 / 2) cNN = 0 ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), c ≤ cNN →
        ∀ initial : Fin 3, LeftOptimal S c (cost_pos hc).le 𝓕 initial) ∧
      (∀ (hc : cNN ∈ Icc (607 / 10000) (38 / 625)) (initial : Fin 3),
        Performance S cNN (cost_pos hc).le
          (FourThresholdControl.initializedPolicy
            (ActualCIRControl.driver_filtered hBF hcont hnull)
            (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
            hnull 2 x (by norm_num) hx (ShapeTwoNNGeometry.ordered hc) initial)
          (gain 2 (3 / 2) cNN)) ∧
      (∀ c (hc : c ∈ Icc (607 / 10000) (38 / 625)), cNN < c →
        ∀ initial : Fin 3, RightExcluded S c (cost_pos hc).le 𝓕 initial) :=
  exists_unique_precise_local_transition (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull x hx

end ItoPort.ShapeTwoNNTransition
