import ItoPort.ShapeTwoSuccessorCentral
import ItoPort.ShapeTwoSuccessorMonotoneData
import ItoPort.ShapeTwoSuccessorCoverData

/-!
# The full optimal successor above the shape-two NN contact

The finite arithmetic cover is converted into a genuine cost-varying
solution of the coupling equation. The actual adjacent residual is proved
positive using its derivative, while every full verification inequality is
proved at the new shooting gain. The final policy is the named initialized
four-threshold policy, from every initial label, on the original filtration.
-/

noncomputable section
namespace ItoPort.ShapeTwoSuccessorControl
open Switching CompatibleAreas Set Filter MeasureTheory ProbabilityTheory
open FourThresholdShooting
open scoped Topology NNReal ENNReal

/-- The certified five-cell derivative cover gives actual strict monotonicity
on the whole interval beyond the original contact tube. -/
theorem residual_strictMono :
    StrictMonoOn (CertifiedNNTransition.residual 2 (3 / 2)) (Icc (38 / 625) (17 / 200)) := by
  apply CertifiedNNTransition.residual_strictMonoOn (by norm_num)
  · intro c hc
    obtain ⟨cL, cU, C, hcc⟩ := ShapeTwoSuccessorMonotoneData.covered hc
    exact (C.p12_valid.certifies c hcc).1
  · intro c hc
    obtain ⟨cL, cU, C, hcc⟩ := ShapeTwoSuccessorMonotoneData.covered hc
    exact (C.p23_valid.certifies c hcc).1
  · intro c hc
    obtain ⟨cL, cU, C, hcc⟩ := ShapeTwoSuccessorMonotoneData.covered hc
    exact C.ordered hcc
  · intro c hc
    obtain ⟨cL, cU, C, hcc⟩ := ShapeTwoSuccessorMonotoneData.covered hc
    exact C.slope_positive hcc

theorem residual_positive {c : ℝ} (hc : c ∈ Icc (38 / 625) (17 / 200)) :
    0 < CertifiedNNTransition.residual 2 (3 / 2) c := by
  exact ShapeTwoNNEndpoint.residual_right_pos.trans_le
    (residual_strictMono.monotoneOn (by norm_num) hc hc.1)

/-- Actual adjacent-pair activity and ordered roots over the whole successor domain. -/
theorem neighboring_data {c : ℝ} (hc : c ∈ Icc (607 / 10000) (17 / 200)) :
    PairPremiumRegularity.Active 2 c 1 2 (3 / 2) ∧
    PairPremiumRegularity.Active 2 c 2 3 (3 / 2) ∧
    CertifiedNNTransition.Ordered 2 (3 / 2) c := by
  by_cases hh : c ≤ 38 / 625
  · have hcc : c ∈ Icc (607 / 10000) (38 / 625) := ⟨hc.1, hh⟩
    exact ⟨(ShapeTwoNNGeometry.actual_boxes hcc).active12,
      (ShapeTwoNNGeometry.actual_boxes hcc).active23, ShapeTwoNNGeometry.ordered hcc⟩
  · obtain ⟨cL, cU, C, hcc⟩ :=
      ShapeTwoSuccessorMonotoneData.covered (show c ∈ Icc (38 / 625) (17 / 200) from
        ⟨(lt_of_not_ge hh).le, hc.2⟩)
    exact ⟨(C.p12_valid.certifies c hcc).1, (C.p23_valid.certifies c hcc).1, C.ordered hcc⟩

theorem residual_positive_right_of_contact {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 17 / 200) :
    0 < CertifiedNNTransition.residual 2 (3 / 2) c := by
  by_cases hc : c ≤ 38 / 625
  · have hh := ShapeTwoNNTransition.residual_strictMono hNN
      (show c ∈ Icc (607 / 10000) (38 / 625) from ⟨hNN.1.trans hgt.le, hc⟩) hgt
    simpa only [hzero] using hh
  · exact residual_positive ⟨(lt_of_not_ge hc).le, hmax⟩

/-- Every cost above the actual NN contact, up to and including 0.085, has
new calibrated four-threshold data. All area and order assertions are outputs. -/
theorem calibrated_right {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 17 / 200) :
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  by_cases hc : c ≤ 38 / 625
  · exact ShapeTwoSuccessorCentral.calibrated_successor_right_of_contact hNN hzero hgt hc
  · have hcc : c ∈ Icc (38 / 625) (17 / 200) := ⟨(lt_of_not_ge hc).le, hmax⟩
    rcases ShapeTwoSuccessorCoverData.covered hcc with hpos | hfixed
    · obtain ⟨cL, cU, C, hcbox⟩ := hpos
      exact C.calibrated hcbox (residual_positive hcc)
    · obtain ⟨cL, cU, C, hcbox⟩ := hfixed
      exact C.calibrated hcbox

/-- The actual contact exists in the manuscript's exact bracket, and every
cost above that same contact has fully verified successor data. -/
theorem exists_contact_with_successors :
    ∃ cNN ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost,
      CertifiedNNTransition.residual 2 (3 / 2) cNN = 0 ∧
      ∀ c, cNN < c → c ≤ 17 / 200 →
        ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
          Q 2 (3 / 2) c g = c ∧
          area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
            (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
          FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
            (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
            (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  obtain ⟨cNN, hcNN, _⟩ := ShapeTwoNNTransition.exists_unique_contact
  have hcc : cNN ∈ Icc (607 / 10000) (38 / 625) := ⟨hcNN.1.1.le, hcNN.1.2.le⟩
  exact ⟨cNN, ShapeTwoNNTransition.precise_bracket_of_zero hcc hcNN.2, hcNN.2,
    fun c hc hm => calibrated_right hcc hcNN.2 hc hm⟩

/-- The same calibrated roots define a named initialized four-threshold policy.
It has finite expected switching count at every finite horizon, an actual
expected-average limit, and gain equal to the full admissible-policy value.
Only the supplied Brownian basis and the literal contact definition are inputs. -/
theorem value_and_named_attainment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 17 / 200) (initial : Fin 3) :
    let hc : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 607 / 10000) (hNN.1.trans hgt.le)
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧
      ∃ h : Ordered 2 (3 / 2) c g,
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) ∧
      CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
        (3 / 2) c hc.le 𝓕 initial = (g : EReal) ∧
      ShapeTwoNNTransition.Performance S c hc.le
        (FourThresholdControl.initializedPolicy
          (ActualCIRControl.driver_filtered hBF hcont hnull)
          (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
          hnull 2 x (by norm_num) hx h initial) g := by
  obtain ⟨g, hg, ho, hQ, h23, hbounds⟩ := calibrated_right hNN hzero hgt hmax
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 607 / 10000) (hNN.1.trans hgt.le)
  refine ⟨g, hg, ho, hQ, h23, hbounds, ?_, ?_⟩
  · exact FourThresholdControl.value_eq
      (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
      ActualCIRControl.driver_continuous hnull 2 x (by norm_num) hx ho hbounds hc hQ h23 initial
  · exact FourThresholdControl.initialized_policy_gain
      (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
      ActualCIRControl.driver_continuous hnull 2 x (by norm_num) hx ho hc hQ h23 initial


/-- Throughout the successor interval the entire adjacent-policy value is
still the actual adjacent gain, and every adjacent policy is strictly suboptimal.
Infinite expected switching counts remain admitted by the class definition. -/
theorem adjacent_value_and_strict_gap
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 17 / 200) (initial : Fin 3) :
    let hc : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 607 / 10000) (hNN.1.trans hgt.le)
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    CompatibleAdjacentUpper.value S (3 / 2) c hc.le 𝓕 initial =
        (CertifiedNNTransition.gain 2 (3 / 2) c : EReal) ∧
      CompatibleAdjacentUpper.value S (3 / 2) c hc.le 𝓕 initial <
        CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
          (3 / 2) c hc.le 𝓕 initial ∧
      ∀ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        CompatibleAdjacentUpper.Adjacent p →
        CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
          (3 / 2) c hc.le p <
        CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
          (3 / 2) c hc.le 𝓕 initial := by
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 607 / 10000) (hNN.1.trans hgt.le)
  obtain ⟨h12, h23, ho⟩ := neighboring_data ⟨hNN.1.trans hgt.le, hmax⟩
  have hr := residual_positive_right_of_contact hNN hzero hgt hmax
  exact ⟨CertifiedNNControl.adjacent_value_eq_ae_driver hBF hcont hnull 2 x
      (by norm_num) hx hc h12 h23 ho initial,
    CertifiedNNControl.value_lt_full_of_residual_pos_ae_driver hBF hcont hnull 2 x
      (by norm_num) hx hc h12 h23 ho hr initial,
    fun p hp => CertifiedNNControl.gain_lt_full_of_residual_pos_ae_driver hBF hcont hnull 2 x
      (by norm_num) hx hc h12 h23 ho hr p hp⟩


/-- Any two fully verified shooting gains at the same cost coincide, even
if they came from different finite rectangles. This is uniqueness of the
calibrated gain, not uniqueness of all optimal policies. -/
theorem calibrated_gain_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) {c g₁ g₂ : ℝ} (hc : 0 < c)
    (h₁ : Ordered 2 (3 / 2) c g₁) (h₂ : Ordered 2 (3 / 2) c g₂)
    (hQ₁ : Q 2 (3 / 2) c g₁ = c) (hQ₂ : Q 2 (3 / 2) c g₂ = c)
    (h23 : area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
      (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c)
    (hb₁ : FourBounds 2 (3 / 2) c g₁ (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
      (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g₁) (u 2 (3 / 2) c g₁)
      (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g₁) (beta 2 (3 / 2) c g₁))
    (hb₂ : FourBounds 2 (3 / 2) c g₂ (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
      (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g₂) (u 2 (3 / 2) c g₂)
      (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g₂) (beta 2 (3 / 2) c g₂)) :
    g₁ = g₂ := by
  have he₁ := FourThresholdControl.value_eq
    (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
    ActualCIRControl.driver_continuous hnull 2 x (by norm_num) hx h₁ hb₁ hc hQ₁ h23 (0 : Fin 3)
  have he₂ := FourThresholdControl.value_eq
    (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
    ActualCIRControl.driver_continuous hnull 2 x (by norm_num) hx h₂ hb₂ hc hQ₂ h23 (0 : Fin 3)
  exact EReal.coe_injective (he₁.symm.trans he₂)

end ItoPort.ShapeTwoSuccessorControl
