import ItoPort.ShapeTwoSuccessorCentralData
import ItoPort.FourThresholdAreaBounds
import ItoPort.ShapeTwoNNTransition

/-!
# A calibrated optimal successor throughout the NN contact tube

For every cost strictly above the actual NN contact and at most 0.0608, the
actual coupling equation is solved inside one certified gain rectangle.
The resulting four-threshold policy attains the full stochastic value.
This solves the shooting equation anew at each cost; it is not the frozen
policy used only to prove exclusion of the adjacent class.
-/

noncomputable section
namespace ItoPort.ShapeTwoSuccessorCentral
open Switching CompatibleAreas Set Filter MeasureTheory ProbabilityTheory
open ShapeTwoSuccessorCentralData FourThresholdShooting ShapeTwoResidualBounds
open scoped Topology NNReal ENNReal

theorem aux_bounds {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) :
    CertifiedNNTransition.auxiliary 2 (3 / 2) c ∈ Icc auxLo auxHi := by
  have h := (ShapeTwoPair23Certificate.pair23_tube c hc).2.1
  unfold CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
  norm_num [PairCost.meanReward, auxLo, auxHi] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem adjacent_gain_bounds {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) :
    CertifiedNNTransition.gain 2 (3 / 2) c ∈ Icc gainLo gainHi := by
  have h12 := (ShapeTwoPairCertificate.pair12_tube c hc).2.1
  have h23 := (ShapeTwoPair23Certificate.pair23_tube c hc).2.1
  unfold CertifiedNNTransition.gain CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
  norm_num [PairCost.meanReward, gainLo, gainHi] at h12 h23 ⊢
  constructor <;> linarith [h12.1, h12.2, h23.1, h23.2]

theorem ordered_range {c g : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hg : g ∈ Icc gainLo gainHi) : Ordered 2 (3 / 2) c g :=
  rectangle.ordered_at_cost (by norm_num) (by norm_num) hg (aux_bounds hc)

theorem upperQ_lt_cost {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625)) :
    Q 2 (3 / 2) c gainHi < c := by
  let k := CertifiedNNTransition.auxiliary 2 (3 / 2) c
  have hk : k ∈ Icc auxLo auxHi := aux_bounds hc
  have h23 : PairCost.meanReward (3 / 2) 2 + k ∈
      Icc (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) :=
    ⟨add_le_add le_rfl hk.1, add_le_add le_rfl hk.2⟩
  have he : PairCost.meanReward (3 / 2) 2 + k = CertifiedNNTransition.pairValue 2 (3 / 2) 2 3 c := by
    dsimp [k, CertifiedNNTransition.auxiliary]
    ring
  rw [he] at h23
  have hγ := (pair23Box.lower_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) h23).1
  have hγ' : CertifiedNNTransition.gamma 2 (3 / 2) c ∈
      Icc pair23Box.lowerLo pair23Box.lowerHi := ⟨hγ.1.le, hγ.2.le⟩
  have ha := (upperGain13Box.lower_spec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show gainHi ∈ Icc gainHi gainHi from ⟨le_rfl, le_rfl⟩)).1
  have ha' : a 2 (3 / 2) c gainHi ∈ Icc upperGain13Box.lowerLo upperGain13Box.lowerHi :=
    ⟨ha.1.le, ha.2.le⟩
  have h12 : gainHi - k ∈ Icc (gainHi - auxHi) (gainHi - auxLo) :=
    ⟨sub_le_sub le_rfl hk.2, sub_le_sub le_rfl hk.1⟩
  have hβ := (upperGain12Box.upper_spec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h12).1
  have hβ' : beta 2 (3 / 2) c gainHi ∈ Icc upperGain12Box.upperLo upperGain12Box.upperHi :=
    ⟨hβ.1.le, hβ.2.le⟩
  have hk' : k + 1 ∈ Icc (1 + auxLo) (1 + auxHi) := by
    constructor <;> linarith [hk.1, hk.2]
  have hh := coupling_box_bounds 24 24
    (G12 := (gainHi - auxHi, gainHi - auxLo)) (G23 := (1 + auxLo, 1 + auxHi))
    (gammaBox := (pair23Box.lowerLo, pair23Box.lowerHi))
    (aBox := (upperGain13Box.lowerLo, upperGain13Box.lowerHi))
    (betaBox := (upperGain12Box.upperLo, upperGain12Box.upperHi)) h12 hk' hγ' ha' hβ'
    (by norm_num [gainHi, auxHi]) (by norm_num [auxLo])
    (by norm_num [pair23Box]) (by norm_num [pair23Box, upperGain13Box])
    (by norm_num [upperGain13Box, upperGain12Box]) (by norm_num [upperGain12Box])
  have hg : gainHi - k + (k + 1) - 1 = gainHi := by ring
  rw [hg, add_sub_cancel_right] at hh
  exact (hh.2.trans_lt upperQ_numeric).trans_le hc.1

theorem outer_area_bounds {c g : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hg : g ∈ Icc gainLo gainHi) :
    c ≤ area13 2 (3 / 2) g (a 2 (3 / 2) c g) (b 2 (3 / 2) c g) ∧
      area13 2 (3 / 2) g (a 2 (3 / 2) c g) (b 2 (3 / 2) c g) ≤ 2 * c := by
  have hp : gainHi ≤ PairArea.curve 2 (3 / 2) 1 3 (PairArea.peak (3 / 2) 1 3) :=
    pair13Box.lower_right.le.trans (PairArea.curve_le_peak (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [pair13Box]))
  exact FourThresholdAreaBounds.area13_bounds (ordered_range hc hg) hg hc
    (by norm_num [PairCost.meanReward, gainLo]) hp
    outer_area_endpoint_bounds.1 outer_area_endpoint_bounds.2

/-- Every positive residual in the entire certified cost tube admits an
actual improved shooting solution and all deterministic verification bounds. -/
theorem calibrated_successor {c : ℝ} (hc : c ∈ Icc (607 / 10000) (38 / 625))
    (hr : 0 < CertifiedNNTransition.residual 2 (3 / 2) c) :
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  have hN := adjacent_gain_bounds hc
  have hleft : c < Q 2 (3 / 2) c (CertifiedNNTransition.gain 2 (3 / 2) c) := by
    rw [Q_at_adjacent_gain]
    linarith
  have hright := upperQ_lt_cost hc
  have hNHi : CertifiedNNTransition.gain 2 (3 / 2) c < gainHi :=
    lt_of_le_of_ne hN.2 (by intro he; rw [he] at hleft; exact (not_lt_of_ge hright.le) hleft)
  have ho : ∀ g ∈ Icc (CertifiedNNTransition.gain 2 (3 / 2) c) gainHi,
      Ordered 2 (3 / 2) c g := fun g hg => ordered_range hc ⟨hN.1.trans hg.1, hg.2⟩
  obtain ⟨g, hg, _⟩ := exists_unique_gain hNHi ho hleft hright
  have hgbox : g ∈ Icc gainLo gainHi := ⟨hN.1.trans hg.1.1.le, hg.1.2.le⟩
  have horder := ordered_range hc hgbox
  have hcp := ShapeTwoNNTransition.cost_pos hc
  have h12 := (ShapeTwoPairCertificate.pair12_tube c hc).1
  have h23 := (ShapeTwoPair23Certificate.pair23_tube c hc).1
  exact ⟨g, hg.1.1, horder, hg.2, area23_eq hcp h23 horder,
    fourBounds_of_area_bounds hcp h23 horder hg.2 (outer_area_bounds hc hgbox)
      (area12_le_of_adjacent_gain_le hcp h12 horder hg.1.1.le)⟩

/-- Above the actual contact, strict residual monotonicity discharges the
positive-residual input throughout the closed right portion of the tube. -/
theorem calibrated_successor_right_of_contact {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 38 / 625) :
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  have hc : c ∈ Icc (607 / 10000) (38 / 625) := ⟨hNN.1.trans hgt.le, hmax⟩
  have hr := ShapeTwoNNTransition.residual_strictMono hNN hc hgt
  rw [hzero] at hr
  exact calibrated_successor hc hr

/-- Full stochastic optimality and actual policy performance, from every
initial mode, for an a.e.-continuous supplied Brownian driver. -/
theorem value_and_attainment_right_of_contact
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) {cNN c : ℝ}
    (hNN : cNN ∈ Icc (607 / 10000) (38 / 625))
    (hzero : CertifiedNNTransition.residual 2 (3 / 2) cNN = 0)
    (hgt : cNN < c) (hmax : c ≤ 38 / 625) (initial : Fin 3) :
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧
      CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
        (3 / 2) c (ShapeTwoNNTransition.cost_pos ⟨hNN.1.trans hgt.le, hmax⟩).le 𝓕 initial = (g : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        ShapeTwoNNTransition.Performance S c
          (ShapeTwoNNTransition.cost_pos ⟨hNN.1.trans hgt.le, hmax⟩).le p g := by
  obtain ⟨g, hgain, ho, hQ, h23, hf⟩ := calibrated_successor_right_of_contact hNN hzero hgt hmax
  have hc := ShapeTwoNNTransition.cost_pos ⟨hNN.1.trans hgt.le, hmax⟩
  have hh := FourThresholdControl.value_eq_and_attainment
    (ActualCIRControl.driver_filtered hBF hcont hnull) (ActualCIRControl.driver_measurable hBF)
    ActualCIRControl.driver_continuous hnull 2 x (by norm_num) hx ho hf hc hQ h23 initial
  obtain ⟨p, hcount, hlim, hvalue⟩ := hh.2
  exact ⟨g, hgain, hh.1, p, hcount, hlim, hvalue.trans hh.1⟩

end ItoPort.ShapeTwoSuccessorCentral
