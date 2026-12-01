import ItoPort.ShapeTwoNNOverlapCells00
import ItoPort.ShapeTwoNNOverlapCells01
import ItoPort.ShapeTwoNNOverlapCells02
import ItoPort.ShapeTwoNNOverlapCells03
import ItoPort.ShapeTwoNNOverlapCells04
import ItoPort.ShapeTwoNNOverlapCells05
import ItoPort.ShapeTwoNNOverlapCells06
import ItoPort.ShapeTwoNNOverlapCells07
import ItoPort.ShapeTwoNNOverlapCells08
import ItoPort.ShapeTwoNNOverlapCells09
import ItoPort.ShapeTwoNNOverlapCells10
import ItoPort.ShapeTwoNNOverlapCells11
import ItoPort.ShapeTwoNNOverlapCells12
import ItoPort.ShapeTwoNNOverlapCells13
import ItoPort.ShapeTwoNNOverlapCells14
import ItoPort.ShapeTwoNNOverlapCells15
import ItoPort.ShapeTwoNNOverlapCells16
import ItoPort.ShapeTwoNNOverlapCells17
import ItoPort.ShapeTwoBandTouch
import ItoPort.ShapeTwoNNTransition

/-!
# Complete finite cover of the overlapping pre-transition branch

The 414 rational cells cover [0.0141682,0.0607], including shared endpoints.
On its actual overlap part, all pair activity, root ordering, four strip
bounds, full control value, and adjacent attainment follow without numeric
premises. The exact band-touch point and smaller costs belong to the
separate weak-separation argument.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNOverlapCover
open Switching CompatibleAreas CertifiedNNTransition ShapeTwoNNBoxChecker
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- Exact finite coverage, with no omitted joining endpoint. -/
theorem covered : Covered 20 20 (70841 / 5000000) (607 / 10000) := by
  exact ShapeTwoNNOverlapCells00.covered.trans (ShapeTwoNNOverlapCells01.covered.trans (ShapeTwoNNOverlapCells02.covered.trans (ShapeTwoNNOverlapCells03.covered.trans (ShapeTwoNNOverlapCells04.covered.trans (ShapeTwoNNOverlapCells05.covered.trans (ShapeTwoNNOverlapCells06.covered.trans (ShapeTwoNNOverlapCells07.covered.trans (ShapeTwoNNOverlapCells08.covered.trans (ShapeTwoNNOverlapCells09.covered.trans (ShapeTwoNNOverlapCells10.covered.trans (ShapeTwoNNOverlapCells11.covered.trans (ShapeTwoNNOverlapCells12.covered.trans (ShapeTwoNNOverlapCells13.covered.trans (ShapeTwoNNOverlapCells14.covered.trans (ShapeTwoNNOverlapCells15.covered.trans (ShapeTwoNNOverlapCells16.covered.trans (ShapeTwoNNOverlapCells17.covered)))))))))))))))))

private theorem cost_pos {c : ℝ} (hc : ShapeTwoBandTouch.touchCost < c) : 0 < c :=
  ShapeTwoBandTouch.touchCost_pos.trans hc

/-- Actual root order throughout the strict overlap part of the cover. -/
theorem ordered {c : ℝ} (hc : ShapeTwoBandTouch.touchCost < c)
    (hcle : c ≤ 607 / 10000) : Ordered 2 (3 / 2) c := by
  have hcp := cost_pos hc
  have hcle' : c ≤ 38 / 625 := hcle.trans (by norm_num)
  have ha := ShapeTwoBandTouch.bothActive hcp hcle'
  have hs := ShapeTwoBandTouch.canonical_orders hcp hcle'
  apply NNOverlapGeometry.ordered_of_overlap_crossings (by norm_num)
    (by norm_num) (by norm_num) hcp ha.2.1 ha.2.2
    ((ShapeTwoBandTouch.overlap_iff hcp hcle').mpr hc)
  · norm_num [PairArea.peak]
    exact hs.2.2.1.le
  · norm_num [PairArea.peak]
    exact hs.2.2.2.1.le

/-- Both nonnegative strip quantities are at most the actual cost over the
entire interval, not merely at sampled costs. -/
theorem fourBounds {c : ℝ} (hc : ShapeTwoBandTouch.touchCost < c)
    (hcle : c ≤ 607 / 10000) :
    FourBounds 2 (3 / 2) c (gain 2 (3 / 2) c) (auxiliary 2 (3 / 2) c)
      (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (u 2 (3 / 2) c)
      (zeta 2 (3 / 2) c) (b 2 (3 / 2) c) (beta 2 (3 / 2) c) := by
  have hcp := cost_pos hc
  have hcle' : c ≤ 38 / 625 := hcle.trans (by norm_num)
  have hL : (70841 / 5000000 : ℝ) ≤ c := by
    have ht := ShapeTwoBandTouch.touchCost_spec.1.1
    norm_num [ShapeTwoBandTouch.leftCost] at ht
    linarith
  obtain ⟨d, hd, hdc⟩ := covered c ⟨hL, hcle⟩
  have hs := ShapeTwoBandTouch.canonical_orders hcp hcle'
  apply hd.fourBounds hdc ((ShapeTwoBandTouch.overlap_iff hcp hcle').mpr hc)
  · norm_num [PairArea.peak]
    exact hs.2.2.1.le
  · norm_num [PairArea.peak]
    exact hs.2.2.2.1.le

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "hF" => (by norm_num : (1 : ℝ) < 2)
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont 2 x hF hx

include hnull

/-- Actual full-class optimality and adjacent attainment from every initial
label on the complete overlapping pre-transition cost range. -/
theorem adjacent_optimal {c : ℝ} (hc : ShapeTwoBandTouch.touchCost < c)
    (hcle : c ≤ 607 / 10000) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal (S) c (cost_pos hc).le 𝓕 initial := by
  have ho := ordered hc hcle
  have hf := fourBounds hc hcle
  have ha := ShapeTwoBandTouch.bothActive (cost_pos hc) (hcle.trans (by norm_num))
  have h12 := area12_eq (cost_pos hc) ha.2.1 ho
  have h23 := area23_eq (cost_pos hc) ha.2.2 ho
  refine ⟨CompatibleAdjacentControl.value_eq hBF hBmeas hBcont hnull 2 x hF hx
    ho hf (cost_pos hc) h12 h23 initial, ?_⟩
  exact CompatibleAdjacentUpper.value_eq_and_attainment hBF hBmeas hBcont hnull 2 x hF hx
    ho hf.coupling_nonneg hf.outer_diff_nonneg (cost_pos hc) h12 h23 initial

end Actual

/-- The same actual optimality conclusion on the manuscript's a.e.-continuous
Brownian basis, using the proved repair in the supplied filtration. -/
theorem adjacent_optimal_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x) {c : ℝ}
    (hc : ShapeTwoBandTouch.touchCost < c) (hcle : c ≤ 607 / 10000) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal
      (ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx)
      c (cost_pos hc).le 𝓕 initial :=
  adjacent_optimal (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull x hx hc hcle initial

end ItoPort.ShapeTwoNNOverlapCover
