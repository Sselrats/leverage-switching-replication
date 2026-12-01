import ItoPort.ShapeTwoWideCells00
import ItoPort.ShapeTwoWideCells01
import ItoPort.ShapeTwoWideCells02
import ItoPort.ShapeTwoWideCells03
import ItoPort.ShapeTwoWideCells04
import ItoPort.ShapeTwoWideCells05
import ItoPort.ShapeTwoWideCells06
import ItoPort.ShapeTwoWideCells07
import ItoPort.ShapeTwoWideCells08
import ItoPort.ShapeTwoWideCells09
import ItoPort.ShapeTwoWideCells10
import ItoPort.ShapeTwoWideCells11
import ItoPort.ShapeTwoWideCells12
import ItoPort.ShapeTwoWideCells13
import ItoPort.ShapeTwoWideCells14
import ItoPort.ShapeTwoWideCells15
import ItoPort.ShapeTwoWideCells16
import ItoPort.ShapeTwoWideCells17
import ItoPort.ShapeTwoWideCells18
import ItoPort.ShapeTwoWideCells19
import ItoPort.ShapeTwoWideCells20
import ItoPort.ShapeTwoWideCells21
import ItoPort.ShapeTwoWideCells22
import ItoPort.ShapeTwoWideCells23
import ItoPort.ShapeTwoWideCells24
import ItoPort.ShapeTwoWideCells25
import ItoPort.ShapeTwoWideCells26
import ItoPort.ShapeTwoWideCells27
import ItoPort.ShapeTwoWideCells28
import ItoPort.ShapeTwoWideCells29
import ItoPort.ShapeTwoWideCells30
import ItoPort.ShapeTwoWideCells31
import ItoPort.ShapeTwoWideCells32
import ItoPort.ShapeTwoWideCells33
import ItoPort.ShapeTwoWideCells34
import ItoPort.ShapeTwoWideCells35
import ItoPort.ShapeTwoWideCells36
import ItoPort.ShapeTwoWideCells37
import ItoPort.ShapeTwoWideCells38
import ItoPort.ShapeTwoWideCells39
import ItoPort.ShapeTwoWideCells40
import ItoPort.ShapeTwoWideCells41
import ItoPort.ShapeTwoWideCells42
import ItoPort.ShapeTwoWideCells43
import ItoPort.ShapeTwoWideCells44
import ItoPort.ShapeTwoWideCells45
import ItoPort.ShapeTwoWideCells46
import ItoPort.ShapeTwoWideCells47
import ItoPort.ShapeTwoWideCells48
import ItoPort.ShapeTwoWideCells49
import ItoPort.ShapeTwoWideCells50
import ItoPort.ShapeTwoWideCells51
import ItoPort.ShapeTwoWideCells52
import ItoPort.ShapeTwoWideCells53
import ItoPort.ShapeTwoWideCells54
import ItoPort.ShapeTwoWideCells55
import ItoPort.ShapeTwoWideCells56
import ItoPort.ShapeTwoWideCells57
import ItoPort.ShapeTwoWideCells58
import ItoPort.ShapeTwoWideCells59
import ItoPort.ShapeTwoWideCells60
import ItoPort.ShapeTwoWideCells61
import ItoPort.ShapeTwoWideCells62
import ItoPort.ShapeTwoWideCells63
import ItoPort.ShapeTwoWideCells64
import ItoPort.ShapeTwoWideCells65
import ItoPort.ShapeTwoWideCells66
import ItoPort.ShapeTwoWideCells67
import ItoPort.ShapeTwoWideCells68
import ItoPort.ShapeTwoWideCells69
import ItoPort.ShapeTwoBandTouch
import ItoPort.ShapeTwoNNTransition
import ItoPort.WeakAdjacentControl

/-!
# Complete finite wide-quadratic cover through the first band contact

The finite cost and normalized-state certificates prove the actual wide
margin throughout [10^-7,0.014169]. On its weakly separated portion, the
literal adjacent policy attains the full control value, including the
exact touching cost. All initial labels are handled by actual charged
adjacent initialization.
-/

noncomputable section
namespace ItoPort.ShapeTwoWideCover
open Switching Set ShapeTwoWideCoverChecker
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

theorem covered : Covered 24 24 (1/10000000) (14169/1000000) := by
  exact ShapeTwoWideCells00.covered.trans (ShapeTwoWideCells01.covered.trans (ShapeTwoWideCells02.covered.trans (ShapeTwoWideCells03.covered.trans (ShapeTwoWideCells04.covered.trans (ShapeTwoWideCells05.covered.trans (ShapeTwoWideCells06.covered.trans (ShapeTwoWideCells07.covered.trans (ShapeTwoWideCells08.covered.trans (ShapeTwoWideCells09.covered.trans (ShapeTwoWideCells10.covered.trans (ShapeTwoWideCells11.covered.trans (ShapeTwoWideCells12.covered.trans (ShapeTwoWideCells13.covered.trans (ShapeTwoWideCells14.covered.trans (ShapeTwoWideCells15.covered.trans (ShapeTwoWideCells16.covered.trans (ShapeTwoWideCells17.covered.trans (ShapeTwoWideCells18.covered.trans (ShapeTwoWideCells19.covered.trans (ShapeTwoWideCells20.covered.trans (ShapeTwoWideCells21.covered.trans (ShapeTwoWideCells22.covered.trans (ShapeTwoWideCells23.covered.trans (ShapeTwoWideCells24.covered.trans (ShapeTwoWideCells25.covered.trans (ShapeTwoWideCells26.covered.trans (ShapeTwoWideCells27.covered.trans (ShapeTwoWideCells28.covered.trans (ShapeTwoWideCells29.covered.trans (ShapeTwoWideCells30.covered.trans (ShapeTwoWideCells31.covered.trans (ShapeTwoWideCells32.covered.trans (ShapeTwoWideCells33.covered.trans (ShapeTwoWideCells34.covered.trans (ShapeTwoWideCells35.covered.trans (ShapeTwoWideCells36.covered.trans (ShapeTwoWideCells37.covered.trans (ShapeTwoWideCells38.covered.trans (ShapeTwoWideCells39.covered.trans (ShapeTwoWideCells40.covered.trans (ShapeTwoWideCells41.covered.trans (ShapeTwoWideCells42.covered.trans (ShapeTwoWideCells43.covered.trans (ShapeTwoWideCells44.covered.trans (ShapeTwoWideCells45.covered.trans (ShapeTwoWideCells46.covered.trans (ShapeTwoWideCells47.covered.trans (ShapeTwoWideCells48.covered.trans (ShapeTwoWideCells49.covered.trans (ShapeTwoWideCells50.covered.trans (ShapeTwoWideCells51.covered.trans (ShapeTwoWideCells52.covered.trans (ShapeTwoWideCells53.covered.trans (ShapeTwoWideCells54.covered.trans (ShapeTwoWideCells55.covered.trans (ShapeTwoWideCells56.covered.trans (ShapeTwoWideCells57.covered.trans (ShapeTwoWideCells58.covered.trans (ShapeTwoWideCells59.covered.trans (ShapeTwoWideCells60.covered.trans (ShapeTwoWideCells61.covered.trans (ShapeTwoWideCells62.covered.trans (ShapeTwoWideCells63.covered.trans (ShapeTwoWideCells64.covered.trans (ShapeTwoWideCells65.covered.trans (ShapeTwoWideCells66.covered.trans (ShapeTwoWideCells67.covered.trans (ShapeTwoWideCells68.covered.trans (ShapeTwoWideCells69.covered)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem cost_pos {c : ℝ} (hc : c ∈ Icc (1/10000000) ShapeTwoBandTouch.touchCost) : 0 < c :=
  lt_of_lt_of_le (by norm_num) hc.1

private theorem numeric_mem {c : ℝ} (hc : c ∈ Icc (1/10000000) ShapeTwoBandTouch.touchCost) :
    c ∈ Icc (1/10000000) (14169/1000000) := by
  refine ⟨hc.1,hc.2.trans ?_⟩
  have h := ShapeTwoBandTouch.touchCost_spec.1.2
  norm_num [ShapeTwoBandTouch.rightCost] at h
  linarith

theorem weak_separation {c : ℝ} (hc : c ∈ Icc (1/10000000) ShapeTwoBandTouch.touchCost) :
    ∀ r s : Fin 2, r < s → uppers c s ≤ lowers c r := by
  have hcle : c ≤ 38/625 := hc.2.trans ShapeTwoBandTouch.touchCost_lt_cover_end.le
  have hw := (ShapeTwoBandTouch.weak_orders (cost_pos hc) hcle).1.mpr hc.2
  change PairPremiumRegularity.upper 2 c 2 3 (3/2) ≤ PairPremiumRegularity.lower 2 c 1 2 (3/2) at hw
  intro r s hrs
  have he : r=0 ∧ s=1 := by fin_cases r <;> fin_cases s <;> simp_all
  rcases he with ⟨rfl,rfl⟩
  simpa [uppers,lowers] using hw

theorem gain_eq (c : ℝ) :
    AdjacentBias.gain (3/2) CompatibleMeasureCertificate.levels (gains c) =
      CertifiedNNTransition.gain 2 (3/2) c := by
  norm_num [AdjacentBias.gain, CompatibleMeasureCertificate.levels, gains, Fin.sum_univ_two,
    PairCost.meanReward, CertifiedNNTransition.gain, CertifiedNNTransition.auxiliary,
    CertifiedNNTransition.pairValue]
  ring

private theorem levels_nonneg : ∀ k, 0 ≤ CompatibleMeasureCertificate.levels k := by
  intro k
  fin_cases k <;> norm_num [CompatibleMeasureCertificate.levels]

private theorem levels_strictMono : StrictMono CompatibleMeasureCertificate.levels := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [CompatibleMeasureCertificate.levels] at *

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

/-- Both actual values equal the adjacent gain, attained with finite expected
counts and an expected-average limit, even at exact first band contact. -/
theorem adjacent_optimal {c : ℝ}
    (hc : c ∈ Icc (1/10000000) ShapeTwoBandTouch.touchCost) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal (S) c (cost_pos hc).le 𝓕 initial := by
  obtain ⟨hb,hm⟩ := covered.bands_and_margin (numeric_mem hc)
  have hsep := weak_separation hc
  have hv := WeakAdjacentControl.value_eq_gain hBF hBmeas hBcont hnull hF hx
    (cost_pos hc) hb hsep levels_nonneg levels_strictMono hm initial
  rw [gain_eq] at hv
  obtain ⟨p,hgp,hcount,hlim,hadj⟩ := WeakAdjacentControl.exists_optimal_adjacent
    hBF hBmeas hBcont hnull hF hx (cost_pos hc) hb hsep levels_nonneg levels_strictMono hm initial
  rw [gain_eq] at hlim
  have hp : CompatibleAdjacentUpper.Adjacent p := by
    filter_upwards [hadj] with outcome ho
    intro n hn
    simpa only [Nat.add_sub_cancel] using ho (n+1) (by omega) hn
  have hgain := hgp.trans hv
  have hva : CompatibleAdjacentUpper.value (S) (3/2) c (cost_pos hc).le 𝓕 initial =
      (CertifiedNNTransition.gain 2 (3/2) c : EReal) := by
    apply le_antisymm
    · exact (CompatibleAdjacentUpper.value_le_full (S) (3/2) c (cost_pos hc).le).trans hv.le
    · rw [←hgain]
      exact CompatibleAdjacentUpper.gain_le_value (S) (3/2) c (cost_pos hc).le p hp
  exact ⟨hv,hva,p,hp,hcount,hlim,hgain⟩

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
    (hc : c ∈ Icc (1/10000000) ShapeTwoBandTouch.touchCost) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal
      (ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx)
      c (cost_pos hc).le 𝓕 initial :=
  adjacent_optimal (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull x hx hc initial

end ItoPort.ShapeTwoWideCover
