import ItoPort.Shape124NominalFourData
import ItoPort.Shape124NominalPairValues
import ItoPort.NormalizedFourThresholdControl
import ItoPort.PhysicalCIRControl

/-!
# Actual nominal all-jump gain and the physical deletion loss

The exact 18 bp logarithmic cost is retained. Finite certificates construct
an attaining four-threshold policy and enclose the actual control supremum.
The physical comparison uses the actual time/state-changed policy class and
the exact optimal outer-pair value, not the gain of one improving cycle.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.Shape124NominalControl
open Switching Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

private theorem cost_mem : NominalLogCost.cost ∈
    Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

theorem normalized_gain_bounds {z : ℝ}
    (hz : z ∈ Icc Shape124NominalFourData.certificate.zLo Shape124NominalFourData.certificate.zHi) :
    NormalizedPairArea.gain (124/45) (3/2) 1 z ∈
      Ioo (1306324555361/1000000000000) (653162287681/500000000000) := by
  change z ∈ Icc (835087539/10000000000) (83508755901/1000000000000) at hz
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale (124/45) ∧ NormalizedPairArea.qScale (124/45) ≤ _ at hq
  have hL := mul_le_mul hq.1 hz.1 (by norm_num : (0:ℝ) ≤ 835087539/10000000000)
    (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)).le
  have hU := mul_le_mul hq.2 hz.2
    ((by norm_num : (0:ℝ) ≤ 835087539/10000000000).trans hz.1)
    (by norm_num : (0:ℝ) ≤ 366817306433789/10^14)
  norm_num [NormalizedPairArea.gain, PairCost.meanReward]
  constructor <;> nlinarith

theorem physical_gain_difference_bounds {z : ℝ}
    (hz : z ∈ Icc Shape124NominalFourData.certificate.zLo Shape124NominalFourData.certificate.zHi) :
    (NormalizedPairArea.gain (124/45) (3/2) 1 z -
      PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 3 (3/2))/25 ∈
      Ioo (169517918/1000000000000) (2118984/12500000000) := by
  have hg := normalized_gain_bounds hz
  have hp := Shape124NominalPairValues.pair13_value_bounds
  constructor <;> linarith [hg.1,hg.2,hp.1,hp.2]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hB hcont hnull (124/45) x (by norm_num) hx
local notation "V" => CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
  (3/2) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕

/-- Actual full-menu value enclosure, for every prescribed initial label. -/
theorem value_bounds (initial : Fin 3) :
    V initial ∈ Ioo (1306324555361/1000000000000 : EReal)
      (653162287681/500000000000 : EReal) := by
  obtain ⟨z,hz,_,hv,_⟩ := NormalizedFourThresholdControl.value_eq_and_attainment
    Shape124NominalFourData.certificate cost_mem hB hcont hnull x hx initial
  rw [hv]
  have hg := normalized_gain_bounds ⟨hz.1.le,hz.2.le⟩
  exact ⟨EReal.coe_lt_coe_iff.mpr hg.1, EReal.coe_lt_coe_iff.mpr hg.2⟩

/-- The same actual value exceeds the adjacent gain by the printed margin. -/
theorem adjacent_gap (initial : Fin 3) :
    ((PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 2 (3/2) +
      PairPremiumRegularity.value (124/45) NominalLogCost.cost 2 3 (3/2) - 1 +
      19207/10000000 : ℝ) : EReal) < V initial := by
  have h := Shape124NominalPairValues.adjacentSum_le
  have hnum : PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 2 (3/2) +
      PairPremiumRegularity.value (124/45) NominalLogCost.cost 2 3 (3/2) - 1 +
      19207/10000000 < (1306324555361/1000000000000 : ℝ) := by linarith
  exact (EReal.coe_lt_coe_iff.mpr hnum).trans
    (value_bounds hB hcont hnull x hx initial).1

/-- A genuine admissible policy attains the actual full supremum; finite
expected switching counts are also conclusions of the construction. -/
theorem attained (initial : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
        (3/2) NominalLogCost.cost NominalLogCost.cost_pos.le p = V initial := by
  obtain ⟨_,_,_,_,p,hp,_,hg⟩ := NormalizedFourThresholdControl.value_eq_and_attainment
    Shape124NominalFourData.certificate cost_mem hB hcont hnull x hx initial
  exact ⟨p,hp,hg⟩

def logLoss : ℝ := -Real.log ((4991:ℝ)/5000)
def clockRate : ℝ≥0 := ⟨31/10, by norm_num⟩
theorem logLoss_pos : 0 < logLoss := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
theorem clockRate_pos : 0 < clockRate := by
  change (0:ℝ) < 31/10
  norm_num

private theorem physical_value_eq {Label : Type*} [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] [DecidableEq Label] (level : Label → ℝ) (initial : Label) :
    PhysicalCIRControl.value S (1/25) clockRate clockRate_pos level (fun _ => 0)
      (3/50) logLoss logLoss_pos.le 𝓕 initial =
      ((1/25 : ℝ) : EReal)*CIRSwitchingControl.value S level (fun _ => 0)
        (3/2) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕 initial := by
  have hc : (clockRate:ℝ)*logLoss/(1/25) = NominalLogCost.cost := by
    change (31/10:ℝ)*logLoss/(1/25) = NominalLogCost.cost
    norm_num [logLoss,NominalLogCost.cost,NominalLogCost.kappa,
      NominalLogCost.theta,NominalLogCost.wealthLoss]
    ring
  have h := PhysicalCIRControl.value_eq_normalized S (1/25) clockRate clockRate_pos
    level (fun _ => 0) (3/50) logLoss logLoss_pos.le (by norm_num) 𝓕 initial
  simpa only [hc, zero_div,
    show (3/50:ℝ)/(1/25)=3/2 by norm_num] using h


/-- The literal physical control deletion loss lies in the printed strict
interval. The full and retained-pair initial labels are independently arbitrary. -/
theorem physical_deletion_bounds (initial : Fin 3) (outerInitial : Fin 2) :
    PhysicalCIRControl.value S (1/25) clockRate clockRate_pos
        CompatibleMeasureCertificate.levels (fun _ => 0) (3/50) logLoss logLoss_pos.le 𝓕 initial -
      PhysicalCIRControl.value S (1/25) clockRate clockRate_pos
        (PairBandValue.levels 1 3) (fun _ => 0) (3/50) logLoss logLoss_pos.le 𝓕 outerInitial ∈
      Ioo (169517918/1000000000000 : EReal) (2118984/12500000000 : EReal) := by
  obtain ⟨z,hz,_,hv,_⟩ := NormalizedFourThresholdControl.value_eq_and_attainment
    Shape124NominalFourData.certificate cost_mem hB hcont hnull x hx initial
  have hp := PairControl.value_eq_measure (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous hnull
    (124/45) x (by norm_num) hx (by norm_num : (0:ℝ)<3/2)
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) NominalLogCost.cost_pos outerInitial
  change CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
    (3/2) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕 outerInitial =
      (PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 3 (3/2) : EReal) at hp
  rw [physical_value_eq hB hcont hnull x hx, physical_value_eq hB hcont hnull x hx, hv, hp]
  have hg := physical_gain_difference_bounds ⟨hz.1.le,hz.2.le⟩
  change ((1/25 : ℝ) : EReal)*(_ : EReal) - ((1/25 : ℝ) : EReal)*(_ : EReal) ∈ _
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
  have he : (1/25 : ℝ)*NormalizedPairArea.gain (124/45) (3/2) 1 z -
      (1/25)*PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 3 (3/2) =
      (NormalizedPairArea.gain (124/45) (3/2) 1 z -
        PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 3 (3/2))/25 := by ring
  rw [he]
  exact ⟨EReal.coe_lt_coe_iff.mpr hg.1, EReal.coe_lt_coe_iff.mpr hg.2⟩

end ItoPort.Shape124NominalControl
