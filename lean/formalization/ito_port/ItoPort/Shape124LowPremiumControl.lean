import ItoPort.Shape124LowPremiumCertificate
import ItoPort.ShiftedCompatibleUpper
import ItoPort.Shape124NominalControl

/-!
# Zero actual deletion loss at physical premium 0.038

The finite certificate uses gamma=3/50 as a supersolution contact. It is
not identified with the canonical least-middle contact. Its shifted span
proves equality of the actual full and outer-pair control values, including
an attaining outer-only policy from every prescribed initial label.
-/
noncomputable section
namespace ItoPort.Shape124LowPremiumControl
open Switching Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hB hcont hnull (124/45) x (by norm_num) hx

theorem outer_region : TransverseContactControl.OuterRegion S 𝓕 (19/20)
    NominalLogCost.cost Shape124LowPremiumCertificate.gain NominalLogCost.cost_pos := by
  obtain ⟨h,h13,hQlo,hQhi,h12,h23⟩ := Shape124LowPremiumCertificate.certified
  exact ShiftedCompatibleUpper.outer_region_ae_driver hB hcont hnull x hx h
    NominalLogCost.cost_pos h13 hQlo hQhi (by linarith) (by linarith)

/-- The two actual control suprema agree for independently prescribed initial
labels; the common value is the actual optimal outer-pair value. -/
theorem value_eq_outer (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
        (19/20) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕 initial =
      CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
        (19/20) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕 outerInitial := by
  rw [(outer_region hB hcont hnull x hx).1 initial,
    (outer_region hB hcont hnull x hx).2.1 outerInitial]

theorem attained_outer_only (initial : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      TransverseContactControl.Performance S (19/20) NominalLogCost.cost
        Shape124LowPremiumCertificate.gain NominalLogCost.cost_pos p ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, p.process t ω ≠ 1) :=
  (outer_region hB hcont hnull x hx).2.2 initial

private theorem physical_value_eq {Label : Type*} [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] [DecidableEq Label] (level : Label → ℝ) (initial : Label) :
    PhysicalCIRControl.value S (1/25) Shape124NominalControl.clockRate
      Shape124NominalControl.clockRate_pos level (fun _ => 0) (19/500)
      Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le 𝓕 initial =
      ((1/25 : ℝ) : EReal)*CIRSwitchingControl.value S level (fun _ => 0)
        (19/20) NominalLogCost.cost NominalLogCost.cost_pos.le 𝓕 initial := by
  have hc : (Shape124NominalControl.clockRate:ℝ)*Shape124NominalControl.logLoss/(1/25) =
      NominalLogCost.cost := by
    change (31/10:ℝ)*Shape124NominalControl.logLoss/(1/25) = NominalLogCost.cost
    norm_num [Shape124NominalControl.logLoss,NominalLogCost.cost,NominalLogCost.kappa,
      NominalLogCost.theta,NominalLogCost.wealthLoss]
    ring
  have h := PhysicalCIRControl.value_eq_normalized S (1/25) Shape124NominalControl.clockRate
    Shape124NominalControl.clockRate_pos level (fun _ => 0) (19/500)
    Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le (by norm_num) 𝓕 initial
  simpa only [hc,zero_div,show (19/500:ℝ)/(1/25)=19/20 by norm_num] using h

/-- Literal physical deletion loss is zero at the exact 18 bp logarithmic
switching cost and b=0.038, for all initial labels and positive initial states. -/
theorem physical_deletion_eq_zero (initial : Fin 3) (outerInitial : Fin 2) :
    PhysicalCIRControl.value S (1/25) Shape124NominalControl.clockRate
        Shape124NominalControl.clockRate_pos CompatibleMeasureCertificate.levels (fun _ => 0)
        (19/500) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le 𝓕 initial -
      PhysicalCIRControl.value S (1/25) Shape124NominalControl.clockRate
        Shape124NominalControl.clockRate_pos (PairBandValue.levels 1 3) (fun _ => 0)
        (19/500) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le 𝓕 outerInitial = 0 := by
  rw [physical_value_eq hB hcont hnull x hx,physical_value_eq hB hcont hnull x hx,
    (outer_region hB hcont hnull x hx).1 initial,
    (outer_region hB hcont hnull x hx).2.1 outerInitial,
    ← EReal.coe_mul,← EReal.coe_sub,sub_self,EReal.coe_zero]

end ItoPort.Shape124LowPremiumControl
