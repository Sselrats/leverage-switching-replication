import ItoPort.BranchedMirrorPolicyPath
import ItoPort.BranchedCyclePolicyReward

/-! Actual occupation/reward identification for the reflected S4 policy.
The original state is not reflected in the reward. Only the policy construction
uses reflection, and arbitrary finite-prefix integrable rate families are allowed. -/
noncomputable section
namespace ItoPort.BranchedMirrorPolicyReward
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open BranchedCyclePolicyReward
open scoped NNReal
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- The actual reflected policy has middle, selected extreme, and low-mode
holding segments; their genuine integral is exactly the branched reward. -/
theorem selected_eq_reward (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) (f : Fin 3→ℝ→ℝ)
    {ω : Ω} {R : ℝ≥0}
    (hR : CIRBranchedCycleTimes.returnTime X gamma z beta b z ω=(R:WithTop ℝ≥0))
    (hf : ∀ i, Integrable (fun t=>f i (X t ω)) (timeMeasure_T R)) :
    CIRCycleOccupation.atStop
      (fun t ω=>f (BranchedMirrorPolicyPath.process X gamma z b beta t ω) (X t ω))
      (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω =
    CIRBranchedCycleRewards.reward X gamma z beta b z (f 1) (f 2) (f 0) (f 0) (f 0) ω := by
  classical
  have hσR := CIRBranchedCycleTimes.waypoint_le_return X gamma z beta b z ω
  have hτσ := CIRBranchedCycleTimes.exit_le_waypoint X gamma beta b z ω
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hR ▸ WithTop.coe_ne_top) hσR)
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hu ▸ WithTop.coe_ne_top) hτσ)
  have hu' := hu.symm
  have hs' := hs.symm
  have hsu : s≤u := WithTop.coe_le_coe.mp (by simpa only [hs',hu'] using hτσ)
  have huR : u≤R := WithTop.coe_le_coe.mp (by simpa only [hu',hR] using hσR)
  have hp := occupation_eq_of_labels hsu huR (fun i t=>f i (X t ω))
    (fun t=>BranchedMirrorPolicyPath.process X gamma z b beta t ω)
    (BranchedCyclePolicyPath.exitLabel X gamma beta ω) 0 hf
    ((measurable_of_finite RelaxedFourThresholdPolicy.swapMode).comp
      (FourThresholdOccupationPath.process_measurable (-beta) (-b) (-z) (-gamma)
        (X := fun t ω => -X t ω) (fun _ => 1) ω))
    (fun t ht=>BranchedMirrorPolicyPath.before_exit gamma z b beta hgz hzb hzbeta hcont
      (by rw [hs']; exact WithTop.coe_lt_coe.mpr ht))
    (fun t hl hr=>BranchedMirrorPolicyPath.between_exit_waypoint gamma z b beta hgz hzb hzbeta hcont
      (by rw [hs']; exact WithTop.coe_le_coe.mpr hl)
      (by rw [hu']; exact WithTop.coe_lt_coe.mpr hr))
    (fun t hl hr=>BranchedMirrorPolicyPath.between_waypoint_return gamma z b beta hgz hzb hzbeta hcont
      (by rw [hu']; exact WithTop.coe_le_coe.mpr hl)
      (by rw [hR]; exact WithTop.coe_lt_coe.mpr hr))
  rw [atStop_of_coe _ hR]
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · simp only [CIRBranchedCycleRewards.reward,CIRBranchedCycleRewards.selectedIncrement,
      indicator_of_mem hA,indicator_of_notMem (show ω∉(CIRBranchedCycleTimes.lowerEvent X gamma beta)ᶜ from fun hn=>hn hA),add_zero]
    dsimp only [CIRBranchedCycleRewards.increment,CIRIntegrableRegenerativeMarks.mark]
    simp only [CIRCycleOccupation.atStop_eq_integral,hs',hu',hR,WithTop.untopD_coe]
    simpa only [BranchedCyclePolicyPath.exitLabel,ite_eq_left hA,CIRIntegrableRegenerativeMarks.rate] using hp
  · simp only [CIRBranchedCycleRewards.reward,CIRBranchedCycleRewards.selectedIncrement,
      indicator_of_notMem hA,indicator_of_mem (show ω∈(CIRBranchedCycleTimes.lowerEvent X gamma beta)ᶜ from hA),zero_add]
    dsimp only [CIRBranchedCycleRewards.increment,CIRIntegrableRegenerativeMarks.mark]
    simp only [CIRCycleOccupation.atStop_eq_integral,hs',hu',hR,WithTop.untopD_coe]
    simpa only [BranchedCyclePolicyPath.exitLabel,ite_eq_right hA,CIRIntegrableRegenerativeMarks.rate] using hp

end ItoPort.BranchedMirrorPolicyReward
