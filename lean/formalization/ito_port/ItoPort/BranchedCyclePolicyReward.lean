import ItoPort.BranchedCyclePolicyPath
import ItoPort.CIRBranchedCycleRewards
import ItoPort.FiniteSwitchingIto
import ItoPort.FourThresholdOccupationPath

/-! Pathwise occupation identities for the actual endpoint-branched cycle.
The rate family is only required to be integrable along the given finite
path prefix. In particular finite-contact generator representatives are
allowed; continuity of every rate is not a hidden hypothesis. -/
noncomputable section
namespace ItoPort.BranchedCyclePolicyReward
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal

private theorem integral_split {a b c : ℝ≥0} (hab : a≤b) (hbc : b≤c)
    {f : ℝ≥0→ℝ} (hf : IntegrableOn f (Ioc a c) timeMeasure) :
    (∫ t in Ioc a c, f t ∂timeMeasure) =
      (∫ t in Ioc a b, f t ∂timeMeasure)+(∫ t in Ioc b c, f t ∂timeMeasure) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Set.disjoint_left.mpr (fun _ ha hb=>(not_lt_of_ge ha.2) hb.1))
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hbc))
    (hf.mono_set (Ioc_subset_Ioc_left hab))

private theorem ae_ne (b : ℝ≥0) : ∀ᵐ t ∂timeMeasure, t≠b := by
  rw [ae_iff]
  simpa using timeMeasure_singleton b

/-- A mode's interval occupation is the difference of its genuine prefix
integrals. No continuity or stochastic formula is used. -/
theorem prefix_difference {R s u : ℝ≥0} (hsu : s≤u) (huR : u≤R)
    {f : ℝ≥0→ℝ} (hf : Integrable f (timeMeasure_T R)) :
    (∫ t, f t ∂timeMeasure_T u)-(∫ t, f t ∂timeMeasure_T s) =
      ∫ t in Ioc s u, f t ∂timeMeasure := by
  have hi : IntegrableOn f (Ioc 0 R) timeMeasure := hf
  have h := integral_split (show (0 : ℝ≥0) ≤ s from bot_le) hsu
    (hi.mono_set (Ioc_subset_Ioc_right huR))
  change (∫ t in Ioc 0 u, f t ∂timeMeasure)-(∫ t in Ioc 0 s, f t ∂timeMeasure)=_
  linarith

/-- Three genuine holding segments, allowing zero length segments and keeping
all finite-index endpoint interventions outside the Lebesgue integrals. -/
theorem occupation_eq_of_labels {R s u : ℝ≥0} (hsu : s≤u) (huR : u≤R)
    (H : Fin 3→ℝ≥0→ℝ) (q : ℝ≥0→Fin 3) (k last : Fin 3)
    (hH : ∀ i, Integrable (H i) (timeMeasure_T R)) (hq : Measurable q)
    (hfirst : ∀ t, t<s → q t=1)
    (hsecond : ∀ t, s≤t → t<u → q t=k)
    (hlast : ∀ t, u≤t → t<R → q t=last) :
    (∫ t, H (q t) t ∂timeMeasure_T R) =
      (∫ t, H 1 t ∂timeMeasure_T s)+
      ((∫ t, H k t ∂timeMeasure_T u)-(∫ t, H k t ∂timeMeasure_T s))+
      ((∫ t, H last t ∂timeMeasure_T R)-(∫ t, H last t ∂timeMeasure_T u)) := by
  have hi : IntegrableOn (fun t=>H (q t) t) (Ioc 0 R) timeMeasure :=
    FiniteSwitchingIto.selected_integrable H hH hq
  have hsplit := integral_split (show (0 : ℝ≥0) ≤ s from bot_le) (hsu.trans huR) hi
  have hsplit' := integral_split hsu huR
    (hi.mono_set (Ioc_subset_Ioc_left (show (0 : ℝ≥0) ≤ s from bot_le)))
  have hf : (∫ t in Ioc 0 s, H (q t) t ∂timeMeasure)=∫ t in Ioc 0 s, H 1 t ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_ne s)] with t ht hn
    rw [hfirst t (lt_of_le_of_ne ht.2 hn)]
  have hm : (∫ t in Ioc s u, H (q t) t ∂timeMeasure)=∫ t in Ioc s u, H k t ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_ne u)] with t ht hn
    rw [hsecond t ht.1.le (lt_of_le_of_ne ht.2 hn)]
  have hl : (∫ t in Ioc u R, H (q t) t ∂timeMeasure)=∫ t in Ioc u R, H last t ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_ne R)] with t ht hn
    rw [hlast t ht.1.le (lt_of_le_of_ne ht.2 hn)]
  rw [prefix_difference hsu huR (hH k),prefix_difference huR le_rfl (hH last)]
  change (∫ t in Ioc 0 R, H (q t) t ∂timeMeasure)=_
  rw [hsplit,hsplit',hf,hm,hl]
  exact (add_assoc _ _ _).symm

variable {Ω : Type*} {X : ℝ≥0→Ω→ℝ}

/-- Evaluation of a stopped occupation at a finite observed endpoint. -/
theorem atStop_of_coe (H : ℝ≥0→Ω→ℝ) {τ : Ω→WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (ht : τ ω=(t:WithTop ℝ≥0)) :
    CIRCycleOccupation.atStop H τ ω=∫ s, H s ω ∂timeMeasure_T t := by
  rw [CIRCycleOccupation.atStop_eq_integral,ht,WithTop.untopD_coe]

/-- Actual selected holding occupation equals the root module's branched
cycle reward for arbitrary rates integrable along this finite path prefix. -/
theorem selected_eq_reward (gamma a z beta : ℝ)
    (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) (f : Fin 3→ℝ→ℝ)
    {ω : Ω} {R : ℝ≥0}
    (hR : CIRBranchedCycleTimes.returnTime X gamma z beta z a ω=(R:WithTop ℝ≥0))
    (hf : ∀ i, Integrable (fun t=>f i (X t ω)) (timeMeasure_T R)) :
    CIRCycleOccupation.atStop
      (fun t ω=>f (FourThresholdPolicy.process X gamma a z beta (fun _=>1) t ω) (X t ω))
      (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω =
    CIRBranchedCycleRewards.reward X gamma z beta z a (f 1) (f 2) (f 0) (f 2) (f 2) ω := by
  classical
  have hσR := CIRBranchedCycleTimes.waypoint_le_return X gamma z beta z a ω
  have hτσ := CIRBranchedCycleTimes.exit_le_waypoint X gamma beta z a ω
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hR ▸ WithTop.coe_ne_top) hσR)
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hu ▸ WithTop.coe_ne_top) hτσ)
  have hu' := hu.symm
  have hs' := hs.symm
  have hsu : s≤u := WithTop.coe_le_coe.mp (by simpa only [hs',hu'] using hτσ)
  have huR : u≤R := WithTop.coe_le_coe.mp (by simpa only [hu',hR] using hσR)
  have hp := occupation_eq_of_labels hsu huR (fun i t=>f i (X t ω))
    (fun t=>FourThresholdPolicy.process X gamma a z beta (fun _=>1) t ω)
    (BranchedCyclePolicyPath.exitLabel X gamma beta ω) 2 hf
    (FourThresholdOccupationPath.process_measurable gamma a z beta (fun _=>1) ω)
    (fun t ht=>BranchedCyclePolicyPath.before_exit gamma a z beta hgz haz hzb hcont
      (by rw [hs']; exact WithTop.coe_lt_coe.mpr ht))
    (fun t hl hr=>BranchedCyclePolicyPath.between_exit_waypoint gamma a z beta hgz haz hzb hcont
      (by rw [hs']; exact WithTop.coe_le_coe.mpr hl)
      (by rw [hu']; exact WithTop.coe_lt_coe.mpr hr))
    (fun t hl hr=>BranchedCyclePolicyPath.between_waypoint_return gamma a z beta hgz haz hzb hcont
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
end ItoPort.BranchedCyclePolicyReward
