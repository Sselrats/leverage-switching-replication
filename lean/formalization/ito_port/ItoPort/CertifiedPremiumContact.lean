import ItoPort.CertifiedNNTransition
import ItoPort.TransverseContactControl
import ItoPort.ContactValueKink
import ItoPort.NominalLogCost

/-!
# Analytic inversion of the actual premium-contact residual

The global residual uses the actual optimal outer/middle pair values and
literal inverse-curve roots. A locally constructed root chart identifies
its derivative as positive duration times the actual leverage-slope gap.
Finite endpoint signs and a positive gap on a premium interval therefore
construct a unique contact. The numerical interval certificates are supplied
separately; no contact existence, derivative, or stochastic value identity
is a premise of the analytic inversion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CertifiedPremiumContact
open Switching CompatibleAreas ContactBranches Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

def gamma (F cost eta : ℝ) : ℝ := PairPremiumRegularity.lower F cost 2 3 eta
def a (F cost eta : ℝ) : ℝ := PairPremiumRegularity.lower F cost 1 3 eta
def zeta (F cost eta : ℝ) : ℝ := PairPremiumRegularity.upper F cost 2 3 eta
def b (F cost eta : ℝ) : ℝ := PairPremiumRegularity.upper F cost 1 3 eta
def u (F cost eta : ℝ) : ℝ :=
  CertifiedNNTransition.lowerAtLevel F eta 1 2 (outerGain F cost eta - auxLevel F cost eta)
def beta (F cost eta : ℝ) : ℝ :=
  CertifiedNNTransition.upperAtLevel F eta 1 2 (outerGain F cost eta - auxLevel F cost eta)

def Ordered (F cost eta : ℝ) : Prop :=
  RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
    (gamma F cost eta) (a F cost eta) (u F cost eta)
    (zeta F cost eta) (b F cost eta) (beta F cost eta)

/-- The paper's actual premium deletion residual. -/
def residual (F cost eta : ℝ) : ℝ :=
  coupling F eta (outerGain F cost eta) (auxLevel F cost eta)
    (gamma F cost eta) (a F cost eta) (beta F cost eta) - cost

def slopeGap (F cost eta : ℝ) : ℝ :=
  ContactTransition.contactSlope F (gamma F cost eta) (a F cost eta) (beta F cost eta)
    (middleSlope F cost eta - 2) - outerSlope F cost eta

def duration (F cost eta : ℝ) : ℝ :=
  ContactArea.E F (beta F cost eta) - ContactArea.E F (a F cost eta)

def remainingArea (F cost eta : ℝ) : ℝ :=
  area12 F eta (outerGain F cost eta) (auxLevel F cost eta) (u F cost eta) (beta F cost eta)

theorem duration_pos {F cost eta : ℝ} (h : Ordered F cost eta) : 0 < duration F cost eta := by
  rw [duration, ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]
  exact CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta

/-- Actual moving-root cancellation, with the root chart constructed from
strict root order rather than assumed differentiability of chosen roots. -/
theorem residual_hasDerivAt {F cost eta : ℝ} (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F cost eta) :
    HasDerivAt (residual F cost) (duration F cost eta * slopeGap F cost eta) eta := by
  obtain ⟨C⟩ := ContactRootChart.exists_chart_of_rootOrder h
  have hd := ContactTransition.actual_defect_hasDerivAt C h hc h13 h23
  let p : ℝ → ContactRootChart.Parameters := fun e => (e, outerGain F cost e, auxLevel F cost e)
  have hp : ContinuousAt p eta := continuousAt_id.prodMk
    ((outerGain_hasDerivAt h.parameter hc h13).continuousAt.prodMk
      (auxLevel_hasDerivAt h.parameter hc h23).continuousAt)
  have he : residual F cost =ᶠ[𝓝 eta] (fun e => C.Q (p e) - cost) := by
    filter_upwards [hp.tendsto.eventually C.eventually_order] with e ht
    have hγeq : gamma F cost e = C.gammaRoot (p e) := by
      apply CertifiedNNTransition.lowerAtLevel_eq_of_root ht.parameter ht.premium
        (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < (2 + 3) / 2)
        ht.gamma_pos ht.gamma_lt_peak
      have he := ht.gamma_root
      change PairArea.curve F e 2 3 (C.gammaRoot (p e)) - PairCost.meanReward e 2 =
        PairPremiumRegularity.value F cost 2 3 e - PairCost.meanReward e 2 at he
      linarith
    have haeq : a F cost e = C.aRoot (p e) :=
      CertifiedNNTransition.lowerAtLevel_eq_of_root ht.parameter ht.premium
        (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < (1 + 3) / 2)
        ht.a_pos (CompatibleBiasStrip.outer_peaks ht).1 ht.a_root
    have hβeq : beta F cost e = C.betaRoot (p e) :=
      CertifiedNNTransition.upperAtLevel_eq_of_root ht.parameter ht.premium
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)
        ht.peak_lt_beta ht.beta_root
    simp only [residual, ContactRootChart.Chart.Q, p, hγeq, haeq, hβeq]
  exact hd.congr_of_eventuallyEq he

theorem residual_strictMonoOn {F cost L H : ℝ} (hc : 0 < cost)
    (h13 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 1 3 e)
    (h23 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 2 3 e)
    (ho : ∀ e ∈ Icc L H, Ordered F cost e)
    (hgap : ∀ e ∈ Icc L H, 0 < slopeGap F cost e) :
    StrictMonoOn (residual F cost) (Icc L H) := by
  have hd e (he : e ∈ Icc L H) := residual_hasDerivAt hc (h13 e he) (h23 e he) (ho e he)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun e he => (hd e he).continuousAt.continuousWithinAt)
  intro e he
  rw [interior_Icc] at he
  have hec : e ∈ Icc L H := ⟨he.1.le, he.2.le⟩
  rw [(hd e hec).deriv]
  exact mul_pos (duration_pos (ho e hec)) (hgap e hec)

/-- Opposite finite endpoint signs produce the unique actual contact.
Continuity, differentiability, and strict monotonicity are derived. -/
theorem exists_unique_contact {F cost L H : ℝ} (hc : 0 < cost) (hLH : L < H)
    (h13 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 1 3 e)
    (h23 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 2 3 e)
    (ho : ∀ e ∈ Icc L H, Ordered F cost e)
    (hgap : ∀ e ∈ Icc L H, 0 < slopeGap F cost e)
    (hleft : residual F cost L < 0) (hright : 0 < residual F cost H) :
    ∃! e, e ∈ Ioo L H ∧ residual F cost e = 0 := by
  have hm := residual_strictMonoOn hc h13 h23 ho hgap
  have hcont : ContinuousOn (residual F cost) (Icc L H) := fun e he =>
    (residual_hasDerivAt hc (h13 e he) (h23 e he) (ho e he)).continuousAt.continuousWithinAt
  obtain ⟨e, he, hz⟩ := intermediate_value_Icc hLH.le hcont ⟨hleft.le, hright.le⟩
  have hLe : L < e := lt_of_le_of_ne he.1 (by
    intro hEq
    exact hleft.ne (by simpa only [← hEq] using hz))
  have heH : e < H := lt_of_le_of_ne he.2 (by
    intro hEq
    exact hright.ne' (by simpa only [hEq] using hz))
  refine ⟨e, ⟨⟨hLe, heH⟩, hz⟩, ?_⟩
  intro d hd
  exact hm.injOn ⟨hd.1.1.le, hd.1.2.le⟩ he (hd.2.trans hz.symm)

/-- Both actual pair-area equations follow at every active ordered point,
independently of the later contact equation. -/
theorem pair_areas {F cost eta : ℝ} (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F cost eta) :
    area13 F eta (outerGain F cost eta) (a F cost eta) (b F cost eta) = 2 * cost ∧
    area23 F eta (auxLevel F cost eta) (gamma F cost eta) (zeta F cost eta) = 2 * cost :=
  ⟨ContactBranches.area13_eq_of_outerGain h hc h13, ContactBranches.area23_eq_of_auxLevel h hc h23⟩

/-- Physical premium conversion uses the stated theta=1/25 normalization. -/
theorem physical_bracket {eta : ℝ}
    (he : eta ∈ Icc (34907951 / 25000000) (69815903 / 50000000)) :
    NominalLogCost.theta * eta ∈ Icc (558527216 / 10 ^ 10) (558527224 / 10 ^ 10) := by
  rcases he with ⟨hL, hU⟩
  constructor <;> unfold NominalLogCost.theta <;> linarith

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx

include hnull in
/-- Analytic finite certificates construct an actual two-sided control
transition at the unique contact. No zero of Phi is assumed as input. -/
theorem exists_control_transition {cost L H : ℝ} (hc : 0 < cost) (hLH : L < H)
    (h13 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 1 3 e)
    (h23 : ∀ e ∈ Icc L H, PairPremiumRegularity.Active F cost 2 3 e)
    (ho : ∀ e ∈ Icc L H, Ordered F cost e)
    (hgap : ∀ e ∈ Icc L H, 0 < slopeGap F cost e)
    (h12 : ∀ e ∈ Icc L H, remainingArea F cost e < 2 * cost)
    (hleft : residual F cost L < 0) (hright : 0 < residual F cost H) :
    ∃ eta ∈ Ioo L H, residual F cost eta = 0 ∧
      (∀ e ∈ Ioo L H, residual F cost e = 0 → e = eta) ∧
      ∃ C : Branches F cost eta (gamma F cost eta) (a F cost eta) (u F cost eta)
          (zeta F cost eta) (b F cost eta) (beta F cost eta),
        HasDerivAt C.gain
          (ContactTransition.contactSlope F (gamma F cost eta) (a F cost eta) (beta F cost eta)
            (middleSlope F cost eta - 2)) eta ∧
        (∀ᶠ e in 𝓝[<] eta, TransverseContactControl.OuterRegion S 𝓕 e cost (outerGain F cost e) hc) ∧
        (∀ᶠ e in 𝓝[>] eta, TransverseContactControl.FourRegion S 𝓕 e cost (C.gain e) hc) := by
  obtain ⟨eta, he, hu⟩ := exists_unique_contact hc hLH h13 h23 ho hgap hleft hright
  have hec : eta ∈ Icc L H := ⟨he.1.1.le, he.1.2.le⟩
  refine ⟨eta, he.1, he.2, fun e he hz => hu e ⟨he, hz⟩, ?_⟩
  apply TransverseContactControl.exists_two_sided_control hBF hBm hBc hnull F x hF hx
    (ho eta hec) hc (h13 eta hec) (h23 eta hec)
  · exact sub_eq_zero.mp he.2
  · exact h12 eta hec
  · exact sub_pos.mp (hgap eta hec)

end ActualControl
end ItoPort.CertifiedPremiumContact
