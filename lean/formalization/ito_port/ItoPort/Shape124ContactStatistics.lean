import ItoPort.Shape124ContactNumbers
import ItoPort.Shape124ContactGeometry
import ItoPort.NominalPremiumContact
import ItoPort.CIRFourThresholdCycleMeans
import ItoPort.ContactPolicyLeverage

/-!
# Certified statistics of the nominal premium contact

The eight existing rational integral certificates are reused without new
quadrature. The displayed intervals enclose the printed approximate values;
they do not assert that all eight printed decimal places are exact rounding.
-/
noncomputable section
namespace ItoPort.Shape124ContactStatistics
open Switching Set NormalizedContactSlopes Shape124ContactNumbers
open CertifiedPremiumContact
set_option backward.isDefEq.respectTransparency false

/-- Actual scale-function probability of an upper exit from the middle state. -/
def successProbability (F gamma zeta beta : ℝ) : ℝ :=
  (ContactArea.E F zeta-ContactArea.E F gamma)/(ContactArea.E F beta-ContactArea.E F gamma)

/-- Low-mode duration in the cycle starting at the direct upward switch. -/
def lowTime (F a beta : ℝ) : ℝ :=
  CycleNumerator.duration F a beta-(ContactArea.A F beta-ContactArea.A F a)

/-- High-mode duration, including each failed middle excursion's return. -/
def highTime (F gamma a zeta beta : ℝ) : ℝ :=
  ContactArea.A F zeta-ContactArea.A F a+
    (ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma)*
      (ContactArea.A F zeta-ContactArea.A F gamma)

def middleTime (F gamma a zeta beta : ℝ) : ℝ :=
  ContactArea.A F beta-ContactArea.A F a-highTime F gamma a zeta beta

theorem probability_normalized {F gamma zeta beta : ℝ} (hF : 1<F)
    (hg : 0<gamma) (hgz : gamma<zeta) (hzb : zeta<beta) :
    successProbability F gamma zeta beta=J F gamma zeta/J F gamma beta := by
  unfold successProbability
  rw [E_sub_eq hF hg (hg.trans hgz),E_sub_eq hF hg ((hg.trans hgz).trans hzb)]
  field_simp [(NormalizedPairArea.qScale_pos hF).ne', (J_pos hF hg (hgz.trans hzb)).ne']

theorem lowTime_normalized {F a beta : ℝ} (hF : 1<F) (ha : 0<a) (hab : a<beta) :
    lowTime F a beta=J F a beta/NormalizedPairArea.qScale F-A F a beta := by
  rw [lowTime,duration_eq hF ha (ha.trans hab),A_sub_eq hF ha (ha.trans hab)]

theorem highTime_normalized {F gamma a zeta beta : ℝ} (hF : 1<F)
    (hg : 0<gamma) (hga : gamma<a) (haz : a<zeta) (hzb : zeta<beta) :
    highTime F gamma a zeta beta=
      (A F gamma zeta/J F gamma zeta)*J F gamma beta-A F gamma a := by
  have ha := hg.trans hga
  have hz := ha.trans haz
  have hb := hz.trans hzb
  have haz' : ContactArea.A F zeta-ContactArea.A F a=A F gamma zeta-A F gamma a := by
    rw [←A_sub_eq hF hg hz,←A_sub_eq hF hg ha]
    ring
  have heb : ContactArea.E F beta-ContactArea.E F zeta=
      J F gamma beta/NormalizedPairArea.qScale F-J F gamma zeta/NormalizedPairArea.qScale F := by
    rw [←E_sub_eq hF hg hb,←E_sub_eq hF hg hz]
    ring
  rw [highTime,haz',heb,E_sub_eq hF hg hz,A_sub_eq hF hg hz]
  field_simp [(NormalizedPairArea.qScale_pos hF).ne',(J_pos hF hg (hga.trans haz)).ne']
  ring

theorem leverage_normalized {F gamma a zeta beta : ℝ} (hF : 1<F)
    (hg : 0<gamma) (hga : gamma<a) (haz : a<zeta) (hzb : zeta<beta) :
    FourThresholdLeverage.ellQ F gamma a zeta beta=
      1+NormalizedPairArea.qScale F*(A F a beta+highTime F gamma a zeta beta)/J F a beta := by
  have ha := hg.trans hga
  have hz := ha.trans haz
  have hb := hz.trans hzb
  have hab := haz.trans hzb
  have hA : ContactArea.A F beta+ContactArea.A F gamma-2*ContactArea.A F a=
      A F a beta-A F gamma a := by
    rw [←A_sub_eq hF ha hb,←A_sub_eq hF hg ha]
    ring
  rw [FourThresholdLeverage.ellQ,hA,bandSlope_eq hF hg (hga.trans haz),
    E_sub_eq hF hg hb,duration_eq hF ha hb,highTime_normalized hF hg hga haz hzb]
  field_simp [(NormalizedPairArea.qScale_pos hF).ne',(J_pos hF hg (hga.trans haz)).ne',
    (J_pos hF ha hab).ne']
  ring

/-- Honest outward enclosures around all six printed checks and the total cycle time. -/
structure Bounds (p total t1 t2 t3 four outer : ℝ) : Prop where
  probability : p ∈ Icc (69983310/100000000) (69983380/100000000)
  total : total ∈ Icc (55304325/10000000) (55304354/10000000)
  low : t1 ∈ Icc (29014094/10000000) (29014140/10000000)
  middle : t2 ∈ Icc (14019374/10000000) (14019411/10000000)
  high : t3 ∈ Icc (12270820/10000000) (12270840/10000000)
  four_leverage : four ∈ Icc (16972513/10000000) (16972524/10000000)
  outer_leverage : outer ∈ Icc (16592678/10000000) (16592684/10000000)

private theorem arithmetic_bounds {ta tg tz jz jg ja tab jab q : ℝ}
    (hta : ta∈Icc Tabeta.1 Tabeta.2) (htg : tg∈Icc Tga.1 Tga.2)
    (htz : tz∈Icc Tgz.1 Tgz.2) (hjz : jz∈Icc Jgz.1 Jgz.2)
    (hjg : jg∈Icc Jgbeta.1 Jgbeta.2) (hja : ja∈Icc Jabeta.1 Jabeta.2)
    (htab : tab∈Icc Tab.1 Tab.2) (hjab : jab∈Icc Jab.1 Jab.2)
    (hq : q∈Icc (366817306433788/10^14) (366817306433789/10^14)) :
    Bounds (jz/jg) (ja/q) (ja/q-ta) (ta-((tz/jz)*jg-tg)) ((tz/jz)*jg-tg)
      (1+q*(ta+((tz/jz)*jg-tg))/ja) (1+2*q*tab/jab) := by
  have hp := ratio_bounds hjz hjg (by norm_num [Jgz]) (by norm_num [Jgbeta])
  have htot := ratio_bounds (Y := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    hja hq (by norm_num [Jabeta]) (by norm_num)
  have hr := ratio_bounds htz hjz (by norm_num [Tgz]) (by norm_num [Jgz])
  have hj0 : 0≤jg := (by norm_num [Jgbeta] : (0:ℝ)≤Jgbeta.1).trans hjg.1
  have hprod := scaled_bounds (Q := Jgbeta) (X := (Tgz.1/Jgz.2,Tgz.2/Jgz.1)) hjg hr hj0
    (by norm_num [Tgz,Jgz])
  have hhigh : (tz/jz)*jg-tg∈Icc (12270820/10000000) (12270840/10000000) := by
    have hl := sub_le_sub hprod.1 htg.2
    have hu := sub_le_sub hprod.2 htg.1
    rw [mul_comm jg (tz/jz)] at hl hu
    exact ⟨(by norm_num [Tga,Tgz,Jgz,Jgbeta] : (12270820/10000000:ℝ)≤
      Jgbeta.1*(Tgz.1/Jgz.2)-Tga.2).trans hl,
      hu.trans (by norm_num [Tga,Tgz,Jgz,Jgbeta])⟩
  have hn : ta+((tz/jz)*jg-tg)∈Icc (Tabeta.1+12270820/10000000) (Tabeta.2+12270840/10000000) :=
    ⟨add_le_add hta.1 hhigh.1,add_le_add hta.2 hhigh.2⟩
  have hnratio := ratio_bounds (X := (Tabeta.1+12270820/10000000,Tabeta.2+12270840/10000000))
    hn hja (by norm_num [Tabeta]) (by norm_num [Jabeta])
  have hq0 : 0≤q := (by norm_num : (0:ℝ)≤366817306433788/10^14).trans hq.1
  have hfour := scaled_bounds (Q := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    (X := ((Tabeta.1+12270820/10000000)/Jabeta.2,(Tabeta.2+12270840/10000000)/Jabeta.1))
    hq hnratio hq0 (by norm_num [Tabeta,Jabeta])
  have houtR := ratio_bounds htab hjab (by norm_num [Tab]) (by norm_num [Jab])
  have hout := scaled_bounds (Q := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    (X := (Tab.1/Jab.2,Tab.2/Jab.1)) hq houtR hq0 (by norm_num [Tab,Jab])
  constructor
  · exact ⟨(by norm_num [Jgz,Jgbeta] : (69983310/100000000:ℝ)≤Jgz.1/Jgbeta.2).trans hp.1,
      hp.2.trans (by norm_num [Jgz,Jgbeta])⟩
  · exact ⟨(by norm_num [Jabeta] : (55304325/10000000:ℝ)≤Jabeta.1/(366817306433789/10^14)).trans htot.1,
      htot.2.trans (by norm_num [Jabeta])⟩
  · exact ⟨(by norm_num [Jabeta,Tabeta] : (29014094/10000000:ℝ)≤
      Jabeta.1/(366817306433789/10^14)-Tabeta.2).trans (sub_le_sub htot.1 hta.2),
      (sub_le_sub htot.2 hta.1).trans (by norm_num [Jabeta,Tabeta])⟩
  · exact ⟨(by norm_num [Tabeta] : (14019374/10000000:ℝ)≤Tabeta.1-12270840/10000000).trans
      (sub_le_sub hta.1 hhigh.2),
      (sub_le_sub hta.2 hhigh.1).trans (by norm_num [Tabeta])⟩
  · exact hhigh
  · simp only [←mul_div_assoc] at hfour
    constructor
    · have hh := hfour.1
      norm_num [Tabeta,Jabeta] at hh ⊢
      linarith
    · have hh := hfour.2
      norm_num [Tabeta,Jabeta] at hh ⊢
      linarith
  · simp only [←mul_div_assoc] at hout
    rw [show 2*q*tab/jab=2*(q*tab/jab) by ring]
    constructor
    · have hh := hout.1
      norm_num [Tab,Jab] at hh ⊢
      nlinarith
    · have hh := hout.2
      norm_num [Tab,Jab] at hh ⊢
      nlinarith

local notation "F" => (124/45:ℝ)
local notation "c" => NominalLogCost.cost

/-- Every actual parameter tuple in the certified premium tube satisfies the
printed-statistic enclosures; no approximate root is substituted for a root. -/
theorem tube_statistics {eta : ℝ}
    (heta : eta∈Icc (34907951/25000000) (69815903/50000000)) :
    Bounds (successProbability F (gamma F c eta) (zeta F c eta) (beta F c eta))
      (CycleNumerator.duration F (a F c eta) (beta F c eta))
      (lowTime F (a F c eta) (beta F c eta))
      (middleTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (highTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (FourThresholdLeverage.ellQ F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (ContactBranches.outerSlope F c eta) := by
  have hb := Shape124ContactGeometry.whole_boxed heta
  have h := hb.ordered
  have he := arithmetic_bounds (Tabeta_bounds hb.a_mem hb.beta_mem) (Tga_bounds hb.gamma_mem hb.a_mem)
    (Tgz_bounds hb.gamma_mem hb.zeta_mem) (Jgz_bounds hb.gamma_mem hb.zeta_mem)
    (Jgbeta_bounds hb.gamma_mem hb.beta_mem) (Jabeta_bounds hb.a_mem hb.beta_mem)
    (Tab_bounds hb.a_mem hb.b_mem) (Jab_bounds hb.a_mem hb.b_mem)
    RationalGammaNormalization.normalization_124_45_bounds
  rw [probability_normalized h.parameter h.gamma_pos h.gamma_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta),
    duration_eq h.parameter h.a_pos h.beta_pos,
    lowTime_normalized h.parameter h.a_pos h.a_lt_beta,
    middleTime,A_sub_eq h.parameter h.a_pos h.beta_pos,
    leverage_normalized h.parameter h.gamma_pos h.gamma_lt_a (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta),
    highTime_normalized h.parameter h.gamma_pos h.gamma_lt_a (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta),
    outerSlope_eq h]
  exact he

/-- The same intervals at the unique actual contact, rather than a rounded
premium or a numerical root approximation. -/
theorem contact_statistics :
    Bounds (successProbability NominalPremiumContact.shape
      (gamma NominalPremiumContact.shape c NominalPremiumContact.premium)
      (zeta NominalPremiumContact.shape c NominalPremiumContact.premium)
      (beta NominalPremiumContact.shape c NominalPremiumContact.premium))
      (CycleNumerator.duration NominalPremiumContact.shape
        (a NominalPremiumContact.shape c NominalPremiumContact.premium)
        (beta NominalPremiumContact.shape c NominalPremiumContact.premium))
      (lowTime NominalPremiumContact.shape (a NominalPremiumContact.shape c NominalPremiumContact.premium)
        (beta NominalPremiumContact.shape c NominalPremiumContact.premium))
      (middleTime NominalPremiumContact.shape (gamma NominalPremiumContact.shape c NominalPremiumContact.premium)
        (a NominalPremiumContact.shape c NominalPremiumContact.premium)
        (zeta NominalPremiumContact.shape c NominalPremiumContact.premium)
        (beta NominalPremiumContact.shape c NominalPremiumContact.premium))
      (highTime NominalPremiumContact.shape (gamma NominalPremiumContact.shape c NominalPremiumContact.premium)
        (a NominalPremiumContact.shape c NominalPremiumContact.premium)
        (zeta NominalPremiumContact.shape c NominalPremiumContact.premium)
        (beta NominalPremiumContact.shape c NominalPremiumContact.premium))
      NominalPremiumContact.contactLeverage NominalPremiumContact.outerLeverage :=
  tube_statistics NominalPremiumContact.premium_bounds


section Actual
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
local notation "Fc" => NominalPremiumContact.shape
local notation "etaC" => NominalPremiumContact.premium
local notation "hFc" => NominalPremiumContact.shape_gt_one
local notation "gammaC" => gamma Fc c etaC
local notation "aC" => a Fc c etaC
local notation "zetaC" => zeta Fc c etaC
local notation "betaC" => beta Fc c etaC
local notation "haC" => CompatibleAreas.RootOrder.a_pos NominalPremiumContact.ordered
local notation "hzC" => CompatibleAreas.RootOrder.zeta_pos NominalPremiumContact.ordered

/-- All actual cycle occupations are integrable, and their genuine expectations
and actual exit probability obey the stated numerical enclosures. -/
theorem actual_cycle_statistics :
    Integrable (CIRFourThresholdCycleMeans.duration hBF hcont hnull Fc aC hFc haC betaC) μ ∧
    (∀ k : Fin 3, Integrable (CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull
      Fc aC hFc haC betaC gammaC zetaC k) μ) ∧
    Bounds (μ.real {ω | ActualCIRHittingMean.firstHit hBF hcont hnull Fc zetaC hFc hzC betaC ω <
      ActualCIRHittingMean.firstHit hBF hcont hnull Fc zetaC hFc hzC gammaC ω})
      (∫ ω, CIRFourThresholdCycleMeans.duration hBF hcont hnull Fc aC hFc haC betaC ω ∂μ)
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 0 ω ∂μ)
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 1 ω ∂μ)
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 2 ω ∂μ)
      NominalPremiumContact.contactLeverage NominalPremiumContact.outerLeverage := by
  have h := NominalPremiumContact.ordered
  have haz := h.a_lt_u.trans h.u_lt_zeta
  have hzb := h.zeta_lt_b.trans h.b_lt_beta
  refine ⟨CIRFourThresholdCycleMeans.duration_integrable hBF hcont hnull Fc aC hFc haC betaC h.a_lt_beta,
    fun k => CIRFourThresholdCycleMeans.modeOccupation_integrable hBF hcont hnull
      Fc aC hFc haC betaC gammaC zetaC h.gamma_lt_a haz hzb k,?_⟩
  have hp := CIRTwoSidedExit.firstHit_probability hBF hcont hnull Fc zetaC hFc hzC
    h.gamma_pos h.gamma_lt_zeta hzb
  have hJ := CIRFourThresholdCycleMeans.mean_duration hBF hcont hnull Fc aC hFc haC betaC h.a_lt_beta
  rw [ContactArea.E_sub_eq_duration hFc haC h.beta_pos] at hJ
  have h1 := CIRFourThresholdCycleMeans.mean_low_mode_explicit hBF hcont hnull
    Fc aC hFc haC betaC gammaC zetaC h.gamma_lt_a haz hzb
  rw [ContactArea.E_sub_eq_duration hFc haC h.beta_pos] at h1
  change (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 0 ω ∂μ)=
    lowTime Fc aC betaC at h1
  have h3 := CIRFourThresholdCycleMeans.mean_high_mode hBF hcont hnull
    Fc aC hFc haC betaC gammaC zetaC h.gamma_pos h.gamma_lt_a haz hzb
  change (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 2 ω ∂μ)=
    highTime Fc gammaC aC zetaC betaC at h3
  have h2 := CIRFourThresholdCycleMeans.mean_middle_mode hBF hcont hnull
    Fc aC hFc haC betaC gammaC zetaC h.gamma_pos h.gamma_lt_a haz hzb
  have h2' : (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull
      Fc aC hFc haC betaC gammaC zetaC 1 ω ∂μ)=middleTime Fc gammaC aC zetaC betaC := by
    rw [h2]
    unfold middleTime highTime
    ring
  rw [hp,hJ,h1,h2',h3]
  exact contact_statistics

/-- The two enclosed mean leverages are actual exposure limits of two
optimizing policies on the supplied Brownian basis and prescribed initial mode. -/
theorem actual_optimizers_with_leverages (x : ℝ) (hx : 0<x) (initial : Fin 3) :
    let S := ActualCIRControl.solution hBF hcont hnull Fc x hFc hx
    ∃ p q : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      TransverseContactControl.Performance S etaC c (ContactBranches.outerGain Fc c etaC)
        NominalLogCost.cost_pos p ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure p CompatibleMeasureCertificate.levels t.toNNReal/t)
        atTop (𝓝 NominalPremiumContact.contactLeverage) ∧
      TransverseContactControl.Performance S etaC c (ContactBranches.outerGain Fc c etaC)
        NominalLogCost.cost_pos q ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure q CompatibleMeasureCertificate.levels t.toNNReal/t)
        atTop (𝓝 NominalPremiumContact.outerLeverage) ∧
      NominalPremiumContact.contactLeverage∈Icc (16972513/10000000) (16972524/10000000) ∧
      NominalPremiumContact.outerLeverage∈Icc (16592678/10000000) (16592684/10000000) := by
  obtain ⟨_,p,q,hp,hpl,hq,hql,_⟩ := ContactPolicyLeverage.exists_two_optimizers_with_leverage_ae_driver
    (hBF := hBF) (hnull := hnull) («F» := Fc) (x := x) (hF := hFc) (hx := hx)
    hcont NominalPremiumContact.ordered NominalLogCost.cost_pos NominalPremiumContact.active13
    NominalPremiumContact.active23 NominalPremiumContact.coupling_eq NominalPremiumContact.remaining_area_lt initial
  refine ⟨p,q,hp,?_,hq,hql,contact_statistics.four_leverage,contact_statistics.outer_leverage⟩
  simpa only [NominalPremiumContact.contactLeverage,
    TransverseContactRegret.contactSlope_eq_ellQ NominalPremiumContact.ordered
      NominalLogCost.cost_pos NominalPremiumContact.active23] using hpl

end Actual

end ItoPort.Shape124ContactStatistics
