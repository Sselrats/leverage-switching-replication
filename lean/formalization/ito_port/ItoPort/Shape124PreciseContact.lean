import ItoPort.Shape124PreciseContactNumbers
import ItoPort.Shape124PreciseContactGeometry
import ItoPort.Shape124ContactStatistics

/-! Refined actual-contact location and printed eight-place statistics.
All numerical input is discharged by finite rational kernel certificates.
The actual contact is the same frozen choice in NominalPremiumContact. -/
noncomputable section
namespace ItoPort.Shape124PreciseContact
open Switching Set Shape124PreciseContactBoxes Shape124PreciseContactGeometry
open Shape124PreciseContactNumbers CertifiedPremiumContact NormalizedCouplingBounds
open NormalizedContactSlopes Shape124ContactStatistics
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "F" => (124/45:ℝ)
local notation "c" => NominalLogCost.cost
def lowerPremium : ℝ := (174539755843/125000000000)
def upperPremium : ℝ := (349079511691/250000000000)

private theorem aux_eq (eta : ℝ) : ContactBranches.auxLevel F c eta =
    NormalizedPairArea.qScale F * NormalizedPairCertificate.value F c eta 2 3 := by
  unfold ContactBranches.auxLevel
  rw [NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45) c eta 2 3]
  unfold NormalizedPairArea.gain
  ring

theorem left_residual_neg : residual F c lowerPremium < 0 := by
  have he : (174539755843/125000000000:ℝ)∈Icc (174539755843/125000000000) (174539755843/125000000000) := ⟨le_rfl,le_rfl⟩
  have h13 := Shape124PreciseContactPairs.left13 (174539755843/125000000000) he c Shape124ContactGeometry.cost_mem
  have h23 := Shape124PreciseContactPairs.left23 (174539755843/125000000000) he c Shape124ContactGeometry.cost_mem
  have hb := left_boxed he
  have hz : NormalizedPairCertificate.value F c (174539755843/125000000000) 1 3 -
      NormalizedPairCertificate.value F c (174539755843/125000000000) 2 3∈Icc leftZ12.1 leftZ12.2 := by
    change _∈Icc (66737535380367/1250000000000000) (10678005660859/200000000000000)
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hw : NormalizedPairCertificate.value F c (174539755843/125000000000) 2 3∈Icc leftZ23.1 leftZ23.2 := h23.2.1
  have h := coupling_bounds (by norm_num : (1:ℝ)<124/45) (174539755843/125000000000) 40
    leftZ12 leftZ23 left_gamma left_a left_beta hz hw hb.gamma_mem hb.a_mem hb.beta_mem
    (by norm_num [leftZ12]) (by norm_num [leftZ23])
    (by change (517902959437377181/2500000000000000000)≤(125192268101650783/312500000000000000); norm_num)
    (by change (1001538144813214283/2500000000000000000)≤(14596213051998732469/10000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(2919242610399783311/2000000000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel,←NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45) c (174539755843/125000000000) 1 3,←aux_eq] at h
  change CompatibleAreas.coupling F (174539755843/125000000000) (ContactBranches.outerGain F c (174539755843/125000000000))
    (ContactBranches.auxLevel F c (174539755843/125000000000)) (gamma F c (174539755843/125000000000)) (a F c (174539755843/125000000000)) (beta F c (174539755843/125000000000))∈_ at h
  change CompatibleAreas.coupling F (174539755843/125000000000) (ContactBranches.outerGain F c (174539755843/125000000000)) (ContactBranches.auxLevel F c (174539755843/125000000000)) (gamma F c (174539755843/125000000000)) (a F c (174539755843/125000000000)) (beta F c (174539755843/125000000000)) - c < 0
  exact sub_neg.mpr ((h.2.trans_lt left_coupling_lt).trans_le Shape124ContactGeometry.cost_mem.1)

theorem right_residual_pos : 0 < residual F c upperPremium := by
  have he : (349079511691/250000000000:ℝ)∈Icc (349079511691/250000000000) (349079511691/250000000000) := ⟨le_rfl,le_rfl⟩
  have h13 := Shape124PreciseContactPairs.right13 (349079511691/250000000000) he c Shape124ContactGeometry.cost_mem
  have h23 := Shape124PreciseContactPairs.right23 (349079511691/250000000000) he c Shape124ContactGeometry.cost_mem
  have hb := right_boxed he
  have hz : NormalizedPairCertificate.value F c (349079511691/250000000000) 1 3 -
      NormalizedPairCertificate.value F c (349079511691/250000000000) 2 3∈Icc rightZ12.1 rightZ12.2 := by
    change _∈Icc (53390028307013/1000000000000000) (8342191922971/156250000000000)
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hw : NormalizedPairCertificate.value F c (349079511691/250000000000) 2 3∈Icc rightZ23.1 rightZ23.2 := h23.2.1
  have h := coupling_bounds (by norm_num : (1:ℝ)<124/45) (349079511691/250000000000) 40
    rightZ12 rightZ23 right_gamma right_a right_beta hz hw hb.gamma_mem hb.a_mem hb.beta_mem
    (by norm_num [rightZ12]) (by norm_num [rightZ23])
    (by change (414322367566182009/2000000000000000000)≤(4006152579350200041/10000000000000000000); norm_num)
    (by change (1001538144837558029/2500000000000000000)≤(7298106526109737583/5000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(3649053263054914813/2500000000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel,←NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45) c (349079511691/250000000000) 1 3,←aux_eq] at h
  change CompatibleAreas.coupling F (349079511691/250000000000) (ContactBranches.outerGain F c (349079511691/250000000000))
    (ContactBranches.auxLevel F c (349079511691/250000000000)) (gamma F c (349079511691/250000000000)) (a F c (349079511691/250000000000)) (beta F c (349079511691/250000000000))∈_ at h
  change 0 < CompatibleAreas.coupling F (349079511691/250000000000) (ContactBranches.outerGain F c (349079511691/250000000000)) (ContactBranches.auxLevel F c (349079511691/250000000000)) (gamma F c (349079511691/250000000000)) (a F c (349079511691/250000000000)) (beta F c (349079511691/250000000000)) - c
  exact sub_pos.mpr (Shape124ContactGeometry.cost_mem.2.trans_lt (right_coupling_gt.trans_le h.1))

theorem to_wide {eta : ℝ} (he : eta∈Icc lowerPremium upperPremium) :
    eta∈Icc NominalPremiumContact.lowerPremium NominalPremiumContact.upperPremium := by
  exact ⟨(by norm_num [lowerPremium,NominalPremiumContact.lowerPremium] :
    NominalPremiumContact.lowerPremium≤lowerPremium).trans he.1,
    he.2.trans (by norm_num [upperPremium,NominalPremiumContact.upperPremium])⟩

/-- The refined bracket contains the same unique actual contact. -/
theorem premium_mem : NominalPremiumContact.premium∈Ioo lowerPremium upperPremium := by
  obtain ⟨eta,⟨he,hzero⟩,_⟩ := CertifiedPremiumContact.exists_unique_contact NominalLogCost.cost_pos
    (by norm_num [lowerPremium,upperPremium] : lowerPremium<upperPremium)
    (fun _ he => (whole_boxed he).active13) (fun _ he => (whole_boxed he).active23)
    (fun _ he => (whole_boxed he).ordered)
    (fun eta he => (by norm_num : (0:ℝ)<37978/1000000).trans
      (Shape124ContactNumerics.slope_gap_bounds (to_wide he)).1)
    left_residual_neg right_residual_pos
  have hw : eta∈Ioo NominalPremiumContact.lowerPremium NominalPremiumContact.upperPremium :=
    ⟨(by norm_num [lowerPremium,NominalPremiumContact.lowerPremium] :
      NominalPremiumContact.lowerPremium<lowerPremium).trans he.1,
      he.2.trans (by norm_num [upperPremium,NominalPremiumContact.upperPremium])⟩
  have heq := NominalPremiumContact.eq_premium_of_contact hw hzero
  simpa only [heq] using he
/-- An open half-unit cell for rounding to eight places after the decimal point. -/
def Rounded8 (x displayed : ℝ) : Prop :=
  x∈Ioo (displayed-1/(2*10^8)) (displayed+1/(2*10^8))

/-- Every printed cycle statistic lies in its actual eight-place rounding cell. -/
structure Rounding (p t1 t2 t3 four outer : ℝ) : Prop where
  probability : Rounded8 p (69983348/10^8)
  low : Rounded8 t1 (290141201/10^8)
  middle : Rounded8 t2 (140193944/10^8)
  high : Rounded8 t3 (122708306/10^8)
  four_leverage : Rounded8 four (169725183/10^8)
  outer_leverage : Rounded8 outer (165926812/10^8)
  difference : Rounded8 (four-outer) (3798371/10^8)

private theorem rounded_of_bounds {x l u r : ℝ} (hx : x∈Icc l u)
    (hl : r-1/(2*10^8)<l) (hu : u<r+1/(2*10^8)) : Rounded8 x r :=
  ⟨hl.trans_le hx.1,hx.2.trans_lt hu⟩

private theorem arithmetic_rounding {ta tg tz jz jg ja tab jab q : ℝ}
    (hta : ta∈Icc Tabeta.1 Tabeta.2) (htg : tg∈Icc Tga.1 Tga.2)
    (htz : tz∈Icc Tgz.1 Tgz.2) (hjz : jz∈Icc Jgz.1 Jgz.2)
    (hjg : jg∈Icc Jgbeta.1 Jgbeta.2) (hja : ja∈Icc Jabeta.1 Jabeta.2)
    (htab : tab∈Icc Tab.1 Tab.2) (hjab : jab∈Icc Jab.1 Jab.2)
    (hq : q∈Icc (366817306433788/10^14) (366817306433789/10^14)) :
    Rounding (jz/jg) (ja/q-ta) (ta-((tz/jz)*jg-tg)) ((tz/jz)*jg-tg)
      (1+q*(ta+((tz/jz)*jg-tg))/ja) (1+2*q*tab/jab) := by
  have hp := ratio_bounds hjz hjg (by norm_num [Jgz]) (by norm_num [Jgbeta])
  have htot := ratio_bounds (Y := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    hja hq (by norm_num [Jabeta]) (by norm_num)
  have hr := ratio_bounds htz hjz (by norm_num [Tgz]) (by norm_num [Jgz])
  have hj0 : 0≤jg := (by norm_num [Jgbeta] : (0:ℝ)≤Jgbeta.1).trans hjg.1
  have hprod := scaled_bounds (Q := Jgbeta) (X := (Tgz.1/Jgz.2,Tgz.2/Jgz.1)) hjg hr hj0
    (by norm_num [Tgz,Jgz])
  have hhigh : (tz/jz)*jg-tg∈Icc (1227083059506/10^12) (1227083061463/10^12) := by
    have hl := sub_le_sub hprod.1 htg.2
    have hu := sub_le_sub hprod.2 htg.1
    rw [mul_comm jg (tz/jz)] at hl hu
    exact ⟨(by norm_num [Tga,Tgz,Jgz,Jgbeta] : (1227083059506/10^12:ℝ)≤
      Jgbeta.1*(Tgz.1/Jgz.2)-Tga.2).trans hl,
      hu.trans (by norm_num [Tga,Tgz,Jgz,Jgbeta])⟩
  have hlow : ja/q-ta∈Icc (Jabeta.1/(366817306433789/10^14)-Tabeta.2)
      (Jabeta.2/(366817306433788/10^14)-Tabeta.1) :=
    ⟨sub_le_sub htot.1 hta.2,sub_le_sub htot.2 hta.1⟩
  have hmid : ta-((tz/jz)*jg-tg)∈Icc (Tabeta.1-1227083061463/10^12)
      (Tabeta.2-1227083059506/10^12) := ⟨sub_le_sub hta.1 hhigh.2,sub_le_sub hta.2 hhigh.1⟩
  have hn : ta+((tz/jz)*jg-tg)∈Icc (Tabeta.1+1227083059506/10^12) (Tabeta.2+1227083061463/10^12) :=
    ⟨add_le_add hta.1 hhigh.1,add_le_add hta.2 hhigh.2⟩
  have hnratio := ratio_bounds (X := (Tabeta.1+1227083059506/10^12,Tabeta.2+1227083061463/10^12))
    hn hja (by norm_num [Tabeta]) (by norm_num [Jabeta])
  have hq0 : 0≤q := (by norm_num : (0:ℝ)≤366817306433788/10^14).trans hq.1
  have hfour := scaled_bounds (Q := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    (X := ((Tabeta.1+1227083059506/10^12)/Jabeta.2,(Tabeta.2+1227083061463/10^12)/Jabeta.1))
    hq hnratio hq0 (by norm_num [Tabeta,Jabeta])
  have hfour' : 1+q*(ta+((tz/jz)*jg-tg))/ja∈Icc
      (1+(366817306433788/10^14)*((Tabeta.1+1227083059506/10^12)/Jabeta.2))
      (1+(366817306433789/10^14)*((Tabeta.2+1227083061463/10^12)/Jabeta.1)) := by
    simpa only [mem_Icc,mul_div_assoc,add_comm] using And.intro
      (add_le_add_left hfour.1 1) (add_le_add_left hfour.2 1)
  have houtR := ratio_bounds htab hjab (by norm_num [Tab]) (by norm_num [Jab])
  have hout := scaled_bounds (Q := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    (X := (Tab.1/Jab.2,Tab.2/Jab.1)) hq houtR hq0 (by norm_num [Tab,Jab])
  have hout' : 1+2*q*tab/jab∈Icc
      (1+2*((366817306433788/10^14)*(Tab.1/Jab.2)))
      (1+2*((366817306433789/10^14)*(Tab.2/Jab.1))) := by
    simpa only [mem_Icc,mul_div_assoc,mul_assoc,add_comm] using And.intro
      (add_le_add_left (mul_le_mul_of_nonneg_left hout.1 (by norm_num : (0:ℝ)≤2)) 1)
      (add_le_add_left (mul_le_mul_of_nonneg_left hout.2 (by norm_num : (0:ℝ)≤2)) 1)
  have hgap : (1+q*(ta+((tz/jz)*jg-tg))/ja)-(1+2*q*tab/jab)∈Icc
      ((1+(366817306433788/10^14)*((Tabeta.1+1227083059506/10^12)/Jabeta.2))-
        (1+2*((366817306433789/10^14)*(Tab.2/Jab.1))))
      ((1+(366817306433789/10^14)*((Tabeta.2+1227083061463/10^12)/Jabeta.1))-
        (1+2*((366817306433788/10^14)*(Tab.1/Jab.2)))) :=
    ⟨sub_le_sub hfour'.1 hout'.2,sub_le_sub hfour'.2 hout'.1⟩
  exact ⟨rounded_of_bounds hp (by norm_num [Jgz,Jgbeta]) (by norm_num [Jgz,Jgbeta]),
    rounded_of_bounds hlow (by norm_num [Jabeta,Tabeta]) (by norm_num [Jabeta,Tabeta]),
    rounded_of_bounds hmid (by norm_num [Tabeta]) (by norm_num [Tabeta]),
    rounded_of_bounds hhigh (by norm_num) (by norm_num),
    rounded_of_bounds hfour' (by norm_num [Tabeta,Jabeta]) (by norm_num [Tabeta,Jabeta]),
    rounded_of_bounds hout' (by norm_num [Tab,Jab]) (by norm_num [Tab,Jab]),
    rounded_of_bounds hgap (by norm_num [Tabeta,Jabeta,Tab,Jab]) (by norm_num [Tabeta,Jabeta,Tab,Jab])⟩

/-- Actual root-dependent formulas throughout the refined contact tube. -/
theorem tube_rounding {eta : ℝ} (heta : eta∈Icc lowerPremium upperPremium) :
    Rounding (successProbability F (gamma F c eta) (zeta F c eta) (beta F c eta))
      (lowTime F (a F c eta) (beta F c eta))
      (middleTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (highTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (FourThresholdLeverage.ellQ F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (ContactBranches.outerSlope F c eta) := by
  have hb := whole_boxed heta
  have h := hb.ordered
  have he := arithmetic_rounding (Tabeta_bounds hb.a_mem hb.beta_mem) (Tga_bounds hb.gamma_mem hb.a_mem)
    (Tgz_bounds hb.gamma_mem hb.zeta_mem) (Jgz_bounds hb.gamma_mem hb.zeta_mem)
    (Jgbeta_bounds hb.gamma_mem hb.beta_mem) (Jabeta_bounds hb.a_mem hb.beta_mem)
    (Tab_bounds hb.a_mem hb.b_mem) (Jab_bounds hb.a_mem hb.b_mem)
    RationalGammaNormalization.normalization_124_45_bounds
  rw [probability_normalized h.parameter h.gamma_pos h.gamma_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta),
    lowTime_normalized h.parameter h.a_pos h.a_lt_beta,
    middleTime,A_sub_eq h.parameter h.a_pos h.beta_pos,
    leverage_normalized h.parameter h.gamma_pos h.gamma_lt_a (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta),
    highTime_normalized h.parameter h.gamma_pos h.gamma_lt_a (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta),
    outerSlope_eq h]
  exact he

local notation "etaC" => NominalPremiumContact.premium

/-- All printed decimals, including both eight-place mean leverages, are
certified at the actual unique contact, not just at the displayed point. -/
theorem contact_rounding :
    Rounding (successProbability F (gamma F c etaC) (zeta F c etaC) (beta F c etaC))
      (lowTime F (a F c etaC) (beta F c etaC))
      (middleTime F (gamma F c etaC) (a F c etaC) (zeta F c etaC) (beta F c etaC))
      (highTime F (gamma F c etaC) (a F c etaC) (zeta F c etaC) (beta F c etaC))
      NominalPremiumContact.contactLeverage NominalPremiumContact.outerLeverage :=
  tube_rounding ⟨premium_mem.1.le,premium_mem.2.le⟩

/-- The exact rational point printed for numerical evaluation also lies in
that tube and gives the same displayed decimals. -/
theorem printed_point_rounding :
    let eta : ℝ := 698159023377/500000000000
    Rounding (successProbability F (gamma F c eta) (zeta F c eta) (beta F c eta))
      (lowTime F (a F c eta) (beta F c eta))
      (middleTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (highTime F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (FourThresholdLeverage.ellQ F (gamma F c eta) (a F c eta) (zeta F c eta) (beta F c eta))
      (ContactBranches.outerSlope F c eta) :=
  tube_rounding (by norm_num [lowerPremium,upperPremium])

section Actual
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
local notation "Fc" => NominalPremiumContact.shape
local notation "hFc" => NominalPremiumContact.shape_gt_one
local notation "gammaC" => gamma Fc c etaC
local notation "aC" => a Fc c etaC
local notation "zetaC" => zeta Fc c etaC
local notation "betaC" => beta Fc c etaC
local notation "haC" => CompatibleAreas.RootOrder.a_pos NominalPremiumContact.ordered
local notation "hzC" => CompatibleAreas.RootOrder.zeta_pos NominalPremiumContact.ordered

/-- The printed eight-place values are genuine expectations and an actual
first-hit probability on the original Brownian basis, with all mode occupations in L1. -/
theorem actual_cycle_rounding :
    (∀ k : Fin 3, Integrable (CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull
      Fc aC hFc haC betaC gammaC zetaC k) μ) ∧
    Rounding (μ.real {ω | ActualCIRHittingMean.firstHit hBF hcont hnull Fc zetaC hFc hzC betaC ω <
      ActualCIRHittingMean.firstHit hBF hcont hnull Fc zetaC hFc hzC gammaC ω})
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 0 ω ∂μ)
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 1 ω ∂μ)
      (∫ ω, CIRFourThresholdCycleMeans.modeOccupation hBF hcont hnull Fc aC hFc haC betaC gammaC zetaC 2 ω ∂μ)
      NominalPremiumContact.contactLeverage NominalPremiumContact.outerLeverage := by
  have h := NominalPremiumContact.ordered
  have haz := h.a_lt_u.trans h.u_lt_zeta
  have hzb := h.zeta_lt_b.trans h.b_lt_beta
  refine ⟨fun k => CIRFourThresholdCycleMeans.modeOccupation_integrable hBF hcont hnull
      Fc aC hFc haC betaC gammaC zetaC h.gamma_lt_a haz hzb k,?_⟩
  have hp := CIRTwoSidedExit.firstHit_probability hBF hcont hnull Fc zetaC hFc hzC
    h.gamma_pos h.gamma_lt_zeta hzb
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
  rw [hp,h1,h2',h3]
  exact contact_rounding

end Actual

end ItoPort.Shape124PreciseContact
