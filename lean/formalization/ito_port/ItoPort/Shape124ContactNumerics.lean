import ItoPort.Shape124ContactNumbers
import ItoPort.Shape124ContactArea

/-! Actual premium-contact tests at the exact nominal logarithmic cost.
Activity, root ordering, the remaining-area margin, endpoint residual signs,
and the whole-tube slope gap are all conclusions of finite certificates. -/
noncomputable section
namespace ItoPort.Shape124ContactNumerics
open Switching Set Shape124ContactBoxes Shape124ContactGeometry Shape124ContactNumbers
open CertifiedPremiumContact NormalizedCouplingBounds
set_option backward.isDefEq.respectTransparency false

local notation "F" => (124/45 : ℝ)
local notation "c" => NominalLogCost.cost
local notation "eL" => (34907951/25000000 : ℝ)
local notation "eU" => (69815903/50000000 : ℝ)

theorem active13 {eta : ℝ} (heta : eta ∈ Icc eL eU) :
    PairPremiumRegularity.Active F c 1 3 eta := (whole_boxed heta).active13

theorem active23 {eta : ℝ} (heta : eta ∈ Icc eL eU) :
    PairPremiumRegularity.Active F c 2 3 eta := (whole_boxed heta).active23

theorem ordered {eta : ℝ} (heta : eta ∈ Icc eL eU) : Ordered F c eta :=
  (whole_boxed heta).ordered

theorem slope_gap_bounds {eta : ℝ} (heta : eta ∈ Icc eL eU) :
    slopeGap F c eta ∈ Ioo (37978/1000000) (37990/1000000) := by
  have h := whole_boxed heta
  rw [NormalizedContactSlopes.slopeGap_eq h.ordered]
  exact scaled_gap_bounds h.gamma_mem h.a_mem h.zeta_mem h.b_mem h.beta_mem

theorem remaining_area_lt {eta : ℝ} (heta : eta ∈ Icc eL eU) :
    remainingArea F c eta < 2*c := by
  have hb := whole_boxed heta
  have h := hb.ordered
  have hu : u F c eta < PairArea.peak eta 1 2 :=
    hb.u_mem.2.trans_lt (whole_middle eta heta).lower_peak
  have h13 := Shape124ContactPairs.whole13 eta heta c cost_mem
  have h23 := Shape124ContactPairs.whole23 eta heta c cost_mem
  have hz : NormalizedPairCertificate.value F c eta 1 3 -
      NormalizedPairCertificate.value F c eta 2 3 ∈
        Icc (533900211178449/10000000000000000) (33368777513357/625000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  rw [remainingArea, ContactTransition.area12_eq_bandArea,
    ← PairArea.area_eq_bandArea_of_roots h.parameter h.premium (by norm_num) (by norm_num)
      h.u_pos hu h.peak_lt_beta h.u_root h.beta_root,
    PremiumContactRootBoxes.intermediateLevel_eq h.parameter]
  exact Shape124ContactArea.area_lt heta hz

private theorem aux_eq (eta : ℝ) : ContactBranches.auxLevel F c eta =
    NormalizedPairArea.qScale F * NormalizedPairCertificate.value F c eta 2 3 := by
  unfold ContactBranches.auxLevel
  rw [NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45) c eta 2 3]
  unfold NormalizedPairArea.gain
  ring

theorem left_residual_neg : residual F c (34907951/25000000) < 0 := by
  have he : (34907951/25000000:ℝ) ∈ Icc (34907951/25000000) (34907951/25000000) := ⟨le_rfl,le_rfl⟩
  have h13 := Shape124ContactPairs.left13 (34907951/25000000) he c cost_mem
  have h23 := Shape124ContactPairs.left23 (34907951/25000000) he c cost_mem
  have hb := left_boxed he
  have hz : NormalizedPairCertificate.value F c (34907951/25000000) 1 3 -
      NormalizedPairCertificate.value F c (34907951/25000000) 2 3 ∈ Icc leftZ12.1 leftZ12.2 := by
    change _ ∈ Icc (533900273872499/10000000000000000) (533900273873701/10000000000000000)
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hw : NormalizedPairCertificate.value F c (34907951/25000000) 2 3 ∈ Icc leftZ23.1 leftZ23.2 := h23.2.1
  have h := coupling_bounds (by norm_num : (1:ℝ)<124/45) (34907951/25000000) 40
    leftZ12 leftZ23 left_gamma left_a left_beta hz hw hb.gamma_mem hb.a_mem hb.beta_mem
    (by norm_num [leftZ12]) (by norm_num [leftZ23])
    (by change (517902952576162287/2500000000000000000) ≤ (2003076273208293593/5000000000000000000); norm_num)
    (by change (4006152546419340871/10000000000000000000) ≤ (3649053244389207/2500000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(3649053244393159/2500000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel, ← NormalizedPairCertificate.actual_value_eq
    (by norm_num : (1:ℝ)<124/45) c (34907951/25000000) 1 3, ← aux_eq] at h
  change CompatibleAreas.coupling F (34907951/25000000) (ContactBranches.outerGain F c (34907951/25000000))
    (ContactBranches.auxLevel F c (34907951/25000000)) (gamma F c (34907951/25000000)) (a F c (34907951/25000000)) (beta F c (34907951/25000000)) ∈ _ at h
  unfold CertifiedPremiumContact.residual
  exact sub_neg.mpr ((h.2.trans_lt left_coupling_lt).trans_le cost_mem.1)

theorem right_residual_pos : 0 < residual F c (69815903/50000000) := by
  have he : (69815903/50000000:ℝ) ∈ Icc (69815903/50000000) (69815903/50000000) := ⟨le_rfl,le_rfl⟩
  have h13 := Shape124ContactPairs.right13 (69815903/50000000) he c cost_mem
  have h23 := Shape124ContactPairs.right23 (69815903/50000000) he c cost_mem
  have hb := right_boxed he
  have hz : NormalizedPairCertificate.value F c (69815903/50000000) 1 3 -
      NormalizedPairCertificate.value F c (69815903/50000000) 2 3 ∈ Icc rightZ12.1 rightZ12.2 := by
    change _ ∈ Icc (533900301066799/10000000000000000) (533900301068001/10000000000000000)
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hw : NormalizedPairCertificate.value F c (69815903/50000000) 2 3 ∈ Icc rightZ23.1 rightZ23.2 := h23.2.1
  have h := coupling_bounds (by norm_num : (1:ℝ)<124/45) (69815903/50000000) 40
    rightZ12 rightZ23 right_gamma right_a right_beta hz hw hb.gamma_mem hb.a_mem hb.beta_mem
    (by norm_num [rightZ12]) (by norm_num [rightZ23])
    (by change (2071611891705969527/10000000000000000000) ≤ (2003076321896472631/5000000000000000000); norm_num)
    (by change (4006152643795698947/10000000000000000000) ≤ (7298106599147791/5000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(1459621319831139/1000000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel, ← NormalizedPairCertificate.actual_value_eq
    (by norm_num : (1:ℝ)<124/45) c (69815903/50000000) 1 3, ← aux_eq] at h
  change CompatibleAreas.coupling F (69815903/50000000) (ContactBranches.outerGain F c (69815903/50000000))
    (ContactBranches.auxLevel F c (69815903/50000000)) (gamma F c (69815903/50000000)) (a F c (69815903/50000000)) (beta F c (69815903/50000000)) ∈ _ at h
  unfold CertifiedPremiumContact.residual
  exact sub_pos.mpr (cost_mem.2.trans_lt (right_coupling_gt.trans_le h.1))

end ItoPort.Shape124ContactNumerics
