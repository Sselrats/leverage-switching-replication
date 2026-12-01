import ItoPort.Shape124ContactBoxes
import ItoPort.PremiumContactRootBoxes
import ItoPort.NominalLogCost

/-! Actual canonical activity and six-root order throughout the certified
premium tube and at its endpoints, obtained from finite curve/area tests. -/
noncomputable section
namespace ItoPort.Shape124ContactGeometry
open Switching Set Shape124ContactBoxes CertifiedPremiumContact
open NormalizedCouplingBounds
set_option backward.isDefEq.respectTransparency false

theorem cost_mem : NominalLogCost.cost ∈
    Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

structure Boxed (eta : ℝ) (G A U Z B Be : StateBox (124/45)) : Prop where
  active13 : PairPremiumRegularity.Active (124/45) NominalLogCost.cost 1 3 eta
  active23 : PairPremiumRegularity.Active (124/45) NominalLogCost.cost 2 3 eta
  ordered : Ordered (124/45) NominalLogCost.cost eta
  gamma_mem : gamma (124/45) NominalLogCost.cost eta ∈ Icc G.lower.x G.upper.x
  a_mem : a (124/45) NominalLogCost.cost eta ∈ Icc A.lower.x A.upper.x
  u_mem : u (124/45) NominalLogCost.cost eta ∈ Icc U.lower.x U.upper.x
  zeta_mem : zeta (124/45) NominalLogCost.cost eta ∈ Icc Z.lower.x Z.upper.x
  b_mem : b (124/45) NominalLogCost.cost eta ∈ Icc B.lower.x B.upper.x
  beta_mem : beta (124/45) NominalLogCost.cost eta ∈ Icc Be.lower.x Be.upper.x

theorem left_boxed {eta : ℝ} (heta : eta ∈ Icc (34907951/25000000) (34907951/25000000)) :
    Boxed eta left_gamma left_a left_u left_zeta left_b left_beta := by
  have h13 := Shape124ContactPairs.left13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124ContactPairs.left23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3 ∈
        Icc (533900273872499/10000000000000000) (533900273873701/10000000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta ∈ Icc left_gamma.lower.x left_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta ∈ Icc left_a.lower.x left_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta ∈ Icc left_zeta.lower.x left_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta ∈ Icc left_b.lower.x left_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (left_middle eta heta) hz
    (G := (left_gamma.lower.x,left_gamma.upper.x))
    (A := (left_a.lower.x,left_a.upper.x))
    (Z := (left_zeta.lower.x,left_zeta.upper.x))
    (B := (left_b.lower.x,left_b.upper.x)) hG hA hZ hB
    (by change (517902952576162287/2500000000000000000) < (2003076273208293593/5000000000000000000); norm_num)
    (by change (4006152546419340871/10000000000000000000) ≤ (5246423846114607/10000000000000000); norm_num)
    (by change (5246423846124039/10000000000000000) ≤ (1715674441659291139/2000000000000000000); norm_num)
    (by change (8578372208300511797/10000000000000000000) < (10049434515335825157/10000000000000000000); norm_num)
    (by change (10049434515338634801/10000000000000000000) ≤ (3649053244389207/2500000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,
    hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

theorem right_boxed {eta : ℝ} (heta : eta ∈ Icc (69815903/50000000) (69815903/50000000)) :
    Boxed eta right_gamma right_a right_u right_zeta right_b right_beta := by
  have h13 := Shape124ContactPairs.right13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124ContactPairs.right23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3 ∈
        Icc (533900301066799/10000000000000000) (533900301068001/10000000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta ∈ Icc right_gamma.lower.x right_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta ∈ Icc right_a.lower.x right_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta ∈ Icc right_zeta.lower.x right_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta ∈ Icc right_b.lower.x right_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (right_middle eta heta) hz
    (G := (right_gamma.lower.x,right_gamma.upper.x))
    (A := (right_a.lower.x,right_a.upper.x))
    (Z := (right_zeta.lower.x,right_zeta.upper.x))
    (B := (right_b.lower.x,right_b.upper.x)) hG hA hZ hB
    (by change (2071611891705969527/10000000000000000000) < (2003076321896472631/5000000000000000000); norm_num)
    (by change (4006152643795698947/10000000000000000000) ≤ (5246423963265371/10000000000000000); norm_num)
    (by change (1311605990818701/2500000000000000) ≤ (8578372326825568033/10000000000000000000); norm_num)
    (by change (1072296540853703017/1250000000000000000) < (10049434644653509379/10000000000000000000); norm_num)
    (by change (5024717322328159511/5000000000000000000) ≤ (7298106599147791/5000000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,
    hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

theorem whole_boxed {eta : ℝ} (heta : eta ∈ Icc (34907951/25000000) (69815903/50000000)) :
    Boxed eta whole_gamma whole_a whole_u whole_zeta whole_b whole_beta := by
  have h13 := Shape124ContactPairs.whole13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124ContactPairs.whole23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3 ∈
        Icc (533900211178449/10000000000000000) (33368777513357/625000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta ∈ Icc whole_gamma.lower.x whole_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta ∈ Icc whole_a.lower.x whole_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta ∈ Icc whole_zeta.lower.x whole_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta ∈ Icc whole_b.lower.x whole_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (whole_middle eta heta) hz
    (G := (whole_gamma.lower.x,whole_gamma.upper.x))
    (A := (whole_a.lower.x,whole_a.upper.x))
    (Z := (whole_zeta.lower.x,whole_zeta.upper.x))
    (B := (whole_b.lower.x,whole_b.upper.x)) hG hA hZ hB
    (by change (517903134307748649/2500000000000000000) < (801230495819516187/2000000000000000000); norm_num)
    (by change (1001538327140394621/2500000000000000000) ≤ (327901453633277/625000000000000); norm_num)
    (by change (2623212575492753/5000000000000000) ≤ (1072296473147425959/1250000000000000000); norm_num)
    (by change (8578372385889407891/10000000000000000000) < (10049433737705736913/10000000000000000000); norm_num)
    (by change (10049434812698534273/10000000000000000000) ≤ (3649052697598673/2500000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,
    hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

end ItoPort.Shape124ContactGeometry
