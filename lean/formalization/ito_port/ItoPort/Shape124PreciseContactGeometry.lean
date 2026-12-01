import ItoPort.Shape124PreciseContactBoxes
import ItoPort.Shape124ContactGeometry

/-! Actual root boxes in a refined premium tube, from new finite certificates.
The old contact and its definitions remain unchanged. -/
noncomputable section
namespace ItoPort.Shape124PreciseContactGeometry
open Switching Set Shape124PreciseContactBoxes CertifiedPremiumContact
open Shape124ContactGeometry
set_option backward.isDefEq.respectTransparency false

theorem left_boxed {eta : ℝ} (heta : eta∈Icc (174539755843/125000000000) (174539755843/125000000000)) :
    Boxed eta left_gamma left_a left_u left_zeta left_b left_beta := by
  have h13 := Shape124PreciseContactPairs.left13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124PreciseContactPairs.left23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3∈Icc (66737535380367/1250000000000000) (10678005660859/200000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta∈Icc left_gamma.lower.x left_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta∈Icc left_a.lower.x left_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta∈Icc left_zeta.lower.x left_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta∈Icc left_b.lower.x left_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (left_middle eta heta) hz
    (G := (left_gamma.lower.x,left_gamma.upper.x)) (A := (left_a.lower.x,left_a.upper.x))
    (Z := (left_zeta.lower.x,left_zeta.upper.x)) (B := (left_b.lower.x,left_b.upper.x)) hG hA hZ hB
    (by change (517902959437377181/2500000000000000000) < (125192268101650783/312500000000000000); norm_num)
    (by change (1001538144813214283/2500000000000000000) ≤ (1311605971405479547/2500000000000000000); norm_num)
    (by change (1049284777124405603/2000000000000000000) ≤ (1072296531033325761/1250000000000000000); norm_num)
    (by change (8578372248266653333/10000000000000000000) < (5024717279471788203/5000000000000000000); norm_num)
    (by change (10049434558943609133/10000000000000000000) ≤ (14596213051998732469/10000000000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

theorem right_boxed {eta : ℝ} (heta : eta∈Icc (349079511691/250000000000) (349079511691/250000000000)) :
    Boxed eta right_gamma right_a right_u right_zeta right_b right_beta := by
  have h13 := Shape124PreciseContactPairs.right13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124PreciseContactPairs.right23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3∈Icc (53390028307013/1000000000000000) (8342191922971/156250000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta∈Icc right_gamma.lower.x right_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta∈Icc right_a.lower.x right_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta∈Icc right_zeta.lower.x right_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta∈Icc right_b.lower.x right_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (right_middle eta heta) hz
    (G := (right_gamma.lower.x,right_gamma.upper.x)) (A := (right_a.lower.x,right_a.upper.x))
    (Z := (right_zeta.lower.x,right_zeta.upper.x)) (B := (right_b.lower.x,right_b.upper.x)) hG hA hZ hB
    (by change (414322367566182009/2000000000000000000) < (4006152579350200041/10000000000000000000); norm_num)
    (by change (1001538144837558029/2500000000000000000) ≤ (5246423885739066601/10000000000000000000); norm_num)
    (by change (5246423885739176427/10000000000000000000) ≤ (10722965310481419/12500000000000000); norm_num)
    (by change (1715674449677036489/2000000000000000000) < (2512358639768223873/2500000000000000000); norm_num)
    (by change (10049434559072928219/10000000000000000000) ≤ (7298106526109737583/5000000000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

theorem whole_boxed {eta : ℝ} (heta : eta∈Icc (174539755843/125000000000) (349079511691/250000000000)) :
    Boxed eta whole_gamma whole_a whole_u whole_zeta whole_b whole_beta := by
  have h13 := Shape124PreciseContactPairs.whole13 eta heta NominalLogCost.cost cost_mem
  have h23 := Shape124PreciseContactPairs.whole23 eta heta NominalLogCost.cost cost_mem
  have hz : NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 1 3 -
      NormalizedPairCertificate.value (124/45) NominalLogCost.cost eta 2 3∈Icc (266950141490121/5000000000000000) (533900283209289/10000000000000000) := by
    constructor <;> linarith [h13.2.1.1,h13.2.1.2,h23.2.1.1,h23.2.1.2]
  have hG : gamma (124/45) NominalLogCost.cost eta∈Icc whole_gamma.lower.x whole_gamma.upper.x := h23.2.2.1
  have hA : a (124/45) NominalLogCost.cost eta∈Icc whole_a.lower.x whole_a.upper.x := h13.2.2.1
  have hZ : zeta (124/45) NominalLogCost.cost eta∈Icc whole_zeta.lower.x whole_zeta.upper.x := h23.2.2.2
  have hB : b (124/45) NominalLogCost.cost eta∈Icc whole_b.lower.x whole_b.upper.x := h13.2.2.2
  have h := PremiumContactRootBoxes.ordered_of_normalized_boxes
    (by norm_num : (1:ℝ)<124/45) NominalLogCost.cost_pos h13.1 h23.1 (whole_middle eta heta) hz
    (G := (whole_gamma.lower.x,whole_gamma.upper.x)) (A := (whole_a.lower.x,whole_a.upper.x))
    (Z := (whole_zeta.lower.x,whole_zeta.upper.x)) (B := (whole_b.lower.x,whole_b.upper.x)) hG hA hZ hB
    (by change (1035805919238217277/5000000000000000000) < (4006152579185506047/10000000000000000000); norm_num)
    (by change (4006152580014994683/10000000000000000000) ≤ (1049284777006787271/2000000000000000000); norm_num)
    (by change (5246423886926881387/10000000000000000000) ≤ (4289186123921744701/5000000000000000000); norm_num)
    (by change (857837224844424223/1000000000000000000) < (10049434558165951111/10000000000000000000); norm_num)
    (by change (2009886911848193807/2000000000000000000) ≤ (2919242609962316739/2000000000000000000); norm_num)
  exact ⟨h13.1,h23.1,h.1,hG,hA,⟨h.2.1.1.le,h.2.1.2.le⟩,hZ,hB,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

end ItoPort.Shape124PreciseContactGeometry
