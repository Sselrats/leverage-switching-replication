import ItoPort.Shape124CanonicalLowNumerics
import ItoPort.Shape124CanonicalHighNumerics
import ItoPort.Shape124LowPremiumAdjacent
import ItoPort.Shape124NominalPairValues
import ItoPort.CanonicalFixedGainMiddle

/-! Literal enclosures for the two rounded canonical deletion-table rows.
The contact pair and the auxiliary parameter refer to the actual least
middle continuation. The excess is its global attained maximum on the
whole positive state space, not a maximum over a sampled state grid. -/
noncomputable section
namespace ItoPort.Shape124CanonicalTable
open Switching Set CompatibleAreas CanonicalFixedGainShooting
local notation "F" => (124/45:ℝ)
local notation "c" => NominalLogCost.cost
private theorem parameter : (1:ℝ)<124/45 := by norm_num
private theorem cost_mem : c ∈ Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

def pairGap (eta : ℝ) : ℝ := PairPremiumRegularity.value F c 1 2 eta-
  PairPremiumRegularity.value F c 1 3 eta

def maximumExcess (eta k : ℝ) : ℝ :=
  max (area12 F eta (gain F eta c) k (u F eta c k) (beta F eta c k))
    (area23 F eta k (gamma F eta c k) (zeta F eta c k))-2*c

def excessImage (eta : ℝ) : Set ℝ :=
  (fun x => max (CanonicalFixedGainMiddle.lowerExcess parameter eta c x)
    (CanonicalFixedGainMiddle.upperExcess parameter eta c x)) '' Ioi 0

theorem high_pairGap : pairGap (3/2) ∈ Ioo (-98659/2000000) (-98657/2000000) := by
  have h12 := Shape124NominalPairValues.pair12_value_bounds
  have h13 := Shape124NominalPairValues.pair13_value_bounds
  unfold pairGap
  constructor <;> linarith [h12.1,h12.2,h13.1,h13.2]

theorem low_pairGap : pairGap (19/20) ∈ Ioo (-18691/2000000) (-18689/2000000) := by
  have h12 := (Shape124LowPremiumAdjacent.pair12_tube c cost_mem).2.1
  have h13 := (Shape124LowPremiumPair.pair13_tube c cost_mem).2.1
  let d := NormalizedPairCertificate.value F c (19/20) 1 2-
    NormalizedPairCertificate.value F c (19/20) 1 3
  have hd : d ∈ Icc (-254749682547/100000000000000) (-254749682541/100000000000000) := by
    dsimp only [d]
    constructor <;> linarith [h12.1,h12.2,h13.1,h13.2]
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale F ∧ NormalizedPairArea.qScale F ≤ _ at hq
  have hL := mul_le_mul_of_nonpos_right hq.2 (by norm_num : (-254749682547/100000000000000:ℝ)≤0)
  have hL' := mul_le_mul_of_nonneg_left hd.1 (NormalizedPairArea.qScale_pos parameter).le
  have hU := mul_le_mul_of_nonneg_left hd.2 (NormalizedPairArea.qScale_pos parameter).le
  have hU' := mul_le_mul_of_nonpos_right hq.1 (by norm_num : (-254749682541/100000000000000:ℝ)≤0)
  have he : pairGap (19/20) = NormalizedPairArea.qScale F*d := by
    unfold pairGap
    rw [NormalizedPairCertificate.actual_value_eq parameter,
      NormalizedPairCertificate.actual_value_eq parameter]
    unfold NormalizedPairArea.gain d
    ring
  rw [he]
  constructor <;> linarith

abbrev LowSpecification := CanonicalLeastMiddle.Specification parameter (19/20) c 1 2 3

theorem low_specification : Nonempty LowSpecification :=
  CanonicalLeastMiddle.exists_specification parameter NominalLogCost.cost_pos
    (by norm_num) (by norm_num) (by norm_num) Shape124CanonicalLowNumerics.active
    (by have h := low_pairGap.2; change pairGap (19/20) ≤ 0; linarith)

theorem low_identified (W : LowSpecification) :
    W.k ∈ Icc Shape124CanonicalLowNumerics.kLo Shape124CanonicalLowNumerics.kHi ∧ Q F (19/20) c W.k=c ∧
    gamma F (19/20) c W.k=W.gamma ∧ beta F (19/20) c W.k=W.beta := by
  obtain ⟨k,hk,_⟩ := Shape124CanonicalLowNumerics.exists_unique_auxiliary
  have hkc : k ∈ Icc Shape124CanonicalLowNumerics.kLo Shape124CanonicalLowNumerics.kHi := ⟨hk.1.1.le,hk.1.2.le⟩
  obtain ⟨_,he,hg,hb⟩ := CanonicalFixedGainShooting.identifies_canonical W
    NominalLogCost.cost_pos Shape124CanonicalLowNumerics.active (Shape124CanonicalLowNumerics.ordered hkc) hk.2
    (Shape124CanonicalLowNumerics.area12_lt_cost hkc).le
  subst k
  exact ⟨hkc,hk.2,hg,hb⟩

/-- Each interval is the half-unit rounding bin of the six displayed decimals. -/
theorem low_contacts (W : LowSpecification) :
    W.gamma ∈ Ioo (119539/2000000) (119541/2000000) ∧
    W.beta ∈ Ioo (1996353/2000000) (399271/400000) ∧
    W.k ∈ Ioo (93/80000) (2327/2000000) := by
  have hi := low_identified W
  have hg := Shape124CanonicalLowNumerics.gamma_bounds hi.1
  have hb := Shape124CanonicalLowNumerics.beta_bounds hi.1
  dsimp only [Shape124CanonicalLowBoxes.eta] at hg hb
  rw [hi.2.2.1] at hg
  rw [hi.2.2.2] at hb
  change W.gamma ∈ Icc (59769858419137/1000000000000000) (59769858794841/1000000000000000) at hg
  change W.beta ∈ Icc (12477208140879/12500000000000) (124772081415337/125000000000000) at hb
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale F ∧ NormalizedPairArea.qScale F ≤ _ at hq
  have hl := mul_le_mul_of_nonneg_right hq.1 (by norm_num [Shape124CanonicalLowBoxes.wLo] : 0≤Shape124CanonicalLowBoxes.wLo)
  have hu := mul_le_mul_of_nonneg_right hq.2 (by norm_num [Shape124CanonicalLowBoxes.wHi] : 0≤Shape124CanonicalLowBoxes.wHi)
  have hk := hi.1
  change NormalizedPairArea.qScale F*Shape124CanonicalLowBoxes.wLo ≤ W.k ∧ W.k≤NormalizedPairArea.qScale F*Shape124CanonicalLowBoxes.wHi at hk
  norm_num [Shape124CanonicalLowBoxes.wLo,Shape124CanonicalLowBoxes.wHi] at hl hu hk
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hg.1,hg.2,hb.1,hb.2,hk.1,hk.2]

theorem low_maximum (W : LowSpecification) :
    IsGreatest (excessImage (19/20)) (maximumExcess (19/20) W.k) ∧
    maximumExcess (19/20) W.k ∈ Ioo (-21299/400000) (-106493/2000000) := by
  have hi := low_identified W
  have h := Shape124CanonicalLowNumerics.ordered hi.1
  refine ⟨CanonicalFixedGainMiddle.maximumExcess_isGreatest W NominalLogCost.cost_pos
    Shape124CanonicalLowNumerics.active h hi.2.1 (Shape124CanonicalLowNumerics.area12_lt_cost hi.1).le,?_⟩
  have h12 := Shape124CanonicalLowNumerics.area12_bounds hi.1
  have h23 := Shape124CanonicalLowNumerics.area23_bounds hi.1
  dsimp only [Shape124CanonicalLowBoxes.eta] at h12 h23
  have hc := NominalLogCost.cost_bounds
  unfold maximumExcess
  rw [max_eq_left (by linarith [h12.1,h12.2,h23.1,h23.2])]
  constructor <;> linarith [h12.1,h12.2,h23.1,h23.2,hc.1,hc.2]

abbrev HighSpecification := CanonicalLeastMiddle.Specification parameter (3/2) c 1 2 3

theorem high_specification : Nonempty HighSpecification :=
  CanonicalLeastMiddle.exists_specification parameter NominalLogCost.cost_pos
    (by norm_num) (by norm_num) (by norm_num) Shape124CanonicalHighNumerics.active
    (by have h := high_pairGap.2; change pairGap (3/2) ≤ 0; linarith)

theorem high_identified (W : HighSpecification) :
    W.k ∈ Icc Shape124CanonicalHighNumerics.kLo Shape124CanonicalHighNumerics.kHi ∧ Q F (3/2) c W.k=c ∧
    gamma F (3/2) c W.k=W.gamma ∧ beta F (3/2) c W.k=W.beta := by
  obtain ⟨k,hk,_⟩ := Shape124CanonicalHighNumerics.exists_unique_auxiliary
  have hkc : k ∈ Icc Shape124CanonicalHighNumerics.kLo Shape124CanonicalHighNumerics.kHi := ⟨hk.1.1.le,hk.1.2.le⟩
  obtain ⟨_,he,hg,hb⟩ := CanonicalFixedGainShooting.identifies_canonical W
    NominalLogCost.cost_pos Shape124CanonicalHighNumerics.active (Shape124CanonicalHighNumerics.ordered hkc) hk.2
    (Shape124CanonicalHighNumerics.area12_lt_cost hkc).le
  subst k
  exact ⟨hkc,hk.2,hg,hb⟩

/-- Each interval is the half-unit rounding bin of the six displayed decimals. -/
theorem high_contacts (W : HighSpecification) :
    W.gamma ∈ Ioo (96807/400000) (484037/2000000) ∧
    W.beta ∈ Ioo (626157/400000) (3130787/2000000) ∧
    W.k ∈ Ioo (19547/400000) (97737/2000000) := by
  have hi := high_identified W
  have hg := Shape124CanonicalHighNumerics.gamma_bounds hi.1
  have hb := Shape124CanonicalHighNumerics.beta_bounds hi.1
  dsimp only [Shape124CanonicalHighBoxes.eta] at hg hb
  rw [hi.2.2.1] at hg
  rw [hi.2.2.2] at hb
  change W.gamma ∈ Icc (24201837079191/100000000000000) (60504592709897/250000000000000) at hg
  change W.beta ∈ Icc (782696294283583/500000000000000) (12229629598753/7812500000000) at hb
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale F ∧ NormalizedPairArea.qScale F ≤ _ at hq
  have hl := mul_le_mul_of_nonneg_right hq.1 (by norm_num [Shape124CanonicalHighBoxes.wLo] : 0≤Shape124CanonicalHighBoxes.wLo)
  have hu := mul_le_mul_of_nonneg_right hq.2 (by norm_num [Shape124CanonicalHighBoxes.wHi] : 0≤Shape124CanonicalHighBoxes.wHi)
  have hk := hi.1
  change NormalizedPairArea.qScale F*Shape124CanonicalHighBoxes.wLo ≤ W.k ∧ W.k≤NormalizedPairArea.qScale F*Shape124CanonicalHighBoxes.wHi at hk
  norm_num [Shape124CanonicalHighBoxes.wLo,Shape124CanonicalHighBoxes.wHi] at hl hu hk
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hg.1,hg.2,hb.1,hb.2,hk.1,hk.2]

theorem high_maximum (W : HighSpecification) :
    IsGreatest (excessImage (3/2)) (maximumExcess (3/2) W.k) ∧
    maximumExcess (3/2) W.k ∈ Ioo (6129/400000) (30647/2000000) := by
  have hi := high_identified W
  have h := Shape124CanonicalHighNumerics.ordered hi.1
  refine ⟨CanonicalFixedGainMiddle.maximumExcess_isGreatest W NominalLogCost.cost_pos
    Shape124CanonicalHighNumerics.active h hi.2.1 (Shape124CanonicalHighNumerics.area12_lt_cost hi.1).le,?_⟩
  have h12 := Shape124CanonicalHighNumerics.area12_bounds hi.1
  have h23 := Shape124CanonicalHighNumerics.area23_bounds hi.1
  dsimp only [Shape124CanonicalHighBoxes.eta] at h12 h23
  have hc := NominalLogCost.cost_bounds
  unfold maximumExcess
  rw [max_eq_right (by linarith [h12.1,h12.2,h23.1,h23.2])]
  constructor <;> linarith [h12.1,h12.2,h23.1,h23.2,hc.1,hc.2]

end ItoPort.Shape124CanonicalTable
