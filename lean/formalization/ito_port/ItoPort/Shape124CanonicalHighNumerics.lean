import ItoPort.Shape124CanonicalHighNumbers
import ItoPort.CanonicalFixedGainShooting
import ItoPort.RationalGammaNormalization
import ItoPort.ContactTransition

/-! Actual fixed-outer-gain auxiliary shooting tests. All scalar endpoint
signs, root boxes and area bounds are conclusions of finite arithmetic. -/
noncomputable section
namespace ItoPort.Shape124CanonicalHighNumerics
open Switching Set CompatibleAreas Shape124CanonicalHighBoxes NormalizedFourThresholdChecker
open CanonicalFixedGainShooting NormalizedCouplingBounds
set_option backward.isDefEq.respectTransparency false
local notation "F" => (124/45:ℝ)
local notation "c" => NominalLogCost.cost

private theorem parameter : (1:ℝ)<124/45 := by norm_num
private theorem premium : 0 < eta := by norm_num [eta]
private theorem cost_mem : c ∈ Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

theorem active : PairPremiumRegularity.Active F c 1 3 eta :=
  (Shape124NominalPairs.pair13_tube c cost_mem).1

private theorem gain_mem : NormalizedPairCertificate.value F c eta 1 3 ∈ Icc zLo zHi :=
  (Shape124NominalPairs.pair13_tube c cost_mem).2.1

private theorem actual_gain_mem : gain F eta c ∈ Icc
    (NormalizedPairArea.gain F eta 1 zLo) (NormalizedPairArea.gain F eta 1 zHi) := by
  rw [gain,NormalizedPairCertificate.actual_value_eq parameter]
  exact ⟨(gain_strictMono parameter eta 1).monotone gain_mem.1,
    (gain_strictMono parameter eta 1).monotone gain_mem.2⟩

private theorem a_inverse : CertifiedNNTransition.lowerAtLevel F eta 1 3 (gain F eta c) = a F eta c := by
  have h := PairPremiumRegularity.roots_spec parameter NominalLogCost.cost_pos
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) active
  exact CertifiedNNTransition.lowerAtLevel_eq_of_root parameter premium (by norm_num) (by norm_num)
    h.1 h.2.1 h.2.2.2.1

private theorem b_inverse : CertifiedNNTransition.upperAtLevel F eta 1 3 (gain F eta c) = b F eta c := by
  have h := PairPremiumRegularity.roots_spec parameter NominalLogCost.cost_pos
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) active
  exact CertifiedNNTransition.upperAtLevel_eq_of_root parameter premium (by norm_num) (by norm_num)
    h.2.2.1 h.2.2.2.2.1

def kLo : ℝ := NormalizedPairArea.qScale F*wLo
def kHi : ℝ := NormalizedPairArea.qScale F*wHi

theorem k_order : kLo < kHi :=
  mul_lt_mul_of_pos_left (by norm_num [wLo,wHi]) (NormalizedPairArea.qScale_pos parameter)

private theorem normalized_mem {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    k/NormalizedPairArea.qScale F ∈ Icc wLo wHi := by
  have hp := NormalizedPairArea.qScale_pos parameter
  constructor
  · apply (le_div_iff₀ hp).mpr
    simpa only [kLo,mul_comm] using hk.1
  · apply (div_le_iff₀ hp).mpr
    simpa only [kHi,mul_comm] using hk.2

theorem ordered {k : ℝ} (hk : k ∈ Icc kLo kHi) : Ordered F eta c k := by
  have h := (rectangle.toActual parameter).ordered parameter premium actual_gain_mem hk
  simpa only [Ordered,gamma,zeta,u,beta,a_inverse,b_inverse] using h

private theorem a_mem : a F eta c ∈ Icc pair13.lower.lower.x pair13.lower.upper.x := by
  have h := (pair13.toActual parameter).lower_spec parameter premium (by norm_num) (by norm_num) actual_gain_mem
  rw [a_inverse] at h
  exact ⟨h.1.1.le,h.1.2.le⟩

private theorem gamma_mem_of {wL wU k : ℝ} (P : PairBox F eta 2 3 wL wU)
    (hk : k/NormalizedPairArea.qScale F ∈ Icc wL wU) :
    gamma F eta c k ∈ Icc P.lower.lower.x P.lower.upper.x := by
  have hp := NormalizedPairArea.qScale_pos parameter
  have he : NormalizedPairArea.qScale F*(k/NormalizedPairArea.qScale F)=k :=
    mul_div_cancel₀ k (NormalizedPairArea.qScale_pos parameter).ne'
  have hm : PairCost.meanReward eta 2+k ∈ Icc
      (NormalizedPairArea.gain F eta 2 wL) (NormalizedPairArea.gain F eta 2 wU) := by
    have hl := mul_le_mul_of_nonneg_left hk.1 hp.le
    have hu := mul_le_mul_of_nonneg_left hk.2 hp.le
    rw [he] at hl hu
    constructor <;> dsimp only [NormalizedPairArea.gain] <;> linarith
  have h := (P.toActual parameter).lower_spec parameter premium (by norm_num) (by norm_num) hm
  exact ⟨h.1.1.le,h.1.2.le⟩

private theorem beta_mem_of {wL wU k : ℝ} (P : PairBox F eta 1 2 (zLo-wU) (zHi-wL))
    (hk : k/NormalizedPairArea.qScale F ∈ Icc wL wU) :
    beta F eta c k ∈ Icc P.upper.lower.x P.upper.upper.x := by
  have hp := NormalizedPairArea.qScale_pos parameter
  have he : NormalizedPairArea.qScale F*(k/NormalizedPairArea.qScale F)=k :=
    mul_div_cancel₀ k (NormalizedPairArea.qScale_pos parameter).ne'
  have hz : NormalizedPairCertificate.value F c eta 1 3-k/NormalizedPairArea.qScale F ∈
      Icc (zLo-wU) (zHi-wL) := ⟨sub_le_sub gain_mem.1 hk.2,sub_le_sub gain_mem.2 hk.1⟩
  have hm : gain F eta c-k ∈ Icc
      (NormalizedPairArea.gain F eta 1 (zLo-wU)) (NormalizedPairArea.gain F eta 1 (zHi-wL)) := by
    rw [gain,NormalizedPairCertificate.actual_value_eq parameter,←he,gain_sub_scale]
    exact ⟨(gain_strictMono parameter eta 1).monotone hz.1,
      (gain_strictMono parameter eta 1).monotone hz.2⟩
  have h := (P.toActual parameter).upper_spec parameter premium (by norm_num) (by norm_num) hm
  exact ⟨h.1.1.le,h.1.2.le⟩

theorem gamma_bounds {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    gamma F eta c k ∈ Icc pair23.lower.lower.x pair23.lower.upper.x :=
  gamma_mem_of pair23 (normalized_mem hk)

theorem beta_bounds {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    beta F eta c k ∈ Icc pair12.upper.lower.x pair12.upper.upper.x :=
  beta_mem_of pair12 (normalized_mem hk)

theorem low_sign : Q F eta c kLo < c := by
  have he : kLo/NormalizedPairArea.qScale F = wLo := by
    unfold kLo
    exact mul_div_cancel_left₀ _ (NormalizedPairArea.qScale_pos parameter).ne'
  have hw : kLo/NormalizedPairArea.qScale F ∈ Icc wLo wLo := by rw [he]; exact ⟨le_rfl,le_rfl⟩
  have hg := gamma_mem_of low23 hw
  have hb := beta_mem_of low12 hw
  have hz : NormalizedPairCertificate.value F c eta 1 3-wLo ∈ Icc (zLo-wLo) (zHi-wLo) :=
    ⟨sub_le_sub_right gain_mem.1 _,sub_le_sub_right gain_mem.2 _⟩
  have h := coupling_bounds parameter eta 40 (zLo-wLo,zHi-wLo) (wLo,wLo)
    low23.lower pair13.lower low12.upper hz (show wLo ∈ Icc wLo wLo from ⟨le_rfl,le_rfl⟩)
    hg a_mem hb (by norm_num [zLo,wLo]) (by norm_num [wLo])
    (by change (48403674158383/200000000000000)≤(451098501855481/1000000000000000); norm_num)
    (by change (225549250927807/500000000000000)≤(782696294283583/500000000000000); norm_num) RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(195674073570951/125000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel,←NormalizedPairCertificate.actual_value_eq parameter] at h
  have hc : (139625700863684/10^15:ℝ) ≤ c := by
    convert NominalLogCost.cost_bounds.1 using 1
    norm_num
  exact (h.2.trans_lt Shape124CanonicalHighNumbers.low_coupling).trans_le hc

theorem high_sign : c < Q F eta c kHi := by
  have he : kHi/NormalizedPairArea.qScale F = wHi := by
    unfold kHi
    exact mul_div_cancel_left₀ _ (NormalizedPairArea.qScale_pos parameter).ne'
  have hw : kHi/NormalizedPairArea.qScale F ∈ Icc wHi wHi := by rw [he]; exact ⟨le_rfl,le_rfl⟩
  have hg := gamma_mem_of high23 hw
  have hb := beta_mem_of high12 hw
  have hz : NormalizedPairCertificate.value F c eta 1 3-wHi ∈ Icc (zLo-wHi) (zHi-wHi) :=
    ⟨sub_le_sub_right gain_mem.1 _,sub_le_sub_right gain_mem.2 _⟩
  have h := coupling_bounds parameter eta 40 (zLo-wHi,zHi-wHi) (wHi,wHi)
    high23.lower pair13.lower high12.upper hz (show wHi ∈ Icc wHi wHi from ⟨le_rfl,le_rfl⟩)
    hg a_mem hb (by norm_num [zLo,wHi]) (by norm_num [wHi])
    (by change (60504592709897/250000000000000)≤(451098501855481/1000000000000000); norm_num)
    (by change (225549250927807/500000000000000)≤(782696294319971/500000000000000); norm_num) RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(12229629598753/7812500000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel,←NormalizedPairCertificate.actual_value_eq parameter] at h
  have hc : c ≤ (139625700863685/10^15:ℝ) := by
    convert NominalLogCost.cost_bounds.2 using 1
    norm_num
  exact hc.trans_lt (Shape124CanonicalHighNumbers.high_coupling.trans_le h.1)

theorem exists_unique_auxiliary : ∃! k, k ∈ Ioo kLo kHi ∧ Q F eta c k = c :=
  CanonicalFixedGainShooting.exists_unique_auxiliary k_order (fun _ hk => ordered hk) low_sign high_sign

theorem area12_bounds {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    area12 F eta (gain F eta c) k (u F eta c k) (beta F eta c k) ∈ Ioo (277092083/1000000000) (55418417/200000000) := by
  have h := ordered hk
  have hw := normalized_mem hk
  have he : NormalizedPairArea.qScale F*(k/NormalizedPairArea.qScale F)=k :=
    mul_div_cancel₀ k (NormalizedPairArea.qScale_pos parameter).ne'
  rw [ContactTransition.area12_eq_bandArea,
    ← PairArea.area_eq_bandArea_of_roots parameter premium (by norm_num) (by norm_num)
      h.u_pos (CompatibleBiasStrip.lower_peaks h).1 h.peak_lt_beta h.u_root h.beta_root,
    gain,NormalizedPairCertificate.actual_value_eq parameter,←he,gain_sub_scale]
  have hz : NormalizedPairCertificate.value F c eta 1 3-k/NormalizedPairArea.qScale F ∈
      Icc (zLo-wHi) (zHi-wLo) := ⟨sub_le_sub gain_mem.1 hw.2,sub_le_sub gain_mem.2 hw.1⟩
  exact ⟨Shape124CanonicalHighNumbers.pair12_area_gt hz,Shape124CanonicalHighNumbers.pair12_area_lt hz.1⟩

theorem area23_bounds {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    area23 F eta k (gamma F eta c k) (zeta F eta c k) ∈ Ioo (147287201/500000000) (58914881/200000000) := by
  have h := ordered hk
  have hw := normalized_mem hk
  have he : NormalizedPairArea.qScale F*(k/NormalizedPairArea.qScale F)=k :=
    mul_div_cancel₀ k (NormalizedPairArea.qScale_pos parameter).ne'
  have hgamma : PairArea.curve F eta 2 3 (gamma F eta c k) = PairCost.meanReward eta 2+k := by
    have hh := h.gamma_root
    unfold middleIncrement at hh
    linarith
  have hzeta : PairArea.curve F eta 2 3 (zeta F eta c k) = PairCost.meanReward eta 2+k := by
    have hh := h.zeta_root
    unfold middleIncrement at hh
    linarith
  rw [ContactTransition.area23_eq_bandArea,
    ← PairArea.area_eq_bandArea_of_roots parameter premium (by norm_num) (by norm_num)
      h.gamma_pos h.gamma_lt_peak (CompatibleBiasStrip.upper_peaks h).2 hgamma hzeta]
  rw [←he]
  change PairArea.area F eta 2 3 (NormalizedPairArea.gain F eta 2 (k/NormalizedPairArea.qScale F)) ∈ _
  have hz := hw
  exact ⟨Shape124CanonicalHighNumbers.pair23_area_gt hz,Shape124CanonicalHighNumbers.pair23_area_lt hz.1⟩

theorem area12_lt_cost {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    area12 F eta (gain F eta c) k (u F eta c k) (beta F eta c k) < 2*c := by
  have h := (area12_bounds hk).2
  linarith [NominalLogCost.cost_bounds.1]

theorem a_bounds : a F eta c ∈ Icc pair13.lower.lower.x pair13.lower.upper.x := a_mem

theorem zeta_bounds {k : ℝ} (hk : k ∈ Icc kLo kHi) :
    zeta F eta c k ∈ Icc pair23.upper.lower.x pair23.upper.upper.x := by
  have hp := NormalizedPairArea.qScale_pos parameter
  have hw := normalized_mem hk
  have he : NormalizedPairArea.qScale F*(k/NormalizedPairArea.qScale F)=k :=
    mul_div_cancel₀ k hp.ne'
  have hm : PairCost.meanReward eta 2+k ∈ Icc
      (NormalizedPairArea.gain F eta 2 wLo) (NormalizedPairArea.gain F eta 2 wHi) := by
    have hl := mul_le_mul_of_nonneg_left hw.1 hp.le
    have hu := mul_le_mul_of_nonneg_left hw.2 hp.le
    rw [he] at hl hu
    constructor <;> dsimp only [NormalizedPairArea.gain] <;> linarith
  have h := (pair23.toActual parameter).upper_spec parameter premium (by norm_num) (by norm_num) hm
  exact ⟨h.1.1.le,h.1.2.le⟩

end ItoPort.Shape124CanonicalHighNumerics
