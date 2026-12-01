import ItoPort.Shape124LowPremiumNumbers
import ItoPort.ContactTransition

/-!
# Actual finite certificate for deletion at physical premium 0.038

The outer gain is its actual optimal pair value. The auxiliary level is
fixed by the actual curve at gamma=3/50; all remaining roots are actual
inverse-curve roots. Finite arithmetic yields the span margin used by the
shifted middle supersolution, rather than postulating deletion or its gain.
-/
noncomputable section
namespace ItoPort.Shape124LowPremiumCertificate
open Switching Set CompatibleAreas Shape124LowPremiumBoxes
open NormalizedFourThresholdChecker NormalizedCouplingBounds
set_option backward.isDefEq.respectTransparency false

local notation "F" => (124/45:ℝ)
local notation "eta" => (19/20:ℝ)
local notation "cost" => NominalLogCost.cost

private theorem parameter : (1:ℝ)<124/45 := by norm_num
private theorem premium : (0:ℝ)<19/20 := by norm_num
private theorem cost_mem : cost ∈ Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

def gain : ℝ := PairPremiumRegularity.value F cost 1 3 eta
def gamma : ℝ := 3/50
def auxiliary : ℝ := middleIncrement F eta gamma
def normalizedGain : ℝ := NormalizedPairCertificate.value F cost eta 1 3
def normalizedAux : ℝ := NormalizedPairArea.curve F eta 2 3 gamma
def a : ℝ := CertifiedNNTransition.lowerAtLevel F eta 1 3 gain
def b : ℝ := CertifiedNNTransition.upperAtLevel F eta 1 3 gain
def u : ℝ := CertifiedNNTransition.lowerAtLevel F eta 1 2 (gain-auxiliary)
def beta : ℝ := CertifiedNNTransition.upperAtLevel F eta 1 2 (gain-auxiliary)
def zeta : ℝ := CertifiedNNTransition.upperAtLevel F eta 2 3 (PairCost.meanReward eta 2+auxiliary)

theorem active : PairPremiumRegularity.Active F cost 1 3 eta :=
  (Shape124LowPremiumPair.pair13_tube cost cost_mem).1

theorem normalizedGain_mem : normalizedGain ∈ Icc zLo zHi :=
  (Shape124LowPremiumPair.pair13_tube cost cost_mem).2.1

theorem normalizedAux_mem : normalizedAux ∈ Icc wLo wHi := w_bounds

theorem gain_eq : gain = NormalizedPairArea.gain F eta 1 normalizedGain :=
  NormalizedPairCertificate.actual_value_eq parameter cost eta 1 3

theorem auxiliary_eq : auxiliary = NormalizedPairArea.qScale F * normalizedAux := by
  unfold auxiliary middleIncrement
  rw [NormalizedPairArea.actual_curve_eq parameter (show 0<gamma by norm_num [gamma])]
  unfold NormalizedPairArea.gain normalizedAux
  ring

private theorem gamma_eq_inverse :
    CertifiedNNTransition.lowerAtLevel F eta 2 3 (PairCost.meanReward eta 2+auxiliary) = gamma := by
  apply CertifiedNNTransition.lowerAtLevel_eq_of_root parameter premium (by norm_num) (by norm_num)
    (by norm_num [gamma]) (by norm_num [gamma,PairArea.peak])
  unfold auxiliary middleIncrement
  ring

private theorem gain_mem : gain ∈ Icc (NormalizedPairArea.gain F eta 1 zLo)
    (NormalizedPairArea.gain F eta 1 zHi) := by
  rw [gain_eq]
  exact ⟨(gain_strictMono parameter eta 1).monotone normalizedGain_mem.1,
    (gain_strictMono parameter eta 1).monotone normalizedGain_mem.2⟩

private theorem aux_mem : auxiliary ∈ Icc (NormalizedPairArea.qScale F*wLo)
    (NormalizedPairArea.qScale F*wHi) := by
  rw [auxiliary_eq]
  exact ⟨mul_le_mul_of_nonneg_left normalizedAux_mem.1 (NormalizedPairArea.qScale_pos parameter).le,
    mul_le_mul_of_nonneg_left normalizedAux_mem.2 (NormalizedPairArea.qScale_pos parameter).le⟩

theorem ordered : RootOrder F eta gain auxiliary gamma a u zeta b beta := by
  have h := (rectangle.toActual parameter).ordered parameter premium gain_mem aux_mem
  simpa only [gamma_eq_inverse,a,u,zeta,b,beta] using h

private theorem a_mem : a ∈ Icc pair13.lower.lower.x pair13.lower.upper.x := by
  have h := (pair13.toActual parameter).lower_spec parameter premium (by norm_num) (by norm_num) gain_mem
  exact ⟨h.1.1.le,h.1.2.le⟩

private theorem beta_mem : beta ∈ Icc pair12.upper.lower.x pair12.upper.upper.x := by
  have hl : gain-auxiliary ∈ Icc (NormalizedPairArea.gain F eta 1 (zLo-wHi))
      (NormalizedPairArea.gain F eta 1 (zHi-wLo)) := by
    rw [gain_eq,auxiliary_eq,gain_sub_scale]
    exact ⟨(gain_strictMono parameter eta 1).monotone (sub_le_sub normalizedGain_mem.1 normalizedAux_mem.2),
      (gain_strictMono parameter eta 1).monotone (sub_le_sub normalizedGain_mem.2 normalizedAux_mem.1)⟩
  have h := (pair12.toActual parameter).upper_spec parameter premium (by norm_num) (by norm_num) hl
  exact ⟨h.1.1.le,h.1.2.le⟩

theorem outer_area_eq : area13 F eta gain a b = 2*cost := by
  have ho := ordered
  change PairArea.bandArea F eta 1 3 a b gain = _
  rw [← PairArea.area_eq_bandArea_of_roots parameter premium (by norm_num) (by norm_num)
    ho.a_pos (CompatibleBiasStrip.outer_peaks ho).1 (CompatibleBiasStrip.outer_peaks ho).2
    ho.a_root ho.b_root]
  exact (PairPremiumRegularity.roots_spec parameter NominalLogCost.cost_pos
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) active).2.2.2.2.2

theorem coupling_bounds : coupling F eta gain auxiliary gamma a beta ∈
    Ioo (139987/1000000) (139991/1000000) := by
  have hz : normalizedGain-normalizedAux ∈ Icc (zLo-wHi) (zHi-wLo) :=
    ⟨sub_le_sub normalizedGain_mem.1 normalizedAux_mem.2,
      sub_le_sub normalizedGain_mem.2 normalizedAux_mem.1⟩
  have h := NormalizedCouplingBounds.coupling_bounds parameter eta 40
    (zLo-wHi,zHi-wLo) (wLo,wHi) gammaBox pair13.lower pair12.upper hz normalizedAux_mem
    (show gamma ∈ Icc gammaBox.lower.x gammaBox.upper.x from ⟨le_rfl,le_rfl⟩) a_mem beta_mem
    (by norm_num [zLo,wHi]) (by norm_num [wLo])
    (by change (3/50:ℝ) ≤ (2924976751/16000000000); norm_num)
    (by change (1828110469381/10000000000000) ≤ (2495521565729/2500000000000); norm_num) RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(4991043131461/5000000000000)/(40+1)≤1/2; norm_num)
  rw [sub_add_cancel,←gain_eq,←auxiliary_eq] at h
  exact ⟨Shape124LowPremiumNumbers.coupling_lo.trans_le h.1,
    h.2.trans_lt Shape124LowPremiumNumbers.coupling_hi⟩

theorem lower_area_lt : area12 F eta gain auxiliary u beta < (113037/500000:ℝ) := by
  have h := ordered
  rw [ContactTransition.area12_eq_bandArea,
    ← PairArea.area_eq_bandArea_of_roots parameter premium (by norm_num) (by norm_num)
      h.u_pos (CompatibleBiasStrip.lower_peaks h).1 (CompatibleBiasStrip.lower_peaks h).2
      h.u_root h.beta_root,gain_eq,auxiliary_eq,gain_sub_scale]
  exact Shape124LowPremiumNumbers.pair12_area_lt
    (sub_le_sub normalizedGain_mem.1 normalizedAux_mem.2)

theorem upper_area_lt : area23 F eta auxiliary gamma zeta < (21563/100000:ℝ) := by
  have h := ordered
  have hgamma : PairArea.curve F eta 2 3 gamma = PairCost.meanReward eta 2+auxiliary := by
    unfold auxiliary middleIncrement
    ring
  have hzeta : PairArea.curve F eta 2 3 zeta = PairCost.meanReward eta 2+auxiliary := by
    have hh := h.zeta_root
    unfold middleIncrement at hh
    linarith
  rw [ContactTransition.area23_eq_bandArea,
    ← PairArea.area_eq_bandArea_of_roots parameter premium (by norm_num) (by norm_num)
      h.gamma_pos (CompatibleBiasStrip.upper_peaks h).1 (CompatibleBiasStrip.upper_peaks h).2
      hgamma hzeta,auxiliary_eq]
  change PairArea.area F eta 2 3 (NormalizedPairArea.gain F eta 2 normalizedAux) < _
  exact Shape124LowPremiumNumbers.pair23_area_lt normalizedAux_mem.1

/-- Exact fixed-gamma supersolution data. Its coupling need not equal the
cost, and the actual span has more than the printed 0.05317 of slack. -/
theorem certified : RootOrder F eta gain auxiliary gamma a u zeta b beta ∧
    area13 F eta gain a b = 2*cost ∧
    cost ≤ coupling F eta gain auxiliary gamma a beta ∧
    coupling F eta gain auxiliary gamma a beta ≤ 2*cost ∧
    area12 F eta gain auxiliary u beta < 2*cost-5317/100000 ∧
    area23 F eta auxiliary gamma zeta + coupling F eta gain auxiliary gamma a beta-cost <
      2*cost-5317/100000 := by
  refine ⟨ordered,outer_area_eq,?_,?_,?_,?_⟩
  all_goals have hc := NominalLogCost.cost_bounds
  · linarith [coupling_bounds.1,hc.1,hc.2]
  · linarith [coupling_bounds.2,hc.1,hc.2]
  · linarith [lower_area_lt,hc.1,hc.2]
  · linarith [upper_area_lt,coupling_bounds.2,hc.1,hc.2]

end ItoPort.Shape124LowPremiumCertificate
