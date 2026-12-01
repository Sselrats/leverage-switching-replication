import ItoPort.ContactRootChart
import ItoPort.PairValueChart

/-!
# Actual optimal-pair inputs to the compatible implicit branches

The outer gain and middle auxiliary level below are the original optimal
pair values. Their regularity is proved from actual active pair bands. The
joint coupling charts construct the one-premium branches by composition;
neither a smooth pair-value surrogate nor an implicit branch is assumed.
-/

noncomputable section
namespace ItoPort.ContactBranches
open Switching CompatibleAreas Set Filter
open scoped Topology ContDiff

/-- The actual optimal 1--3 pair gain. -/
def outerGain (F cost eta : ℝ) : ℝ := PairPremiumRegularity.value F cost 1 3 eta

/-- The actual optimal 2--3 gain after subtracting its lower-mode reward. -/
def auxLevel (F cost eta : ℝ) : ℝ :=
  PairPremiumRegularity.value F cost 2 3 eta - PairCost.meanReward eta 2

def outerSlope (F cost eta : ℝ) : ℝ := PairPremiumDerivative.bandSlope F 1 3
  (PairPremiumRegularity.lower F cost 1 3 eta) (PairPremiumRegularity.upper F cost 1 3 eta)

def middleSlope (F cost eta : ℝ) : ℝ := PairPremiumDerivative.bandSlope F 2 3
  (PairPremiumRegularity.lower F cost 2 3 eta) (PairPremiumRegularity.upper F cost 2 3 eta)

theorem outerGain_hasDerivAt {F cost eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 1 3 eta) :
    HasDerivAt (outerGain F cost) (outerSlope F cost eta) eta :=
  PairPremiumRegularity.value_hasDerivAt hF hc (by norm_num) (by norm_num) ha

theorem auxLevel_hasDerivAt {F cost eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    HasDerivAt (auxLevel F cost) (middleSlope F cost eta - 2) eta := by
  have hd : HasDerivAt (fun e => PairCost.meanReward e 2) 2 eta := by
    convert ((hasDerivAt_id eta).mul_const 2).sub_const ((2 : ℝ) ^ 2 / 2) using 1 <;> simp [PairCost.meanReward]
  exact (PairPremiumRegularity.value_hasDerivAt hF hc (by norm_num) (by norm_num) ha).sub hd

theorem outerGain_contDiffAt {F cost eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 1 3 eta) :
    ContDiffAt ℝ ∞ (outerGain F cost) eta :=
  PairValueChart.value_contDiffAt hF hc (by norm_num) (by norm_num) ha

theorem auxLevel_contDiffAt {F cost eta : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    ContDiffAt ℝ ∞ (auxLevel F cost) eta := by
  have hm : ContDiffAt ℝ ∞ (fun e => PairCost.meanReward e 2) eta := by
    unfold PairCost.meanReward
    fun_prop
  exact (PairValueChart.value_contDiffAt hF hc (by norm_num) (by norm_num) ha).sub hm

/-- Actual one-premium branches through the same six-root contact chart.
`ContDiffAt ∞` is asserted at the contact; the equations and root order hold
on a common neighborhood. -/
structure Branches (F cost eta gamma a u zeta b beta : ℝ) where
  chart : ContactRootChart.Chart F eta (outerGain F cost eta) (auxLevel F cost eta)
    gamma a u zeta b beta
  gain : ℝ → ℝ
  aux : ℝ → ℝ
  gain_self : gain eta = outerGain F cost eta
  aux_self : aux eta = auxLevel F cost eta
  gain_smooth : ContDiffAt ℝ ∞ gain eta
  aux_smooth : ContDiffAt ℝ ∞ aux eta
  gain_spec : ∀ᶠ e in 𝓝 eta,
    chart.Q (e, gain e, auxLevel F cost e) = cost ∧
    RootOrder F e (gain e) (auxLevel F cost e)
      (chart.gammaRoot (e, gain e, auxLevel F cost e)) (chart.aRoot (e, gain e, auxLevel F cost e))
      (chart.uRoot (e, gain e, auxLevel F cost e)) (chart.zetaRoot (e, gain e, auxLevel F cost e))
      (chart.bRoot (e, gain e, auxLevel F cost e)) (chart.betaRoot (e, gain e, auxLevel F cost e))
  aux_spec : ∀ᶠ e in 𝓝 eta,
    chart.Q (e, outerGain F cost e, aux e) = cost ∧
    RootOrder F e (outerGain F cost e) (aux e)
      (chart.gammaRoot (e, outerGain F cost e, aux e)) (chart.aRoot (e, outerGain F cost e, aux e))
      (chart.uRoot (e, outerGain F cost e, aux e)) (chart.zetaRoot (e, outerGain F cost e, aux e))
      (chart.bRoot (e, outerGain F cost e, aux e)) (chart.betaRoot (e, outerGain F cost e, aux e))

/-- Actual pair activity and the contact equation construct both branches. -/
theorem exists_branches {F cost eta gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost) :
    Nonempty (Branches F cost eta gamma a u zeta b beta) := by
  obtain ⟨C⟩ := ContactRootChart.exists_chart_of_rootOrder h
  obtain ⟨G, hG, hGs, hGe⟩ := C.exists_gain_implicit h hQ
  obtain ⟨K, hK, hKs, hKe⟩ := C.exists_aux_implicit h hQ
  have hmG : ContDiffAt ℝ ∞ (fun e => (e, auxLevel F cost e)) eta :=
    contDiffAt_id.prodMk (auxLevel_contDiffAt h.parameter hc h23)
  have hmK : ContDiffAt ℝ ∞ (fun e => (e, outerGain F cost e)) eta :=
    contDiffAt_id.prodMk (outerGain_contDiffAt h.parameter hc h13)
  exact ⟨⟨C, fun e => G (e, auxLevel F cost e), fun e => K (e, outerGain F cost e),
    hG, hK, hGs.comp eta hmG, hKs.comp eta hmK,
    hmG.continuousAt.tendsto.eventually hGe, hmK.continuousAt.tendsto.eventually hKe⟩⟩

/-- Any compatible roots at the actual active outer-pair gain have its
actual area, independently of which local chart selected those roots. -/
theorem area13_eq_of_outerGain {F cost eta k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta (outerGain F cost eta) k gamma a u zeta b beta)
    (hc : 0 < cost) (ha : PairPremiumRegularity.Active F cost 1 3 eta) :
    area13 F eta (outerGain F cost eta) a b = 2 * cost := by
  obtain ⟨l, r, _, _, _, _, _, harea⟩ :=
    PairPremiumRegularity.exists_roots h.parameter hc (by norm_num) (by norm_num) ha
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (1 : ℝ) < 3) (by norm_num : 0 < ((1 : ℝ) + 3) / 2)
    h.a_pos (CompatibleBiasStrip.outer_peaks h).1 (CompatibleBiasStrip.outer_peaks h).2
    h.a_root h.b_root
  exact he.symm.trans harea

/-- The middle auxiliary level is defined from the actual active 2--3 gain,
so its two actual roots have area exactly twice the cost. -/
theorem area23_eq_of_auxLevel {F cost eta g gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g (auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    area23 F eta (auxLevel F cost eta) gamma zeta = 2 * cost := by
  obtain ⟨l, r, _, _, _, _, _, harea⟩ :=
    PairPremiumRegularity.exists_roots h.parameter hc (by norm_num) (by norm_num) ha
  have hγ : PairArea.curve F eta 2 3 gamma = PairPremiumRegularity.value F cost 2 3 eta := by
    have hr := h.gamma_root
    unfold middleIncrement auxLevel at hr
    linarith
  have hζ : PairArea.curve F eta 2 3 zeta = PairPremiumRegularity.value F cost 2 3 eta := by
    have hr := h.zeta_root
    unfold middleIncrement auxLevel at hr
    linarith
  have he := PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (2 : ℝ) < 3) (by norm_num : 0 < ((2 : ℝ) + 3) / 2)
    h.gamma_pos (CompatibleBiasStrip.upper_peaks h).1 (CompatibleBiasStrip.upper_peaks h).2 hγ hζ
  calc
    _ = PairArea.bandArea F eta 2 3 gamma zeta (PairPremiumRegularity.value F cost 2 3 eta) := by
      unfold area23 PairArea.bandArea middleIncrement auxLevel
      congr 1
      funext y
      congr 1
      ring
    _ = _ := he.symm.trans harea

namespace Branches
variable {F cost eta gamma a u zeta b beta : ℝ}
variable (B : Branches F cost eta gamma a u zeta b beta)

/-- The gain branch preserves the actual 2--3 pair area throughout a
neighborhood; this is a consequence of activity and the actual equations. -/
theorem gain_area23_eventually (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    ∀ᶠ e in 𝓝 eta, area23 F e (auxLevel F cost e)
      (B.chart.gammaRoot (e, B.gain e, auxLevel F cost e))
      (B.chart.zetaRoot (e, B.gain e, auxLevel F cost e)) = 2 * cost := by
  filter_upwards [B.gain_spec, PairPremiumRegularity.active_eventually hF hc.le ha] with e he ha
  exact area23_eq_of_auxLevel he.2 hc ha

/-- The auxiliary branch preserves the actual outer-pair area. -/
theorem aux_area13_eventually (hF : 1 < F) (hc : 0 < cost)
    (ha : PairPremiumRegularity.Active F cost 1 3 eta) :
    ∀ᶠ e in 𝓝 eta, area13 F e (outerGain F cost e)
      (B.chart.aRoot (e, outerGain F cost e, B.aux e))
      (B.chart.bRoot (e, outerGain F cost e, B.aux e)) = 2 * cost := by
  filter_upwards [B.aux_spec, PairPremiumRegularity.active_eventually hF hc.le ha] with e he ha
  exact area13_eq_of_outerGain he.2 hc ha

end Branches

end ItoPort.ContactBranches
