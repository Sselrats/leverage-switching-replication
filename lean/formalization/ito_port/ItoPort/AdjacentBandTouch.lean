import ItoPort.CertifiedNNTransition
import ItoPort.CertifiedPairBrackets

/-!
# The first contact of actual adjacent bands

Cost ordering comes from the actual area equation and strict curve
monotonicity. Cost continuity comes from the actual value derivative.
No endpoint trajectory, derivative sign, or contact cost is assumed.
-/

noncomputable section
namespace ItoPort.AdjacentBandTouch
open Switching Set Filter
open scoped Topology
open PairPremiumRegularity

theorem value_lt_peak {F eta c i j : ℝ} (hF : 1 < F) (hc : 0 < c)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F c i j eta) :
    value F c i j eta < PairArea.curve F eta i j (PairArea.peak eta i j) := by
  have hs := roots_spec hF hc hi hij ha
  rw [← hs.2.2.2.1]
  exact PairArea.curve_strictMonoOn hF ha.1 hij (by linarith)
    ⟨hs.1.le, hs.2.1.le⟩ ⟨(PairArea.peak_pos ha.1 (by linarith)).le, le_rfl⟩ hs.2.1

/-- An actual active band remains active at every smaller positive cost. -/
theorem active_of_le_cost {F eta c d i j : ℝ} (hF : 1 < F) (hc : 0 < c)
    (hcd : c ≤ d) (hi : 0 ≤ i) (hij : i < j) (hd : Active F d i j eta) :
    Active F c i j eta := by
  have hdpos := hc.trans_le hcd
  have hs := roots_spec hF hdpos hi hij hd
  apply CertifiedPairBrackets.active_of_area_lower hF hd.1 hc hi hij hd.2
    (value_lt_peak hF hdpos hi hij hd)
  rw [hs.2.2.2.2.2]
  linarith

/-- The pair area equation orders actual optimal gains at distinct active costs. -/
theorem value_strictAnti_cost {F eta c d i j : ℝ} (hF : 1 < F)
    (hc : 0 < c) (hcd : c < d) (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F c i j eta) (hb : Active F d i j eta) :
    value F d i j eta < value F c i j eta := by
  have hsc := roots_spec hF hc hi hij ha
  have hsd := roots_spec hF (hc.trans hcd) hi hij hb
  by_contra hn
  have harea := (CertifiedPairBrackets.area_strictAntiOn hF ha.1 hi hij).antitoneOn
    ⟨ha.2, (value_lt_peak hF hc hi hij ha).le⟩
    ⟨hb.2, (value_lt_peak hF (hc.trans hcd) hi hij hb).le⟩ (le_of_not_gt hn)
  rw [hsc.2.2.2.2.2, hsd.2.2.2.2.2] at harea
  linarith

theorem lower_strictAnti_cost {F eta c d i j : ℝ} (hF : 1 < F)
    (hc : 0 < c) (hcd : c < d) (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F c i j eta) (hb : Active F d i j eta) :
    lower F d i j eta < lower F c i j eta := by
  have hsc := roots_spec hF hc hi hij ha
  have hsd := roots_spec hF (hc.trans hcd) hi hij hb
  have hv := value_strictAnti_cost hF hc hcd hi hij ha hb
  by_contra hn
  have h := (PairArea.curve_strictMonoOn hF ha.1 hij (by linarith)).monotoneOn
    ⟨hsc.1.le, hsc.2.1.le⟩ ⟨hsd.1.le, hsd.2.1.le⟩ (le_of_not_gt hn)
  rw [hsc.2.2.2.1, hsd.2.2.2.1] at h
  exact not_lt_of_ge h hv

theorem upper_strictMono_cost {F eta c d i j : ℝ} (hF : 1 < F)
    (hc : 0 < c) (hcd : c < d) (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F c i j eta) (hb : Active F d i j eta) :
    upper F c i j eta < upper F d i j eta := by
  have hsc := roots_spec hF hc hi hij ha
  have hsd := roots_spec hF (hc.trans hcd) hi hij hb
  have hv := value_strictAnti_cost hF hc hcd hi hij ha hb
  by_contra hn
  have h := (PairArea.curve_strictAntiOn hF ha.1 hij (by linarith)).antitoneOn
    hsd.2.2.1.le hsc.2.2.1.le (le_of_not_gt hn)
  rw [hsc.2.2.2.2.1, hsd.2.2.2.2.1] at h
  exact not_lt_of_ge h hv

theorem active_eventually_cost {F eta c i j : ℝ} (hF : 1 < F) (hc : 0 < c)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F c i j eta) :
    ∀ᶠ d in 𝓝 c, 0 < d ∧ Active F d i j eta := by
  have hv := (CertifiedNNTransition.pairValue_hasDerivAt hF hc hi hij ha).continuousAt
  have he := hv.eventually (eventually_gt_nhds ha.2)
  filter_upwards [eventually_gt_nhds hc, he] with d hd hval
  exact ⟨hd, ha.1, hval⟩

/-- Continuity in cost of the actual lower branch, including the midpoint-premium case. -/
theorem lower_continuousAt_cost {F eta c i j : ℝ} (hF : 1 < F) (hc : 0 < c)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F c i j eta) :
    ContinuousAt (fun d => lower F d i j eta) c := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hs := roots_spec hF hc hi hij ha
  have he := active_eventually_cost hF hc hi hij ha
  have hv := (CertifiedNNTransition.pairValue_hasDerivAt hF hc hi hij ha).continuousAt
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hz0 : z ≤ 0
    · filter_upwards [he] with d hd
      exact hz0.trans_lt (roots_spec hF hd.1 hi hij hd.2).1
    · have hzpos := lt_of_not_ge hz0
      have hzp := hz.trans hs.2.1
      have hG := PairArea.curve_strictMonoOn hF ha.1 hij hm
        ⟨hzpos.le, hzp.le⟩ ⟨hs.1.le, hs.2.1.le⟩ hz
      rw [hs.2.2.2.1] at hG
      have hcomp := hv.eventually (eventually_gt_nhds hG)
      filter_upwards [he, hcomp] with d hd hGd
      have hsd := roots_spec hF hd.1 hi hij hd.2
      by_contra hn
      have hmG := (PairArea.curve_strictMonoOn hF ha.1 hij hm).monotoneOn
        ⟨hsd.1.le, hsd.2.1.le⟩ ⟨hzpos.le, hzp.le⟩ (le_of_not_gt hn)
      rw [hsd.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGd
  · intro z hz
    obtain ⟨y, hry, hy⟩ := exists_between (lt_min hz hs.2.1)
    have hyz := (lt_min_iff.mp hy).1
    have hyp := (lt_min_iff.mp hy).2
    have hypos := hs.1.trans hry
    have hG := PairArea.curve_strictMonoOn hF ha.1 hij hm
      ⟨hs.1.le, hs.2.1.le⟩ ⟨hypos.le, hyp.le⟩ hry
    rw [hs.2.2.2.1] at hG
    have hcomp := hv.eventually (eventually_lt_nhds hG)
    filter_upwards [he, hcomp] with d hd hGd
    have hsd := roots_spec hF hd.1 hi hij hd.2
    have hdy : lower F d i j eta < y := by
      by_contra hn
      have hmG := (PairArea.curve_strictMonoOn hF ha.1 hij hm).monotoneOn
        ⟨hypos.le, hyp.le⟩ ⟨hsd.1.le, hsd.2.1.le⟩ (le_of_not_gt hn)
      rw [hsd.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGd
    exact hdy.trans hyz

/-- Continuity in cost of the actual upper branch. -/
theorem upper_continuousAt_cost {F eta c i j : ℝ} (hF : 1 < F) (hc : 0 < c)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F c i j eta) :
    ContinuousAt (fun d => upper F d i j eta) c := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hs := roots_spec hF hc hi hij ha
  have he := active_eventually_cost hF hc hi hij ha
  have hv := (CertifiedNNTransition.pairValue_hasDerivAt hF hc hi hij ha).continuousAt
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨y, hy, hyr⟩ := exists_between (max_lt hz hs.2.2.1)
    have hzy := (max_lt_iff.mp hy).1
    have hpy := (max_lt_iff.mp hy).2
    have hG := PairArea.curve_strictAntiOn hF ha.1 hij hm hpy.le hs.2.2.1.le hyr
    rw [hs.2.2.2.2.1] at hG
    have hcomp := hv.eventually (eventually_lt_nhds hG)
    filter_upwards [he, hcomp] with d hd hGd
    have hsd := roots_spec hF hd.1 hi hij hd.2
    have hyd : y < upper F d i j eta := by
      by_contra hn
      have hmG := (PairArea.curve_strictAntiOn hF ha.1 hij hm).antitoneOn
        hsd.2.2.1.le hpy.le (le_of_not_gt hn)
      rw [hsd.2.2.2.2.1] at hmG
      exact not_lt_of_ge hmG hGd
    exact hzy.trans hyd
  · intro z hz
    have hpz := hs.2.2.1.trans hz
    have hG := PairArea.curve_strictAntiOn hF ha.1 hij hm hs.2.2.1.le hpz.le hz
    rw [hs.2.2.2.2.1] at hG
    have hcomp := hv.eventually (eventually_gt_nhds hG)
    filter_upwards [he, hcomp] with d hd hGd
    have hsd := roots_spec hF hd.1 hi hij hd.2
    by_contra hn
    have hmG := (PairArea.curve_strictAntiOn hF ha.1 hij hm).antitoneOn
      hpz.le hsd.2.2.1.le (le_of_not_gt hn)
    rw [hsd.2.2.2.2.1] at hmG
    exact not_lt_of_ge hmG hGd

/-- Positive means separated adjacent open bands; negative means overlap. -/
def gap (F eta c : ℝ) : ℝ := lower F c 1 2 eta - upper F c 2 3 eta

def BothActive (F eta c : ℝ) : Prop :=
  0 < c ∧ Active F c 1 2 eta ∧ Active F c 2 3 eta

theorem gap_continuousAt {F eta c : ℝ} (hF : 1 < F) (ha : BothActive F eta c) :
    ContinuousAt (gap F eta) c :=
  (lower_continuousAt_cost hF ha.1 (by norm_num) (by norm_num) ha.2.1).sub
    (upper_continuousAt_cost hF ha.1 (by norm_num) (by norm_num) ha.2.2)

theorem gap_strictAntiOn {F eta : ℝ} (hF : 1 < F) :
    StrictAntiOn (gap F eta) {c | BothActive F eta c} := by
  intro c hc d hd hcd
  have hl := lower_strictAnti_cost hF hc.1 hcd (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) hc.2.1 hd.2.1
  have hu := upper_strictMono_cost hF hc.1 hcd (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 3) hc.2.2 hd.2.2
  exact sub_lt_sub hl hu

/-- Any certified sign change isolates the only meeting among all active costs. -/
theorem exists_unique_touch {F eta L H : ℝ} (hF : 1 < F) (hLH : L < H)
    (ha : ∀ c ∈ Icc L H, BothActive F eta c)
    (hleft : 0 < gap F eta L) (hright : gap F eta H < 0) :
    ∃ c ∈ Ioo L H, BothActive F eta c ∧ gap F eta c = 0 ∧
      ∀ d, BothActive F eta d → (gap F eta d = 0 ↔ d = c) := by
  have hcont : ContinuousOn (gap F eta) (Icc L H) :=
    fun c hc => (gap_continuousAt hF (ha c hc)).continuousWithinAt
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hLH.le hcont ⟨hright.le, hleft.le⟩
  have hLc : L < c := lt_of_le_of_ne hc.1 (by
    intro heq
    exact hleft.ne' (by simpa only [← heq] using he))
  have hcH : c < H := lt_of_le_of_ne hc.2 (by
    intro heq
    exact hright.ne (by simpa only [heq] using he))
  refine ⟨c, ⟨hLc, hcH⟩, ha c hc, he, ?_⟩
  intro d hd
  constructor
  · intro hz
    exact (gap_strictAntiOn hF).injOn hd (ha c hc) (hz.trans he.symm)
  · rintro rfl
    exact he

end ItoPort.AdjacentBandTouch
