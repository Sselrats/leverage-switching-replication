import Switching.PairPremiumRegularity

/-!
# Actual pair-value separation needed by canonical deletion

An active outer pair whose value dominates the left pair strictly exceeds
the middle label's permanent reward. Both values are the actual balanced-
measure suprema. This is only the initial scalar step of the least-majorant
lemma; no majorant existence, contact geometry, or deletion criterion is claimed.
-/
noncomputable section
namespace ItoPort.CanonicalDeletionSetup
open Switching

/-- Actual D <= 0 and outer activity imply the strict middle-reward gap.
The high-premium branch uses the proved active left-pair value, including
premium exactly at the left midpoint and D exactly zero. -/
theorem middle_mean_lt_outer_value {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i)
    (houter : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    PairCost.meanReward eta i < PairPremiumRegularity.value F cost r j eta := by
  by_cases hm : eta < (r + i) / 2
  · have hmean : PairCost.meanReward eta i < PairCost.meanReward eta r := by
      have he : PairCost.meanReward eta r - PairCost.meanReward eta i =
          (i - r) * ((r + i) / 2 - eta) := by
        unfold PairCost.meanReward
        ring
      have hp := mul_pos (sub_pos.mpr hri) (sub_pos.mpr hm)
      linarith
    exact hmean.trans ((le_max_left _ _).trans_lt houter.2)
  · have hleft := PairPremiumRegularity.active_of_high_premium hF hc houter.1 hr hri
      (le_of_not_gt hm)
    exact ((le_max_right _ _).trans_lt hleft.2).trans_le (sub_nonpos.mp hD)

/-- The low-premium outer activity premise is discharged by its actual
critical-cost inequality, without assuming the desired reward separation. -/
theorem middle_mean_lt_outer_value_of_low_cost {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (heta : 0 < eta) (hr : 0 ≤ r)
    (hri : r < i) (hrj : r < j) (hm : eta < (r + j) / 2)
    (hbelow : cost < PairCost.gammaCost F eta r j)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    PairCost.meanReward eta i < PairPremiumRegularity.value F cost r j eta :=
  middle_mean_lt_outer_value hF hc hr hri
    (PairPremiumRegularity.active_of_low_premium hF hc heta hrj hm hbelow) hD

end ItoPort.CanonicalDeletionSetup
