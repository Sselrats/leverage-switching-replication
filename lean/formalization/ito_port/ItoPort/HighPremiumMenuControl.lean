import ItoPort.ActualControlRates
import ItoPort.ControlMenuMonotonicity
import Switching.PairPremiumRegularity

/-! # Every finite cost leaves a high-premium ordered menu active

Choose a best holding among the nonlowest labels. At or above the first
midpoint it is also a best holding of the entire menu. Its pair with the
lowest label is in the all-cost active regime, and embedding that actual
pair control proves strict activity of the entire menu on the same basis.
-/

noncomputable section
namespace ItoPort.HighPremiumMenuControl
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

theorem exists_nonlowest_maximizer {N : ℕ} {level : Fin (N + 2) → ℝ} {eta : ℝ}
    (hlevel : StrictMono level) (hpremium : (level 0 + level 1) / 2 ≤ eta) :
    ∃ j : Fin (N + 2), 0 < j ∧
      (∀ i, PairCost.meanReward eta (level i) ≤ PairCost.meanReward eta (level j)) ∧
      (level 0 + level j) / 2 ≤ eta := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
    (fun k => PairCost.meanReward eta (level k.succ)) Finset.univ_nonempty
  have h01 : level 0 < level 1 := hlevel (by norm_num)
  have hzero : PairCost.meanReward eta (level 0) ≤ PairCost.meanReward eta (level 1) := by
    have he := HighPremiumArea.max_meanReward_eq_right h01 hpremium
    rw [← he]
    exact le_max_left _ _
  have hmax : ∀ i, PairCost.meanReward eta (level i) ≤ PairCost.meanReward eta (level k.succ) := by
    intro i
    refine Fin.cases ?_ (fun q => hk q (Finset.mem_univ q)) i
    exact hzero.trans (by simpa using hk 0 (Finset.mem_univ 0))
  have h0k : (0 : Fin (N + 2)) < k.succ := Fin.succ_pos k
  have hdiff : 0 ≤ (level k.succ - level 0) * (eta - (level 0 + level k.succ) / 2) := by
    rw [← PairCost.meanReward_sub]
    exact sub_nonneg.mpr (hmax 0)
  have hm : (level 0 + level k.succ) / 2 ≤ eta := by
    have hh := (mul_nonneg_iff_of_pos_left (sub_pos.mpr (hlevel h0k))).mp hdiff
    linarith
  exact ⟨k.succ, h0k, hmax, hm⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The actual full-menu value strictly exceeds a literal best holding. -/
theorem exists_best_holding_lt_value {N : ℕ} {level : Fin (N + 2) → ℝ} {eta cost : ℝ}
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hpremium : (level 0 + level 1) / 2 ≤ eta) (hc : 0 < cost)
    (initial : Fin (N + 2)) :
    ∃ j : Fin (N + 2), (∀ i, PairCost.meanReward eta (level i) ≤ PairCost.meanReward eta (level j)) ∧
      (PairCost.meanReward eta (level j) : EReal) <
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial := by
  classical
  obtain ⟨j, hj, hmax, hm⟩ := exists_nonlowest_maximizer hlevel hpremium
  have heta : 0 < eta := by
    have h01 := hlevel (show (0 : Fin (N + 2)) < 1 by norm_num)
    have h0 := hnonneg 0
    linarith
  have ha := PairPremiumRegularity.active_of_high_premium hF hc heta (hnonneg 0) (hlevel hj) hm
  have hstrict : PairCost.meanReward eta (level j) <
      PairPremiumRegularity.value F cost (level 0) (level j) eta :=
    (le_max_right _ _).trans_lt ha.2
  let e : Fin 2 → Fin (N + 2) := ![0, j]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have : (0 : Fin (N + 2)) = j := hab
      exact False.elim (hj.ne this)
    · have : j = (0 : Fin (N + 2)) := hab
      exact False.elim (hj.ne' this)
    · rfl
  have hl : ∀ a, level (e a) = PairBandValue.levels (level 0) (level j) a := by
    intro a
    fin_cases a <;> rfl
  have hinc := ControlMenuMonotonicity.value_le_of_injective (𝓕 := 𝓕) S
    (PairBandValue.levels (level 0) (level j)) (fun _ => 0) level (fun _ => 0)
    eta cost hc.le e he hl (fun _ => rfl) (0 : Fin 2) initial
  rw [ActualControlRates.pair_value_eq_measure hBF hcont hnull F x hF hx heta
    (hnonneg 0) (hlevel hj) hc] at hinc
  refine ⟨j, hmax, lt_of_lt_of_le ?_ hinc⟩
  exact_mod_cast hstrict

/-- Literal maximum holding reward, including the first-midpoint equality case. -/
theorem bestHolding_lt_value {N : ℕ} {level : Fin (N + 2) → ℝ} {eta cost : ℝ}
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hpremium : (level 0 + level 1) / 2 ≤ eta) (hc : 0 < cost)
    (initial : Fin (N + 2)) :
    (⨆ i, (PairCost.meanReward eta (level i) : EReal)) <
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial := by
  obtain ⟨j, hmax, hj⟩ := exists_best_holding_lt_value hBF hcont hnull F x hF hx
    hnonneg hlevel hpremium hc initial
  apply lt_of_le_of_lt (iSup_le (fun i => ?_)) hj
  exact_mod_cast hmax i

end ItoPort.HighPremiumMenuControl
