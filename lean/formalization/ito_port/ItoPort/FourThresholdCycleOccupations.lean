import ItoPort.FourThresholdOccupationPath
import ItoPort.FourThresholdCycleRotation

/-! # Literal mode occupations during the a-start four-threshold cycle

The policy starts in mode two at a. Its first beta hit enters mode zero,
and its next actual intervention is the return to a. Consequently the low
mode is occupied exactly on the final downward leg, the high occupation is
unchanged after beta, and the middle occupation is the remainder of the
first upward passage. These identities are derived from the actual history.
-/

noncomputable section
namespace ItoPort.FourThresholdCycleOccupations
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (gamma a zeta beta : ℝ)

def rate (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (k : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω = k then 1 else 0

def occupation (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (k : Fin 3) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in 0..(T : ℝ), rate X gamma a zeta beta k t.toNNReal ω

theorem rate_intervalIntegrable (k : Fin 3) (ω : Ω) (l u : ℝ) :
    IntervalIntegrable (fun t : ℝ => rate X gamma a zeta beta k t.toNNReal ω) volume l u := by
  have hs : MeasurableSet {t | FourThresholdPolicy.process X gamma a zeta beta
      (fun _ => 2) t ω = k} :=
    FourThresholdOccupationPath.process_measurable gamma a zeta beta (fun _ => 2) ω
      (measurableSet_singleton k)
  have hm : Measurable (fun t => rate X gamma a zeta beta k t ω) :=
    Measurable.ite hs measurable_const measurable_const
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l u).mono_fun'
  · exact (hm.comp measurable_real_toNNReal).aestronglyMeasurable
  · exact ae_of_all _ fun t => by dsimp only [rate]; split_ifs <;> norm_num

theorem high_eq (T : ℝ≥0) (ω : Ω) :
    occupation X gamma a zeta beta 2 T ω =
      FourThresholdOccupationPath.occupation X gamma a zeta beta (fun _ => 2) T ω := rfl

theorem partition (T : ℝ≥0) (ω : Ω) :
    occupation X gamma a zeta beta 0 T ω + occupation X gamma a zeta beta 1 T ω +
      occupation X gamma a zeta beta 2 T ω = (T : ℝ) := by
  unfold occupation
  rw [← intervalIntegral.integral_add (rate_intervalIntegrable gamma a zeta beta 0 ω 0 T)
      (rate_intervalIntegrable gamma a zeta beta 1 ω 0 T),
    ← intervalIntegral.integral_add
      ((rate_intervalIntegrable gamma a zeta beta 0 ω 0 T).add
        (rate_intervalIntegrable gamma a zeta beta 1 ω 0 T))
      (rate_intervalIntegrable gamma a zeta beta 2 ω 0 T)]
  have he : (fun t : ℝ => rate X gamma a zeta beta 0 t.toNNReal ω +
      rate X gamma a zeta beta 1 t.toNNReal ω + rate X gamma a zeta beta 2 t.toNNReal ω) =
      fun _ => (1 : ℝ) := by
    funext t
    unfold rate
    generalize FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t.toNNReal ω = k
    fin_cases k <;> norm_num
  rw [he]
  simp

local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => (2 : Fin 3))
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => (2 : Fin 3))

theorem no_low_before_upper
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {t : ℝ≥0}
    (hbefore : (t : WithTop ℝ≥0) < FourThresholdCycleRotation.upperTime X beta ω) :
    FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω ≠ 0 := by
  intro hl
  let n := SwitchingCount.count τ t ω
  have hlabel : ι n ω = 0 := hl
  have hn : 1 ≤ n := by
    by_contra hn
    have hz : n = 0 := by omega
    rw [hz, FourThresholdPolicy.labels_zero] at hlabel
    norm_num at hlabel
  have hle : τ n ω ≤ (t : WithTop ℝ≥0) :=
    (FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta (fun _ => 2)
      hga haz hzb hX t ω n).mpr le_rfl
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have htr := FourThresholdPolicy.switch_transition gamma a zeta beta (fun _ => 2)
    hga haz hzb hX (show τ (m+1) ω = (s : WithTop ℝ≥0) by simpa only [hm] using hs.symm)
  have hlabel' : ι (m + 1) ω = 0 := by simpa only [hm] using hlabel
  rw [hlabel'] at htr
  have hstate := FourThresholdCyclePath.transition_to_zero htr
  have hupper : FourThresholdCycleRotation.upperTime X beta ω ≤ (s : WithTop ℝ≥0) :=
    (ThresholdHittingPolicy.hitAfterStopping_le_iff isClosed_singleton hX
      (fun _ => (0 : ℝ≥0)) s ω).mpr
      ⟨s, WithTop.coe_le_coe.mpr bot_le, le_rfl, hstate⟩
  exact (not_lt_of_ge (hupper.trans (hs ▸ hle))) hbefore

theorem low_between_upper_return
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {U R t : ℝ≥0}
    (hU : FourThresholdCycleRotation.upperTime X beta ω = (U : WithTop ℝ≥0))
    (hR : FourThresholdCycleRotation.returnTime X a beta ω = (R : WithTop ℝ≥0))
    (hUt : U ≤ t) (htR : t < R) :
    FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω = 0 := by
  obtain ⟨_, htime, hlabel⟩ := FourThresholdCycleRotation.upper_is_actual_intervention
    gamma a zeta beta hga haz hzb hX hinit hU
  obtain ⟨hnext, _⟩ := FourThresholdCycleRotation.return_is_next_intervention
    gamma a zeta beta hga haz hzb hX hinit hU
  have hp := FourThresholdOccupationPath.process_between gamma a zeta beta (fun _ => 2)
    hga haz hzb hX (t := t)
    (by rw [htime]; exact WithTop.coe_le_coe.mpr hUt)
    (by rw [hnext, hR]; exact WithTop.coe_lt_coe.mpr htR)
  exact hp.trans hlabel

theorem cycle_occupations
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {U R : ℝ≥0}
    (hU : FourThresholdCycleRotation.upperTime X beta ω = (U : WithTop ℝ≥0))
    (hR : FourThresholdCycleRotation.returnTime X a beta ω = (R : WithTop ℝ≥0)) :
    occupation X gamma a zeta beta 0 R ω = (R : ℝ) - U ∧
    occupation X gamma a zeta beta 1 R ω = (U : ℝ) -
      FourThresholdOccupationPath.occupation X gamma a zeta beta (fun _ => 2) U ω ∧
    occupation X gamma a zeta beta 2 R ω =
      FourThresholdOccupationPath.occupation X gamma a zeta beta (fun _ => 2) U ω := by
  have hUR : U ≤ R := by
    apply WithTop.coe_le_coe.mp
    rw [← hU, ← hR]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping {a}
      (FourThresholdCycleRotation.upperTime X beta) ω
  have hzero : occupation X gamma a zeta beta 0 U ω = 0 := by
    unfold occupation
    have he : (∫ t in 0..(U : ℝ), rate X gamma a zeta beta 0 t.toNNReal ω) =
        ∫ _ in 0..(U : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le U.coe_nonneg
      intro t ht
      have htu : t.toNNReal < U := by
        exact_mod_cast (show (t.toNNReal : ℝ) < (U : ℝ) by
          rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)
      have hp := no_low_before_upper gamma a zeta beta hga haz hzb hX
        (t := t.toNNReal) (by rw [hU]; exact WithTop.coe_lt_coe.mpr htu)
      simp only [rate, ite_eq_right hp]
    rw [he]
    simp
  have htail (k : Fin 3) :
      (∫ t in (U : ℝ)..(R : ℝ), rate X gamma a zeta beta k t.toNNReal ω) =
        if k = 0 then (R : ℝ) - U else 0 := by
    have he : (∫ t in (U : ℝ)..(R : ℝ), rate X gamma a zeta beta k t.toNNReal ω) =
        ∫ _ in (U : ℝ)..(R : ℝ), (if k = 0 then (1 : ℝ) else 0) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (show (U : ℝ) ≤ R by exact_mod_cast hUR)
      intro t ht
      have ht0 : 0 ≤ t := U.coe_nonneg.trans ht.1.le
      have hUt : U ≤ t.toNNReal := by
        exact_mod_cast (show (U : ℝ) ≤ (t.toNNReal : ℝ) by
          rw [Real.coe_toNNReal _ ht0]; exact ht.1.le)
      have htR : t.toNNReal < R := by
        exact_mod_cast (show (t.toNNReal : ℝ) < (R : ℝ) by
          rw [Real.coe_toNNReal _ ht0]; exact ht.2)
      have hp := low_between_upper_return gamma a zeta beta hga haz hzb hX hinit hU hR hUt htR
      simp only [rate, hp, eq_comm (a := (0 : Fin 3)) (b := k)]
    rw [he, intervalIntegral.integral_const]
    split_ifs <;> simp
  have hadd (k : Fin 3) : occupation X gamma a zeta beta k R ω =
      occupation X gamma a zeta beta k U ω +
        ∫ t in (U : ℝ)..(R : ℝ), rate X gamma a zeta beta k t.toNNReal ω :=
    (intervalIntegral.integral_add_adjacent_intervals
      (rate_intervalIntegrable gamma a zeta beta k ω 0 U)
      (rate_intervalIntegrable gamma a zeta beta k ω U R)).symm
  have hlow : occupation X gamma a zeta beta 0 R ω = (R : ℝ) - U := by
    rw [hadd, hzero, htail]
    simp
  have hhigh : occupation X gamma a zeta beta 2 R ω =
      FourThresholdOccupationPath.occupation X gamma a zeta beta (fun _ => 2) U ω := by
    rw [hadd, htail, high_eq]
    norm_num
  refine ⟨hlow, ?_, hhigh⟩
  have hp := partition (X := X) gamma a zeta beta R ω
  rw [hlow, hhigh] at hp
  linarith

end ItoPort.FourThresholdCycleOccupations
