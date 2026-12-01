import Switching.AdjacentHuberFamily

/-!
# Growth and calibrated jumps of the actual adjacent bias

These are deterministic properties of `AdjacentBias.barBias`, assembled
from the actual pair primitives. The hypotheses are their positive root
equations, or the existing canonical pair-band hypotheses for jump
calibration. No stochastic identity, attainment, or generator bound is
assumed. The finite exceptional set consists only of the original contacts.
-/

noncomputable section

namespace ItoPort.AdjacentBiasGrowth

open Switching Set Filter
open scoped BigOperators Topology ContDiff

variable {N : ℕ}
variable {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}

/-- All contacts of the actual pair primitives; repetitions are harmless. -/
def knots (u w : Fin N → ℝ) : Set ℝ := Set.range u ∪ Set.range w

theorem finite_knots (u w : Fin N → ℝ) : (knots u w).Finite :=
  (Set.finite_range u).union (Set.finite_range w)

theorem not_mem_knots_iff {x : ℝ} :
    x ∉ knots u w ↔ (∀ r, x ≠ u r) ∧ ∀ r, x ≠ w r := by
  simp only [knots, Set.mem_union, Set.mem_range, not_or, not_exists]
  constructor <;> rintro ⟨hu, hw⟩ <;> constructor
  · intro r
    exact Ne.symm (hu r)
  · intro r
    exact Ne.symm (hw r)
  · intro r
    exact Ne.symm (hu r)
  · intro r
    exact Ne.symm (hw r)

/-- A single slope and growth constant works for every label. -/
theorem uniform_bounds (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : Fin (N + 1)) (x : ℝ), 0 ≤ x →
      |deriv (AdjacentBias.barBias F eta cost level g u w k) x| ≤ K ∧
      |AdjacentBias.barBias F eta cost level g u w k x| ≤ K * (1 + x) := by
  classical
  choose C hC hc using AdjacentBias.barBias_bounds hF hr cost
  refine ⟨∑ k, C k, Finset.sum_nonneg (fun k _ => hC k), ?_⟩
  intro k x hx
  have hk : C k ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ k)
  exact ⟨(hc k x hx).1.trans hk,
    (hc k x hx).2.trans (mul_le_mul_of_nonneg_right hk (by linarith))⟩

/-- Explicit coefficient controlling either affine reward branch. -/
def rewardGrowth (eta label : ℝ) : ℝ := |eta * label| + label ^ 2 / 2

theorem rewardGrowth_nonneg (eta label : ℝ) : 0 ≤ rewardGrowth eta label :=
  add_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))

theorem reward_abs_le (eta label : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |GeneratorIdentity.reward eta label x| ≤ rewardGrowth eta label * (1 + x) := by
  have hq : 0 ≤ label ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  calc
    _ ≤ |eta * label| + |label ^ 2 * x / 2| := by
      simpa [GeneratorIdentity.reward] using abs_sub_le (eta * label) 0 (label ^ 2 * x / 2)
    _ = |eta * label| + (label ^ 2 / 2) * x := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hx) (by norm_num))]
      ring
    _ ≤ rewardGrowth eta label * (1 + x) := by
      dsimp [rewardGrowth]
      nlinarith [mul_nonneg (abs_nonneg (eta * label)) hx]

theorem gain_sub_reward_abs_le (eta label gain : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |gain - GeneratorIdentity.reward eta label x| ≤
      (|gain| + rewardGrowth eta label) * (1 + x) := by
  calc
    _ ≤ |gain| + |GeneratorIdentity.reward eta label x| := by
      simpa using abs_sub_le gain 0 (GeneratorIdentity.reward eta label x)
    _ ≤ |gain| + rewardGrowth eta label * (1 + x) :=
      add_le_add_right (reward_abs_le eta label hx) _
    _ ≤ (|gain| + rewardGrowth eta label) * (1 + x) := by
      nlinarith [mul_nonneg (abs_nonneg gain) hx]

def pairGeneratorGrowth (eta i j gain : ℝ) : ℝ :=
  |gain| + rewardGrowth eta i + rewardGrowth eta j

theorem pairGeneratorGrowth_nonneg (eta i j gain : ℝ) :
    0 ≤ pairGeneratorGrowth eta i j gain :=
  add_nonneg (add_nonneg (abs_nonneg _) (rewardGrowth_nonneg _ _))
    (rewardGrowth_nonneg _ _)

theorem primitive_generator_abs_le {i j gain r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = gain)
    (hx : 0 < x) (hxr : x ≠ r) :
    |GeneratorIdentity.generator F (ActivePairBias.primitive F eta i j gain r) x| ≤
      pairGeneratorGrowth eta i j gain * (1 + x) := by
  have hx1 : 0 ≤ 1 + x := by linarith
  rcases lt_or_gt_of_ne hxr with h | h
  · rw [ActivePairBias.generator_primitive_of_lt hF hr hroot hx h]
    exact (gain_sub_reward_abs_le eta j gain hx.le).trans
      (mul_le_mul_of_nonneg_right
        (by dsimp [pairGeneratorGrowth]; linarith [rewardGrowth_nonneg eta i]) hx1)
  · rw [ActivePairBias.generator_primitive_of_gt hF hr hroot h]
    exact (gain_sub_reward_abs_le eta i gain hx.le).trans
      (mul_le_mul_of_nonneg_right
        (by dsimp [pairGeneratorGrowth]; linarith [rewardGrowth_nonneg eta j]) hx1)

theorem component_generator_abs_le (hF : 1 < F)
    (hr : AdjacentBias.Roots F eta level g u w) {x : ℝ} (hx : 0 < x)
    (k : Fin (N + 1)) (r : Fin N) (hxu : x ≠ u r) (hxw : x ≠ w r) :
    |GeneratorIdentity.generator F (AdjacentBias.component F eta cost level g u w k r) x| ≤
      pairGeneratorGrowth eta (level r.castSucc) (level r.succ) (g r) * (1 + x) := by
  unfold AdjacentBias.component
  split_ifs
  · exact primitive_generator_abs_le hF (hr.upper_pos r) (hr.upper_root r) hx hxw
  · rw [ActivePairBias.generator_lowerBias]
    exact primitive_generator_abs_le hF (hr.lower_pos r) (hr.lower_root r) hx hxu

theorem chi_generator_abs_le (F label : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |GeneratorIdentity.generator F (AdjacentBias.chi label) x| ≤
      (label ^ 2 / 2) * (1 + x) := by
  have hq : 0 ≤ label ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have he : GeneratorIdentity.generator F (AdjacentBias.chi label) x =
      (label ^ 2 / 2) * (x - 1) := by
    rw [AdjacentBias.generator_chi F 0 label x]
    simp only [PairCost.meanReward, GeneratorIdentity.reward]
    ring
  rw [he, abs_mul, abs_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ hq
  calc
    |x - 1| ≤ |x| + |(1 : ℝ)| := by simpa using abs_sub_le x 0 1
    _ = 1 + x := by rw [abs_of_nonneg hx]; norm_num; ring

/-- Uniform across labels and independent of `x`; it controls both
branches even after an index-truncated policy freezes its last label. -/
def generatorGrowth (eta : ℝ) (level : Fin (N + 1) → ℝ) (g : Fin N → ℝ) : ℝ :=
  level 0 ^ 2 / 2 + ∑ r, (pairGeneratorGrowth eta (level r.castSucc) (level r.succ) (g r)
    + level r.castSucc ^ 2 / 2)

theorem generatorGrowth_nonneg (eta : ℝ) (level : Fin (N + 1) → ℝ) (g : Fin N → ℝ) :
    0 ≤ generatorGrowth eta level g := by
  apply add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
  exact Finset.sum_nonneg fun r _ =>
    add_nonneg (pairGeneratorGrowth_nonneg _ _ _ _) (div_nonneg (sq_nonneg _) (by norm_num))

theorem generator_abs_le (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    {x : ℝ} (hx : 0 < x) (hk : x ∉ knots u w) (k : Fin (N + 1)) :
    |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w k) x| ≤
      generatorGrowth eta level g * (1 + x) := by
  obtain ⟨hu, hw⟩ := not_mem_knots_iff.mp hk
  rw [AdjacentBias.barBias_generator_sum hF hr
    (fun r => AdjacentBias.component_twice_differentiable_away hF hr hx k r (hu r) (hw r))]
  calc
    _ ≤ |GeneratorIdentity.generator F (AdjacentBias.chi (level 0)) x| +
        ∑ r, |GeneratorIdentity.generator F (AdjacentBias.component F eta cost level g u w k r) x -
          GeneratorIdentity.generator F (AdjacentBias.chi (level r.castSucc)) x| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (level 0 ^ 2 / 2) * (1 + x) +
        ∑ r, (pairGeneratorGrowth eta (level r.castSucc) (level r.succ) (g r) +
          level r.castSucc ^ 2 / 2) * (1 + x) := by
      apply add_le_add (chi_generator_abs_le F _ hx.le)
      apply Finset.sum_le_sum
      intro r _
      calc
        _ ≤ |GeneratorIdentity.generator F (AdjacentBias.component F eta cost level g u w k r) x| +
            |GeneratorIdentity.generator F (AdjacentBias.chi (level r.castSucc)) x| := by
          simpa using abs_sub_le
            (GeneratorIdentity.generator F (AdjacentBias.component F eta cost level g u w k r) x) 0
            (GeneratorIdentity.generator F (AdjacentBias.chi (level r.castSucc)) x)
        _ ≤ pairGeneratorGrowth eta (level r.castSucc) (level r.succ) (g r) * (1 + x) +
            (level r.castSucc ^ 2 / 2) * (1 + x) :=
          add_le_add (component_generator_abs_le hF hr hx k r (hu r) (hw r))
            (chi_generator_abs_le F _ hx.le)
        _ = _ := by ring
    _ = generatorGrowth eta level g * (1 + x) := by
      rw [← Finset.sum_mul]
      dsimp [generatorGrowth]
      ring

/-- Genuine C2 regularity, rather than merely existence of two derivatives,
on either side of each primitive's root. -/
theorem primitive_C2_away {i j gain r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = gain)
    (hxr : x ≠ r) :
    ContDiffAt ℝ 2 (ActivePairBias.primitive F eta i j gain r) x := by
  have hd := (ActivePairBias.primitive_C1 hF hr hroot).differentiable one_ne_zero
  rcases lt_or_gt_of_ne hxr with h | h
  · have hc : ContDiffOn ℝ 2 (ActivePairBias.primitive F eta i j gain r) (Iio r) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨hd.differentiableOn, by simp, ?_⟩
      rw [ActivePairBias.primitive_deriv hF hr hroot]
      apply (ActivePairBias.entranceSlope_contDiff_one hF eta j gain).contDiffOn.congr
      intro y hy
      change y < r at hy
      simp only [ActivePairBias.slope, ite_eq_left (le_of_lt hy)]
    exact hc.contDiffAt (Iio_mem_nhds h)
  · have hc : ContDiffOn ℝ 2 (ActivePairBias.primitive F eta i j gain r) (Ioi r) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨hd.differentiableOn, by simp, ?_⟩
      rw [ActivePairBias.primitive_deriv hF hr hroot]
      apply ((ActivePairBias.tailSlope_contDiffOn_one hF eta i gain).mono
        (show Ioi r ⊆ Ioi (0 : ℝ) from fun y hy => hr.trans hy)).congr
      intro y hy
      change r < y at hy
      simp only [ActivePairBias.slope, ite_eq_right (not_le.mpr hy)]
    exact hc.contDiffAt (Ioi_mem_nhds h)

theorem component_C2_away (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    {x : ℝ} (k : Fin (N + 1)) (r : Fin N) (hxu : x ≠ u r) (hxw : x ≠ w r) :
    ContDiffAt ℝ 2 (AdjacentBias.component F eta cost level g u w k r) x := by
  unfold AdjacentBias.component
  split_ifs
  · exact primitive_C2_away hF (hr.upper_pos r) (hr.upper_root r) hxw
  · exact contDiffAt_const.add (primitive_C2_away hF (hr.lower_pos r) (hr.lower_root r) hxu)

theorem barBias_C2_away (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    {x : ℝ} (hk : x ∉ knots u w) (k : Fin (N + 1)) :
    ContDiffAt ℝ 2 (AdjacentBias.barBias F eta cost level g u w k) x := by
  obtain ⟨hu, hw⟩ := not_mem_knots_iff.mp hk
  have hchi (a : ℝ) : ContDiffAt ℝ 2 (AdjacentBias.chi a) x :=
    contDiffAt_const.mul contDiffAt_id
  exact (hchi _).add (ContDiffAt.sum fun r _ =>
    (component_C2_away hF hr k r (hu r) (hw r)).sub (hchi _))

/-- The actual biases are globally C1 and C2 off a finite set of contacts. -/
theorem finite_piecewise_C2 (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w) :
    (knots u w).Finite ∧ ∀ k : Fin (N + 1),
      ContDiff ℝ 1 (AdjacentBias.barBias F eta cost level g u w k) ∧
      ContDiffOn ℝ 2 (AdjacentBias.barBias F eta cost level g u w k) (knots u w)ᶜ :=
  ⟨finite_knots u w, fun k =>
    ⟨AdjacentBias.barBias_C1 hF hr cost k,
      fun _ hx => (barBias_C2_away hF hr hx k).contDiffWithinAt⟩⟩

theorem continuation_generator_eq (hF : 1 < F)
    (hr : AdjacentBias.Roots F eta level g u w) {x : ℝ} {k : Fin (N + 1)}
    (hx : 0 < x) (ha : AdjacentBias.ActiveAt u w k x) :
    GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x = AdjacentBias.gain eta level g :=
  AdjacentBias.generator_barBias_eq hF hr hx ha

/-- Switching up at the lower contact has exactly the charged bias jump. -/
theorem lower_contact_jump (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (r : Fin N) :
    AdjacentBias.barBias F eta cost level g u w r.succ (u r) -
      AdjacentBias.barBias F eta cost level g u w r.castSucc (u r) = cost := by
  rw [AdjacentBias.adjacent_difference]
  exact AdjacentHuberFamily.pairDifference_eq_cost hb r le_rfl

/-- Switching down at the upper contact has exactly the charged bias jump. -/
theorem upper_contact_jump (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (r : Fin N) :
    AdjacentBias.barBias F eta cost level g u w r.castSucc (w r) -
      AdjacentBias.barBias F eta cost level g u w r.succ (w r) = cost := by
  have h := AdjacentHuberFamily.pairDifference_eq_neg_cost hb r le_rfl
  change ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
    (g r) (u r) (w r) (w r) = -cost at h
  rw [← AdjacentBias.adjacent_difference] at h
  linarith

/-- Original separated canonical bands supply the equation on both
continuation labels inside each adjacent band. -/
theorem band_generator_eq (hF : 1 < F)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ}
    (hux : u r < x) (hxw : x < w r) :
    (GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.castSucc) x +
      GeneratorIdentity.reward eta (level r.castSucc) x = AdjacentBias.gain eta level g) ∧
    (GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.succ) x +
      GeneratorIdentity.reward eta (level r.succ) x = AdjacentBias.gain eta level g) :=
  AdjacentBias.generator_barBias_on_band hF hb.roots (fun r => (hb r).ordered) hsep r hux hxw

end ItoPort.AdjacentBiasGrowth
