import ItoPort.PathCyclePoisson
import ItoPort.RelaxedFourThresholdPolicy
import ItoPort.CIRSwitchingIto
import Switching.ContactArea

/-!
# Actual entrance-regular clock for the nonreflected three-phase policy

For gamma = 0, positive CIR paths have only the transitions 0 -> 2 at a,
2 -> 1 at zeta, and 1 -> 0 at beta. The two upward phases share an actual
entrance-regular primitive, with different constants. The downward phase is
tail regular. All three generators equal -1 on their holding regions, and
only entry into mode 1 has a nonzero clock jump, exactly E(beta)-E(a).

The globally C1 bounded-slope extensions are the existing actual integral
primitives from PathCyclePoisson. No recurrence, expected duration, entry
frequency, or stochastic clock identity is assumed here.
-/

noncomputable section
namespace ItoPort.CanonicalEntranceClock
open Switching Set Filter MeasureTheory
open scoped Topology

def up (F beta : ℝ) : ℝ → ℝ := PathCyclePoisson.upBias F 0 0 (-1) beta
def down (F a : ℝ) : ℝ → ℝ := PathCyclePoisson.downBias F 0 0 (-1) a

def offset (F a beta t : ℝ) : ℝ := down F a t - up F beta t

def bias (F a beta : ℝ) : Fin 3 → ℝ → ℝ :=
  ![down F a, fun x => offset F a beta beta + up F beta x,
    fun x => offset F a beta a + up F beta x]

def entryDuration (F a beta : ℝ) : ℝ := ContactArea.E F beta - ContactArea.E F a

/-- The primitive difference is the actual scale increment on [a,beta]. -/
theorem offset_span {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ beta) :
    offset F a beta beta - offset F a beta a = entryDuration F a beta := by
  have hd := PathCyclePoisson.downSlope_continuous hF ha 0 0 (-1)
  have hu := PathCyclePoisson.upSlope_continuous hF 0 0 (-1) beta
  have hD : down F a beta - down F a a =
      ∫ x in a..beta, PathCyclePoisson.downSlope F 0 0 (-1) a x := by
    unfold down PathCyclePoisson.downBias
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable 0 a) (hd.intervalIntegrable a beta)]
    ring
  have hU : up F beta beta - up F beta a =
      ∫ x in a..beta, PathCyclePoisson.upSlope F 0 0 (-1) beta x := by
    unfold up PathCyclePoisson.upBias
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable 0 a) (hu.intervalIntegrable a beta)]
    ring
  have hform : offset F a beta beta - offset F a beta a =
      (down F a beta - down F a a) - (up F beta beta - up F beta a) := by
    unfold offset
    ring
  rw [hform, hD, hU, ← intervalIntegral.integral_sub
    (hd.intervalIntegrable a beta) (hu.intervalIntegrable a beta)]
  rw [entryDuration, ContactArea.E_sub_eq_duration hF ha (ha.trans_le hab)]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc a beta := uIcc_of_le hab ▸ hx
  have hx0 : 0 < x := ha.trans_le hx'.1
  change PathCyclePoisson.downSlope F 0 0 (-1) a x -
    PathCyclePoisson.upSlope F 0 0 (-1) beta x = (GreenPoisson.flux F x)⁻¹
  rw [PathCyclePoisson.downSlope_eq hx'.1, PathCyclePoisson.upSlope_eq hx0.le hx'.2]
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx0
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  simp only [ActivePairBias.tailSlope, ActivePairBias.entranceSlope, PairCost.meanReward]
  norm_num
  rw [← ht]
  unfold GreenPoisson.downwardDensity
  have hq := (GreenPoisson.flux_pos hF hx0).ne'
  field_simp
  ring

theorem entryDuration_pos {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a < beta) :
    0 < entryDuration F a beta := by
  rw [entryDuration, ContactArea.E_sub_eq_duration hF ha (ha.trans hab)]
  exact CycleNumerator.duration_pos hF ha hab

theorem bias_C1 {F a : ℝ} (hF : 1 < F) (ha : 0 < a) (beta : ℝ) (k : Fin 3) :
    ContDiff ℝ 1 (bias F a beta k) := by
  fin_cases k
  · exact PathCyclePoisson.downBias_C1 hF ha 0 0 (-1)
  · exact contDiff_const.add (PathCyclePoisson.upBias_C1 hF 0 0 (-1) beta)
  · exact contDiff_const.add (PathCyclePoisson.upBias_C1 hF 0 0 (-1) beta)

def knot (a beta : ℝ) : Fin 3 → ℝ := ![a, beta, beta]

theorem bias_C2At {F a beta x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (k : Fin 3) (hx : 0 < x) (hne : x ≠ knot a beta k) :
    ContDiffAt ℝ 2 (bias F a beta k) x := by
  fin_cases k
  · exact PathCyclePoisson.downBias_C2At hF ha hne 0 0 (-1)
  · exact contDiffAt_const.add (PathCyclePoisson.upBias_C2At hF hx hne 0 0 (-1))
  · exact contDiffAt_const.add (PathCyclePoisson.upBias_C2At hF hx hne 0 0 (-1))

theorem holding_generator {F a zeta beta x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hzb : zeta < beta) (k : Fin 3) (hx : 0 < x)
    (hh : FourThresholdPolicy.ContinuationOpen 0 a zeta beta k x) :
    GeneratorIdentity.generator F (bias F a beta k) x = -1 := by
  fin_cases k
  · simpa [GeneratorIdentity.reward, bias, down] using
      PathCyclePoisson.generator_downBias hF ha (hh.1 rfl) 0 0 (-1)
  · change GeneratorIdentity.generator F (fun y => offset F a beta beta + up F beta y) x = _
    rw [GeneratorIntegrability.generator_const_add]
    simpa [GeneratorIdentity.reward, up] using
      PathCyclePoisson.generator_upBias hF hx (hh.2.1 rfl).2 0 0 (-1)
  · change GeneratorIdentity.generator F (fun y => offset F a beta a + up F beta y) x = _
    rw [GeneratorIntegrability.generator_const_add]
    simpa [GeneratorIdentity.reward, up] using
      PathCyclePoisson.generator_upBias hF hx ((hh.2.2 rfl).trans hzb) 0 0 (-1)

/-- Positivity excludes the nominal exit at zero; it is not assigned an
artificially calibrated jump. -/
theorem transition_jump {F a zeta beta x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a < beta) {k l : Fin 3} (hx : 0 < x)
    (ht : FourThresholdPolicy.Transition 0 a zeta beta k l x) :
    bias F a beta l x - bias F a beta k x =
      if k = 2 ∧ l = 1 then entryDuration F a beta else 0 := by
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [bias, offset]
  · change offset F a beta beta + up F beta x -
      (offset F a beta a + up F beta x) = entryDuration F a beta
    have hs := offset_span hF ha hab.le
    linarith
  · exact (lt_irrefl (0 : ℝ) hx).elim
  · simp [bias, offset]

theorem transition_jump_to_one {F a zeta beta x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a < beta) {k l : Fin 3} (hx : 0 < x)
    (ht : FourThresholdPolicy.Transition 0 a zeta beta k l x) :
    bias F a beta l x - bias F a beta k x =
      if l = 1 then entryDuration F a beta else 0 := by
  rw [transition_jump hF ha hab hx ht]
  rcases ht with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp

private theorem const_add_bounds {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, |deriv f x| ≤ K ∧ |f x| ≤ K * |x|) (c : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv (fun y => c + f y) x| ≤ L ∧
      |c + f x| ≤ L * (1 + |x|) := by
  refine ⟨K + |c|, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [deriv_const_add']
    exact (hb x).1.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hh := abs_add_le c (f x)
    nlinarith [(hb x).2, abs_nonneg c, abs_nonneg x,
      mul_nonneg (abs_nonneg c) (abs_nonneg x)]

theorem bias_bounds {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 ≤ beta)
    (k : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (bias F a beta k) x| ≤ K ∧
      |bias F a beta k x| ≤ K * (1 + |x|) := by
  fin_cases k
  · obtain ⟨K, hK, h⟩ := PathCyclePoisson.downBias_bounds hF ha 0 0 (-1)
    refine ⟨K, hK, fun x => ⟨(h x).1, ?_⟩⟩
    change |down F a x| ≤ _
    exact (h x).2.trans (by nlinarith)
  · obtain ⟨K, hK, h⟩ := PathCyclePoisson.upBias_bounds hF hb 0 0 (-1)
    exact const_add_bounds hK h (offset F a beta beta)
  · obtain ⟨K, hK, h⟩ := PathCyclePoisson.upBias_bounds hF hb 0 0 (-1)
    exact const_add_bounds hK h (offset F a beta a)

theorem bias_uniform_bounds {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 ≤ beta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k x, |deriv (bias F a beta k) x| ≤ K ∧
      |bias F a beta k x| ≤ K * (1 + |x|) := by
  choose K hK h using bias_bounds hF ha hb
  refine ⟨∑ k, K k, Finset.sum_nonneg (fun k _ => hK k), fun k x => ?_⟩
  have hk : K k ≤ ∑ l, K l := Finset.single_le_sum (fun l _ => hK l) (Finset.mem_univ k)
  exact ⟨(h k x).1.trans hk,
    (h k x).2.trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩

theorem generator_branches {F a beta x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (k : Fin 3) (hx : 0 < x) (hne : x ≠ knot a beta k) :
    GeneratorIdentity.generator F (bias F a beta k) x = -1 ∨
      GeneratorIdentity.generator F (bias F a beta k) x =
        (1 - x) * deriv (bias F a beta k) x := by
  fin_cases k
  · change x ≠ a at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      change GeneratorIdentity.generator F (down F a) x = (1 - x) * deriv (down F a) x
      unfold GeneratorIdentity.generator down
      rw [(PathCyclePoisson.downBias_second_zero_of_lt hF ha hlt 0 0 (-1)).deriv]
      ring
    · left
      simpa [GeneratorIdentity.reward, bias, down] using
        PathCyclePoisson.generator_downBias hF ha hgt 0 0 (-1)
  · change x ≠ beta at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      change GeneratorIdentity.generator F (fun y => offset F a beta beta + up F beta y) x = _
      rw [GeneratorIntegrability.generator_const_add]
      simpa [GeneratorIdentity.reward, up] using PathCyclePoisson.generator_upBias hF hx hlt 0 0 (-1)
    · right
      change GeneratorIdentity.generator F (bias F a beta 1) x =
        (1 - x) * deriv (bias F a beta 1) x
      have hd : deriv (bias F a beta 1) = deriv (up F beta) := deriv_const_add' _
      unfold GeneratorIdentity.generator
      rw [hd]
      dsimp only [up]
      rw [(PathCyclePoisson.upBias_second_zero_of_gt hF hgt 0 0 (-1)).deriv]
      ring
  · change x ≠ beta at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      change GeneratorIdentity.generator F (fun y => offset F a beta a + up F beta y) x = _
      rw [GeneratorIntegrability.generator_const_add]
      simpa [GeneratorIdentity.reward, up] using PathCyclePoisson.generator_upBias hF hx hlt 0 0 (-1)
    · right
      change GeneratorIdentity.generator F (bias F a beta 2) x =
        (1 - x) * deriv (bias F a beta 2) x
      have hd : deriv (bias F a beta 2) = deriv (up F beta) := deriv_const_add' _
      unfold GeneratorIdentity.generator
      rw [hd]
      dsimp only [up]
      rw [(PathCyclePoisson.upBias_second_zero_of_gt hF hgt 0 0 (-1)).deriv]
      ring

theorem bias_generator_bound {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 ≤ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, 0 < x → x ≠ knot a beta k →
      |GeneratorIdentity.generator F (bias F a beta k) x| ≤ C * (1 + x) := by
  obtain ⟨K, hK, h⟩ := bias_uniform_bounds hF ha hb
  refine ⟨max 1 K, le_trans zero_le_one (le_max_left _ _), fun k x hx hne => ?_⟩
  rcases generator_branches hF ha k hx hne with hi | ho
  · rw [hi]
    have hC := le_max_left (1 : ℝ) K
    have hCx := mul_nonneg (le_trans zero_le_one hC) hx.le
    norm_num only [abs_neg, abs_one]
    nlinarith
  · rw [ho, abs_mul]
    have hx' : |1 - x| ≤ 1 + x := by
      simpa only [abs_one, abs_of_pos hx] using abs_sub (1 : ℝ) x
    calc
      _ ≤ (1 + x) * K := mul_le_mul hx' (h k x).1 (abs_nonneg _) (by positivity)
      _ ≤ max 1 K * (1 + x) := by nlinarith [le_max_right (1 : ℝ) K]

/-- All regularity fields needed by the actual CIR switching Itô theorem
are proved for these explicit entrance/tail clocks. -/
theorem bias_regularity {F a beta : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 ≤ beta) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F a beta)) := by
  obtain ⟨K, hK, h⟩ := bias_uniform_bounds hF ha hb
  obtain ⟨C, hC, hgen⟩ := bias_generator_bound hF ha hb
  refine ⟨{
    knots := fun k => {knot a beta k}
    first := fun k => (bias_C1 hF ha beta k).contDiffOn
    second := ?_
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun k x _ => (h k x).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := ?_ }⟩
  · intro k x hx
    exact (bias_C2At hF ha k hx.1 (by simpa using hx.2)).contDiffWithinAt
  · intro k x hx hn
    exact hgen k x hx (by simpa using hn)

end ItoPort.CanonicalEntranceClock
