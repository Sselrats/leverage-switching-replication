import ItoPort.CanonicalPairObstacle
import ItoPort.CanonicalDeletionSetup
import Switching.ContactArea

/-!
# Shape of the actual canonical obstacle

The obstacle and particular solution below are literal primitives of the
canonical active outer pair. The weighted derivatives are derived from those
functions, including their strictly upward corner at the actual tie. Their
decrease/increase regions are determined by the two reward crossings.

This is the shape step of the least-majorant argument. Neither a majorant,
its contact interval, nor the deletion criterion is assumed or constructed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalObstacleShape
open Switching Set Filter
open scoped Topology

def lower (F eta cost r j x : ℝ) : ℝ :=
  ActivePairBias.lowerBias F eta cost r j (PairPremiumRegularity.value F cost r j eta)
    (PairPremiumRegularity.lower F cost r j eta) x

def upper (F eta cost r j x : ℝ) : ℝ :=
  ActivePairBias.upperBias F eta r j (PairPremiumRegularity.value F cost r j eta)
    (PairPremiumRegularity.upper F cost r j eta) x

def obstacle (F eta cost r j x : ℝ) : ℝ :=
  max (lower F eta cost r j x) (upper F eta cost r j x) - cost

def particular (F eta g i x : ℝ) : ℝ :=
  (g - PairCost.meanReward eta i) * ContactArea.A F x - i ^ 2 * x / 2

def transformed (F eta cost r i j x : ℝ) : ℝ :=
  obstacle F eta cost r j x -
    particular F eta (PairPremiumRegularity.value F cost r j eta) i x

/-- The manuscript's `K_ij`, for arbitrary ordered labels. -/
def increment (F eta i j x : ℝ) : ℝ :=
  PairArea.curve F eta i j x - PairCost.meanReward eta i

def leftSlope (F eta i j x : ℝ) : ℝ := -increment F eta i j x

def rightSlope (F eta g r i x : ℝ) : ℝ := PairArea.curve F eta r i x - g

/-- At the corner this records the left slope. Away from it the function is
the actual derivative in scale, `q * transformed'`. -/
def weightedSlope (F eta g r i j z x : ℝ) : ℝ :=
  if x ≤ z then leftSlope F eta i j x else rightSlope F eta g r i x

theorem particular_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i : ℝ) :
    HasDerivAt (particular F eta g i)
      ((g - PairCost.meanReward eta i) *
        (GreenPoisson.cumulative F x / GreenPoisson.flux F x) - i ^ 2 / 2) x := by
  unfold particular
  convert! ((ContactArea.A_hasDerivAt hF hx).const_mul
    (g - PairCost.meanReward eta i)).sub
      (((hasDerivAt_id x).const_mul (i ^ 2)).div_const 2) using 1
  ring

theorem particular_continuousOn {F : ℝ} (hF : 1 < F) (eta g i : ℝ) :
    ContinuousOn (particular F eta g i) (Ioi 0) :=
  fun _ hx => (particular_hasDerivAt hF hx eta g i).continuousAt.continuousWithinAt

theorem transformed_continuousOn {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ContinuousOn (transformed F eta cost r i j) (Ioi 0) := by
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hl := (ActivePairBias.lowerBias_C1 hF ha hra cost).continuous
  have hu := (ActivePairBias.upperBias_C1 hF (ha.trans (hap.trans hpb)) hrb).continuous
  exact ((hl.max hu).sub continuous_const).continuousOn.sub
    (particular_continuousOn hF eta _ i)

private theorem entrance_sub_particular {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i j : ℝ) :
    ActivePairBias.entranceSlope F eta j g x -
      ((g - PairCost.meanReward eta i) *
        (GreenPoisson.cumulative F x / GreenPoisson.flux F x) - i ^ 2 / 2) =
      leftSlope F eta i j x / GreenPoisson.flux F x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  rw [ActivePairBias.entranceSlope, ← ht]
  unfold leftSlope increment PairArea.curve PairCost.pairCurve PairCost.meanReward
  change _ = -((eta * i - i ^ 2 / 2 + (j - i) *
    ((eta - (i + j) / 2) * GreenPoisson.cumulative F x +
      (i + j) / 2 * GreenPoisson.flux F x)) - (eta * i - i ^ 2 / 2)) /
        GreenPoisson.flux F x
  field_simp
  ring

private theorem tail_sub_particular {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g r i : ℝ) :
    ActivePairBias.tailSlope F eta r g x -
      ((g - PairCost.meanReward eta i) *
        (GreenPoisson.cumulative F x / GreenPoisson.flux F x) - i ^ 2 / 2) =
      rightSlope F eta g r i x / GreenPoisson.flux F x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  unfold ActivePairBias.tailSlope GreenPoisson.downwardDensity rightSlope
    PairArea.curve PairCost.pairCurve PairCost.meanReward
  change _ = (eta * r - r ^ 2 / 2 + (i - r) *
    ((eta - (r + i) / 2) * GreenPoisson.cumulative F x +
      (r + i) / 2 * GreenPoisson.flux F x) - g) / GreenPoisson.flux F x
  field_simp
  ring

theorem left_branch_hasDerivAt {F eta cost r i j x : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (hx : 0 < x)
    (hxb : x ≤ PairPremiumRegularity.upper F cost r j eta) :
    HasDerivAt (fun y => upper F eta cost r j y - cost -
      particular F eta (PairPremiumRegularity.value F cost r j eta) i y)
      (leftSlope F eta i j x / GreenPoisson.flux F x) x := by
  obtain ⟨ha, hap, hpb, _, hrb, _⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hd := ((ActivePairBias.upperBias_hasDerivAt hF
    (ha.trans (hap.trans hpb)) hrb x).sub_const cost).sub
      (particular_hasDerivAt hF hx eta (PairPremiumRegularity.value F cost r j eta) i)
  convert! hd using 1
  simp only [ActivePairBias.slope, ite_eq_left hxb, entrance_sub_particular hF hx]

theorem right_branch_hasDerivAt {F eta cost r i j x : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (hx : 0 < x)
    (hax : PairPremiumRegularity.lower F cost r j eta ≤ x) :
    HasDerivAt (fun y => lower F eta cost r j y - cost -
      particular F eta (PairPremiumRegularity.value F cost r j eta) i y)
      (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i x /
        GreenPoisson.flux F x) x := by
  obtain ⟨ha, _, _, hra, _, _⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hd := ((ActivePairBias.lowerBias_hasDerivAt hF ha hra cost x).sub_const cost).sub
    (particular_hasDerivAt hF hx eta (PairPremiumRegularity.value F cost r j eta) i)
  convert! hd using 1
  simp only [ActivePairBias.slope_eq_tail_of_ge hF ha hra hax,
    tail_sub_particular hF hx]

theorem jump_identity (F eta g r i j x : ℝ) :
    rightSlope F eta g r i x - leftSlope F eta i j x =
      PairArea.curve F eta r j x - g := by
  unfold rightSlope leftSlope increment PairArea.curve PairCost.pairCurve PairCost.meanReward
  ring

/-- Literal branch and derivative data at a tie; existence is proved below
from the actual active pair, rather than supplied as a hypothesis. -/
structure Geometry (F eta cost r i j z : ℝ) : Prop where
  tie_mem : z ∈ Ioo (PairPremiumRegularity.lower F cost r j eta)
    (PairPremiumRegularity.upper F cost r j eta)
  tie_eq : lower F eta cost r j z = upper F eta cost r j z
  left_eq : ∀ x, x ≤ z → transformed F eta cost r i j x =
    upper F eta cost r j x - cost -
      particular F eta (PairPremiumRegularity.value F cost r j eta) i x
  right_eq : ∀ x, z ≤ x → transformed F eta cost r i j x =
    lower F eta cost r j x - cost -
      particular F eta (PairPremiumRegularity.value F cost r j eta) i x
  left_deriv : ∀ x, 0 < x → x < z → HasDerivAt (transformed F eta cost r i j)
    (leftSlope F eta i j x / GreenPoisson.flux F x) x
  right_deriv : ∀ x, z < x → HasDerivAt (transformed F eta cost r i j)
    (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i x /
      GreenPoisson.flux F x) x
  left_deriv_tie : HasDerivWithinAt (transformed F eta cost r i j)
    (leftSlope F eta i j z / GreenPoisson.flux F z) (Iic z) z
  right_deriv_tie : HasDerivWithinAt (transformed F eta cost r i j)
    (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i z /
      GreenPoisson.flux F z) (Ici z) z
  jump_pos : leftSlope F eta i j z <
    rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i z

theorem exists_geometry {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∃ z, Geometry F eta cost r i j z := by
  obtain ⟨z, hz, heq, _, _, hmax, _, _⟩ :=
    CanonicalPairObstacle.canonical_obstacle_selection hF hc hr hrj hactive
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hz0 := ha.trans hz.1
  have hle (x : ℝ) (hx : x ≤ z) : transformed F eta cost r i j x =
      upper F eta cost r j x - cost -
        particular F eta (PairPremiumRegularity.value F cost r j eta) i x := by
    unfold transformed obstacle lower upper
    rw [hmax, ite_eq_left hx]
  have hre (x : ℝ) (hx : z ≤ x) : transformed F eta cost r i j x =
      lower F eta cost r j x - cost -
        particular F eta (PairPremiumRegularity.value F cost r j eta) i x := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hle z le_rfl]
      change _ = ActivePairBias.lowerBias _ _ _ _ _ _ _ _ - _ - _
      rw [heq]
      rfl
    · unfold transformed obstacle lower upper
      rw [hmax, ite_eq_right (not_le.mpr hx)]
  have hjump : leftSlope F eta i j z <
      rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i z := by
    apply sub_pos.mp
    rw [jump_identity]
    have hs := PairArea.superlevel_eq_of_roots hF hactive.1 hrj
      (show 0 < (r + j) / 2 by linarith) ha hap hpb hra hrb
    have hz' : z ∈ {x | 0 < x ∧ PairPremiumRegularity.value F cost r j eta <
        PairArea.curve F eta r j x} := by rwa [hs]
    exact sub_pos.mpr hz'.2
  refine ⟨z, ⟨hz, heq, hle, hre, ?_, ?_, ?_, ?_, hjump⟩⟩
  · intro x hx hxz
    apply (left_branch_hasDerivAt hF hc hr hrj hactive hx (hxz.le.trans hz.2.le)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hxz] with y hy
    exact hle y hy.le
  · intro x hzx
    apply (right_branch_hasDerivAt hF hc hr hrj hactive (hz0.trans hzx)
      (hz.1.le.trans hzx.le)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hzx] with y hy
    exact hre y hy.le
  · exact (left_branch_hasDerivAt hF hc hr hrj hactive hz0 hz.2.le).hasDerivWithinAt.congr
      (fun x hx => hle x hx) (hle z le_rfl)
  · exact (right_branch_hasDerivAt hF hc hr hrj hactive hz0 hz.1.le).hasDerivWithinAt.congr
      (fun x hx => hre x hx) (hre z le_rfl)

theorem increment_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta i j : ℝ) : HasDerivAt (increment F eta i j)
      (GammaMeasure.density F x * (j - i) * (eta - (i + j) / 2 * x)) x :=
  (PairArea.curve_hasDerivAt hF hx eta i j).sub_const _

theorem leftSlope_strictAntiOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    StrictAntiOn (leftSlope F eta i j) (Icc 0 (PairArea.peak eta i j)) := by
  intro x hx y hy hxy
  have h := PairArea.curve_strictMonoOn hF heta hij hm hx hy hxy
  unfold leftSlope increment
  linarith

theorem leftSlope_strictMonoOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    StrictMonoOn (leftSlope F eta i j) (Ici (PairArea.peak eta i j)) := by
  intro x hx y hy hxy
  have h := PairArea.curve_strictAntiOn hF heta hij hm hx hy hxy
  unfold leftSlope increment
  linarith

theorem rightSlope_strictMonoOn {F eta r i : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hri : r < i) (hm : 0 < (r + i) / 2) (g : ℝ) :
    StrictMonoOn (rightSlope F eta g r i) (Icc 0 (PairArea.peak eta r i)) := by
  intro x hx y hy hxy
  exact sub_lt_sub_right (PairArea.curve_strictMonoOn hF heta hri hm hx hy hxy) g

theorem rightSlope_strictAntiOn {F eta r i : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hri : r < i) (hm : 0 < (r + i) / 2) (g : ℝ) :
    StrictAntiOn (rightSlope F eta g r i) (Ici (PairArea.peak eta r i)) := by
  intro x hx y hy hxy
  exact sub_lt_sub_right (PairArea.curve_strictAntiOn hF heta hri hm hx hy hxy) g

theorem reward_crossings_order {eta r i j : ℝ} (heta : 0 < eta)
    (hr : 0 ≤ r) (hri : r < i) (hij : i < j) :
    0 < PairArea.peak eta i j ∧ PairArea.peak eta i j < PairArea.peak eta r i := by
  have hri0 : 0 < (r + i) / 2 := by linarith
  have hij0 : 0 < (i + j) / 2 := by linarith
  exact ⟨PairArea.peak_pos heta hij0,
    div_lt_div_of_pos_left heta hri0 (by linarith)⟩

/-- These are precisely the two concave tails and the central convex region
of the scale derivative. The left value is chosen at its upward corner. -/
structure Shape (F eta g r i j z : ℝ) : Prop where
  crossings_order : PairArea.peak eta i j < PairArea.peak eta r i
  left_end_pos : 0 < min z (PairArea.peak eta i j)
  middle_nontrivial : min z (PairArea.peak eta i j) < max z (PairArea.peak eta r i)
  left_tail : StrictAntiOn (weightedSlope F eta g r i j z)
    (Ioo 0 (min z (PairArea.peak eta i j)))
  middle : StrictMonoOn (weightedSlope F eta g r i j z)
    (Icc (min z (PairArea.peak eta i j)) (max z (PairArea.peak eta r i)))
  right_tail : StrictAntiOn (weightedSlope F eta g r i j z)
    (Ioi (max z (PairArea.peak eta r i)))

private theorem shape_of_jump {F eta g r i j z : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hz : 0 < z) (hjump : leftSlope F eta i j z < rightSlope F eta g r i z) :
    Shape F eta g r i j z := by
  have hmi : 0 < (r + i) / 2 := by linarith
  have hmj : 0 < (i + j) / 2 := by linarith
  obtain ⟨hp, hpq⟩ := reward_crossings_order heta hr hri hij
  have hla := leftSlope_strictAntiOn hF heta hij hmj
  have hlm := leftSlope_strictMonoOn hF heta hij hmj
  have hrm := rightSlope_strictMonoOn hF heta hri hmi g
  have hra := rightSlope_strictAntiOn hF heta hri hmi g
  refine ⟨hpq, lt_min hz hp, (min_le_right _ _).trans_lt (hpq.trans_le (le_max_right _ _)),
    ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxz : x ≤ z := (hx.2.trans_le (min_le_left _ _)).le
    have hyz : y ≤ z := (hy.2.trans_le (min_le_left _ _)).le
    simp only [weightedSlope, ite_eq_left hxz, ite_eq_left hyz]
    exact hla ⟨hx.1.le, (hx.2.trans_le (min_le_right _ _)).le⟩
      ⟨hy.1.le, (hy.2.trans_le (min_le_right _ _)).le⟩ hxy
  · intro x hx y hy hxy
    have hpx (hxz : x < z) : PairArea.peak eta i j ≤ x := by
      by_cases hpz : PairArea.peak eta i j ≤ z
      · simpa only [min_eq_right hpz] using hx.1
      · have hzx : z ≤ x := by simpa only [min_eq_left (le_of_not_ge hpz)] using hx.1
        exact False.elim ((not_lt_of_ge hzx) hxz)
    have hyq (hzy : z < y) : y ≤ PairArea.peak eta r i := by
      by_cases hzq : z ≤ PairArea.peak eta r i
      · simpa only [max_eq_right hzq] using hy.2
      · have hyz : y ≤ z := by simpa only [max_eq_left (le_of_not_ge hzq)] using hy.2
        exact False.elim ((not_lt_of_ge hyz) hzy)
    by_cases hxz : x ≤ z
    · by_cases hyz : y ≤ z
      · simp only [weightedSlope, ite_eq_left hxz, ite_eq_left hyz]
        exact hlm (hpx (hxy.trans_le hyz)) ((hpx (hxy.trans_le hyz)).trans hxy.le) hxy
      · have hzy := lt_of_not_ge hyz
        have hl : leftSlope F eta i j x ≤ leftSlope F eta i j z := by
          rcases hxz.eq_or_lt with rfl | hxz
          · exact le_rfl
          · exact (hlm (hpx hxz) ((hpx hxz).trans hxz.le) hxz).le
        have hr' : rightSlope F eta g r i z ≤ rightSlope F eta g r i y :=
          (hrm ⟨hz.le, hzy.le.trans (hyq hzy)⟩ ⟨(hz.trans hzy).le, hyq hzy⟩ hzy).le
        simp only [weightedSlope, ite_eq_left hxz, ite_eq_right hyz]
        exact hl.trans_lt (hjump.trans_le hr')
    · have hzx := lt_of_not_ge hxz
      have hyz : ¬y ≤ z := not_le.mpr (hzx.trans hxy)
      simp only [weightedSlope, ite_eq_right hxz, ite_eq_right hyz]
      exact hrm ⟨(hz.trans hzx).le, hxy.le.trans (hyq (hzx.trans hxy))⟩
        ⟨(hz.trans (hzx.trans hxy)).le, hyq (hzx.trans hxy)⟩ hxy
  · intro x hx y hy hxy
    change max z (PairArea.peak eta r i) < x at hx
    change max z (PairArea.peak eta r i) < y at hy
    have hzx : z < x := (le_max_left _ _).trans_lt hx
    have hzy : z < y := (le_max_left _ _).trans_lt hy
    simp only [weightedSlope, ite_eq_right (not_le.mpr hzx), ite_eq_right (not_le.mpr hzy)]
    exact hra ((le_max_right _ _).trans hx.le) ((le_max_right _ _).trans hy.le) hxy

theorem Geometry.shape {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (h : Geometry F eta cost r i j z) :
    Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z := by
  have ha := (PairPremiumRegularity.roots_spec hF hc hr (hri.trans hij) hactive).1
  exact shape_of_jump hF hactive.1 hr hri hij (ha.trans h.tie_mem.1) h.jump_pos

theorem Geometry.weighted_deriv {F eta cost r i j z x : ℝ}
    (hF : 1 < F) (h : Geometry F eta cost r i j z) (hx : 0 < x) (hxz : x ≠ z) :
    GreenPoisson.flux F x * deriv (transformed F eta cost r i j) x =
      weightedSlope F eta (PairPremiumRegularity.value F cost r j eta) r i j z x := by
  rcases lt_or_gt_of_ne hxz with hxz | hzx
  · rw [(h.left_deriv x hx hxz).deriv, weightedSlope, ite_eq_left hxz.le]
    exact mul_div_cancel₀ _ (GreenPoisson.flux_pos hF hx).ne'
  · rw [(h.right_deriv x hzx).deriv, weightedSlope, ite_eq_right (not_le.mpr hzx)]
    exact mul_div_cancel₀ _ (GreenPoisson.flux_pos hF hx).ne'

/-- All shape conclusions, together with the strict middle-reward gap,
follow from the actual outer activity and actual pair-value comparison. -/
theorem canonical_shape {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    PairCost.meanReward eta i < PairPremiumRegularity.value F cost r j eta ∧
      ∃ z, Geometry F eta cost r i j z ∧
        Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z := by
  refine ⟨CanonicalDeletionSetup.middle_mean_lt_outer_value hF hc hr hri hactive hD, ?_⟩
  obtain ⟨z, hz⟩ := exists_geometry (i := i) hF hc hr (hri.trans hij) hactive
  exact ⟨z, hz, hz.shape hF hc hr hri hij hactive⟩

end ItoPort.CanonicalObstacleShape
