import ItoPort.FrozenFourThresholdBias
import ItoPort.RelaxedFourThresholdPolicy
import Switching.ContactArea

/-!
# Analytic entry clock for the nonreflected four-threshold policy

The original state has transitions `0→2` at `a`, `2→1` at `zeta`,
`1→2` at `gamma`, and `1→0` at `beta`. Only `0 < gamma < zeta`
and `0 < a < zeta < beta` are required; `gamma < a` is not required.

Entrance- and tail-regular Poisson primitives, extended with bounded slopes,
produce generator `-1` on every holding domain. A linear combination supplies
the middle clock, including when its coefficient exceeds one. Constant shifts
make all jumps zero except `2→1`, whose positive jump is the reciprocal of
the expected entry-frequency candidate. This file proves analytic identities;
no expected count, renewal assertion, or stochastic calibration is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalEntryClock

open Set Filter MeasureTheory Switching
open scoped Topology ContDiff BigOperators

/-- Entrance-regular clock, with a constant slope above its upper cutoff. -/
def up (F r : ℝ) : ℝ → ℝ := PathCyclePoisson.upBias F 0 0 (-1) r
/-- Tail-regular clock, with a constant slope below its positive lower cutoff. -/
def down (F r : ℝ) : ℝ → ℝ := PathCyclePoisson.downBias F 0 0 (-1) r
/-- Bounded-slope middle clock; its generator is `-1` between the cutoffs. -/
def middle (F c gamma beta x : ℝ) : ℝ :=
  c * down F gamma x + (1 - c) * up F beta x

variable {F a gamma zeta beta r x y : ℝ}

theorem up_C1 (hF : 1 < F) (r : ℝ) : ContDiff ℝ 1 (up F r) :=
  PathCyclePoisson.upBias_C1 hF 0 0 (-1) r

theorem down_C1 (hF : 1 < F) (hr : 0 < r) : ContDiff ℝ 1 (down F r) :=
  PathCyclePoisson.downBias_C1 hF hr 0 0 (-1)

theorem middle_C1 (hF : 1 < F) (hg : 0 < gamma) (c beta : ℝ) :
    ContDiff ℝ 1 (middle F c gamma beta) :=
  (contDiff_const.mul (down_C1 hF hg)).add (contDiff_const.mul (up_C1 hF beta))

theorem up_C2 (hF : 1 < F) (hx : 0 < x) (hxr : x ≠ r) :
    ContDiffAt ℝ 2 (up F r) x := PathCyclePoisson.upBias_C2At hF hx hxr 0 0 (-1)

theorem down_C2 (hF : 1 < F) (hr : 0 < r) (hxr : x ≠ r) :
    ContDiffAt ℝ 2 (down F r) x := PathCyclePoisson.downBias_C2At hF hr hxr 0 0 (-1)

theorem middle_C2 (hF : 1 < F) (hg : 0 < gamma) (hx : 0 < x)
    (hxg : x ≠ gamma) (hxb : x ≠ beta) (c : ℝ) :
    ContDiffAt ℝ 2 (middle F c gamma beta) x :=
  (contDiffAt_const.mul (down_C2 hF hg hxg)).add (contDiffAt_const.mul (up_C2 hF hx hxb))

theorem up_hasDerivAt (hF : 1 < F) (hx : 0 < x) (hxr : x ≤ r) :
    HasDerivAt (up F r) (-GreenPoisson.cumulative F x / GreenPoisson.flux F x) x := by
  have h := PathCyclePoisson.upBias_hasDerivAt hF 0 0 (-1) r x
  rw [PathCyclePoisson.upSlope_eq hx.le hxr] at h
  simpa [up, ActivePairBias.entranceSlope, PairCost.meanReward,
    ← CIRRatio.gamma_cumulative_div_flux hF hx, GreenPoisson.cumulative, GreenPoisson.flux, neg_div] using h

theorem down_hasDerivAt (hF : 1 < F) (hr : 0 < r) (hrx : r ≤ x) :
    HasDerivAt (down F r)
      ((GreenPoisson.flux F x)⁻¹ - GreenPoisson.cumulative F x / GreenPoisson.flux F x) x := by
  have h := PathCyclePoisson.downBias_hasDerivAt hF hr 0 0 (-1) x
  rw [PathCyclePoisson.downSlope_eq hrx] at h
  convert h using 1
  · rfl
  · simp only [ActivePairBias.tailSlope, PairCost.meanReward, GreenPoisson.downwardDensity]
    ring

/-- Oriented increments; the two endpoints need not be ordered. -/
theorem up_increment (hF : 1 < F) (hx : 0 < x) (hy : 0 < y)
    (hxr : x ≤ r) (hyr : y ≤ r) :
    up F r y - up F r x = -(ContactArea.A F y - ContactArea.A F x) := by
  have hi : IntervalIntegrable (PathCyclePoisson.upSlope F 0 0 (-1) r) volume x y :=
    (PathCyclePoisson.upSlope_continuous hF 0 0 (-1) r).intervalIntegrable x y
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => PathCyclePoisson.upBias_hasDerivAt hF 0 0 (-1) r t) hi
  have h2 : (∫ t in x..y, PathCyclePoisson.upSlope F 0 0 (-1) r t) =
      -ContactArea.A F y - -ContactArea.A F x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -ContactArea.A F t) _ hi
    intro t ht
    have ht0 : 0 < t := (lt_min hx hy).trans_le ht.1
    have htr : t ≤ r := ht.2.trans (max_le hxr hyr)
    rw [PathCyclePoisson.upSlope_eq ht0.le htr]
    simpa [ActivePairBias.entranceSlope, PairCost.meanReward,
      ← CIRRatio.gamma_cumulative_div_flux hF ht0, GreenPoisson.cumulative, GreenPoisson.flux, neg_div] using (ContactArea.A_hasDerivAt hF ht0).fun_neg
  change _ = up F r y - up F r x at h1
  linarith

/-- Oriented increments of the tail clock on its actual holding half-line. -/
theorem down_increment (hF : 1 < F) (hr : 0 < r) (hrx : r ≤ x) (hry : r ≤ y) :
    down F r y - down F r x =
      (ContactArea.E F y - ContactArea.E F x) - (ContactArea.A F y - ContactArea.A F x) := by
  have hi : IntervalIntegrable (PathCyclePoisson.downSlope F 0 0 (-1) r) volume x y :=
    (PathCyclePoisson.downSlope_continuous hF hr 0 0 (-1)).intervalIntegrable x y
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => PathCyclePoisson.downBias_hasDerivAt hF hr 0 0 (-1) t) hi
  have h2 : (∫ t in x..y, PathCyclePoisson.downSlope F 0 0 (-1) r t) =
      (ContactArea.E F y - ContactArea.A F y) - (ContactArea.E F x - ContactArea.A F x) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => ContactArea.E F t - ContactArea.A F t) _ hi
    intro t ht
    have hrt : r ≤ t := (le_min hrx hry).trans ht.1
    have ht0 := hr.trans_le hrt
    rw [PathCyclePoisson.downSlope_eq hrt]
    convert (ContactArea.E_hasDerivAt hF ht0).fun_sub (ContactArea.A_hasDerivAt hF ht0) using 1
    simp [ActivePairBias.tailSlope, PairCost.meanReward, GreenPoisson.downwardDensity, sub_div, one_div]
  change _ = down F r y - down F r x at h1
  linarith

theorem middle_increment (hF : 1 < F) (hg : 0 < gamma)
    (hgx : gamma ≤ x) (hgy : gamma ≤ y) (hxb : x ≤ beta) (hyb : y ≤ beta) (c : ℝ) :
    middle F c gamma beta y - middle F c gamma beta x =
      c * (ContactArea.E F y - ContactArea.E F x) -
        (ContactArea.A F y - ContactArea.A F x) := by
  have hd := down_increment hF hg hgx hgy
  have hu := up_increment hF (hg.trans_le hgx) (hg.trans_le hgy) hxb hyb
  unfold middle
  linear_combination c * hd + (1-c) * hu

/-- Generator linearity with the genuine differentiability conditions retained. -/
theorem generator_linear_combination {f g : ℝ → ℝ} (F c d x : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf2 : ContDiffAt ℝ 2 f x) (hg2 : ContDiffAt ℝ 2 g x) :
    GeneratorIdentity.generator F (fun y => c * f y + d * g y) x =
      c * GeneratorIdentity.generator F f x + d * GeneratorIdentity.generator F g x := by
  have hdf := hf.differentiable one_ne_zero
  have hdg := hg.differentiable one_ne_zero
  have hdf2 : DifferentiableAt ℝ (deriv f) x :=
    (hf2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg2 : DifferentiableAt ℝ (deriv g) x :=
    (hg2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : deriv (fun y => c * f y + d * g y) =
      fun y => c * deriv f y + d * deriv g y := by
    funext y
    rw [deriv_fun_add ((hdf y).const_mul c) ((hdg y).const_mul d),
      deriv_const_mul c (hdf y), deriv_const_mul d (hdg y)]
  simp only [GeneratorIdentity.generator, hd,
    deriv_fun_add (hdf2.const_mul c) (hdg2.const_mul d),
    deriv_const_mul c hdf2, deriv_const_mul d hdg2]
  ring

theorem up_generator (hF : 1 < F) (hx : 0 < x) (hxr : x < r) :
    GeneratorIdentity.generator F (up F r) x = -1 := by
  simpa [up, GeneratorIdentity.reward] using PathCyclePoisson.generator_upBias hF hx hxr 0 0 (-1)

theorem down_generator (hF : 1 < F) (hr : 0 < r) (hrx : r < x) :
    GeneratorIdentity.generator F (down F r) x = -1 := by
  simpa [down, GeneratorIdentity.reward] using PathCyclePoisson.generator_downBias hF hr hrx 0 0 (-1)

theorem middle_generator (hF : 1 < F) (hg : 0 < gamma)
    (hgx : gamma < x) (hxb : x < beta) (c : ℝ) :
    GeneratorIdentity.generator F (middle F c gamma beta) x = -1 := by
  change GeneratorIdentity.generator F (fun y => c * down F gamma y + (1-c) * up F beta y) x = -1
  rw [generator_linear_combination F c (1-c) x (down_C1 hF hg) (up_C1 hF beta)
    (down_C2 hF hg hgx.ne') (up_C2 hF (hg.trans hgx) hxb.ne),
    down_generator hF hg hgx, up_generator hF (hg.trans hgx) hxb]
  ring

/-- The original-scale clock coefficient; it need not be at most one. -/
def coefficient (F gamma a beta : ℝ) : ℝ :=
  (ContactArea.E F beta - ContactArea.E F a) / (ContactArea.E F beta - ContactArea.E F gamma)

def entryJump (F gamma a zeta beta : ℝ) : ℝ :=
  coefficient F gamma a beta * (ContactArea.E F zeta - ContactArea.E F gamma)

/-- Offsets impose the `0→2` and `1→2` zero-jump conditions literally. -/
def bias (F gamma a zeta beta : ℝ) : Fin 3 → ℝ → ℝ :=
  let U0 := down F a
  let U2 := up F zeta
  let U1 := middle F (coefficient F gamma a beta) gamma beta
  let c2 := U0 a - U2 a
  let c1 := U2 gamma + c2 - U1 gamma
  ![U0, (fun x => c1 + U1 x), (fun x => c2 + U2 x)]

def knots (gamma a zeta beta : ℝ) : Finset ℝ := {gamma, a, zeta, beta}

theorem scale_difference_pos (hF : 1 < F) (hx : 0 < x) (hxy : x < y) :
    0 < ContactArea.E F y - ContactArea.E F x := by
  rw [ContactArea.E_sub_eq_duration hF hx (hx.trans hxy)]
  exact CycleNumerator.duration_pos hF hx hxy

theorem coefficient_pos (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hgb : gamma < beta) (hab : a < beta) : 0 < coefficient F gamma a beta :=
  div_pos (scale_difference_pos hF ha hab) (scale_difference_pos hF hg hgb)

theorem entryJump_pos (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta) :
    0 < entryJump F gamma a zeta beta :=
  mul_pos (coefficient_pos hF hg ha (hgz.trans hzb) (haz.trans hzb))
    (scale_difference_pos hF hg hgz)

/-- The clock jump is exactly `J/(1+rho)`, for the actual scale integrals. -/
theorem entryJump_eq_ratio (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < zeta) (hzb : zeta < beta) (a : ℝ) :
    entryJump F gamma a zeta beta =
      (ContactArea.E F beta - ContactArea.E F a) /
        (1 + (ContactArea.E F beta - ContactArea.E F zeta) /
          (ContactArea.E F zeta - ContactArea.E F gamma)) := by
  have hgz' := scale_difference_pos hF hg hgz
  have hgb' := scale_difference_pos hF hg (hgz.trans hzb)
  unfold entryJump coefficient
  field_simp [hgz'.ne', hgb'.ne']
  ring

theorem jump_at_a : bias F gamma a zeta beta 2 a - bias F gamma a zeta beta 0 a = 0 := by
  simp [bias]

theorem jump_at_gamma :
    bias F gamma a zeta beta 2 gamma - bias F gamma a zeta beta 1 gamma = 0 := by
  change (down F a a - up F zeta a + up F zeta gamma) -
    (up F zeta gamma + (down F a a - up F zeta a) -
      middle F (coefficient F gamma a beta) gamma beta gamma +
      middle F (coefficient F gamma a beta) gamma beta gamma) = 0
  ring

theorem jump_at_zeta (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < zeta) (hzb : zeta < beta) (a : ℝ) :
    bias F gamma a zeta beta 1 zeta - bias F gamma a zeta beta 2 zeta =
      entryJump F gamma a zeta beta := by
  have hm := middle_increment hF hg (le_refl gamma) hgz.le
    (hgz.trans hzb).le hzb.le (coefficient F gamma a beta)
  have hu := up_increment hF hg (hg.trans hgz) hgz.le (le_refl zeta)
  change (up F zeta gamma + (down F a a - up F zeta a) -
    middle F (coefficient F gamma a beta) gamma beta gamma) +
    middle F (coefficient F gamma a beta) gamma beta zeta -
    ((down F a a - up F zeta a) + up F zeta zeta) = _
  unfold entryJump
  linarith

theorem jump_at_beta (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta) :
    bias F gamma a zeta beta 0 beta - bias F gamma a zeta beta 1 beta = 0 := by
  have hd := down_increment hF ha (le_refl a) (haz.trans hzb).le
  have hm := middle_increment hF hg (le_refl gamma) (hgz.trans hzb).le
    (hgz.trans hzb).le (le_refl beta) (coefficient F gamma a beta)
  have hu := up_increment hF ha hg haz.le hgz.le
  have hcoef : coefficient F gamma a beta * (ContactArea.E F beta - ContactArea.E F gamma) =
      ContactArea.E F beta - ContactArea.E F a := by
    exact div_mul_cancel₀ _ (scale_difference_pos hF hg (hgz.trans hzb)).ne'
  change down F a beta - ((up F zeta gamma + (down F a a - up F zeta a) -
    middle F (coefficient F gamma a beta) gamma beta gamma) +
    middle F (coefficient F gamma a beta) gamma beta beta) = 0
  linarith

/-- Every actual allowed transition has the correct clock jump. -/
theorem jump_eq_of_transition (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    {before after : Fin 3} {x : ℝ}
    (h : FourThresholdPolicy.Transition gamma a zeta beta before after x) :
    bias F gamma a zeta beta after x - bias F gamma a zeta beta before x =
      if after = 1 then entryJump F gamma a zeta beta else 0 := by
  rcases h with h | h | h | h
  · rcases h with ⟨hbefore, hafter, hx⟩
    subst before; subst after; subst x
    simpa using (jump_at_a (F := F) (gamma := gamma) (a := a) (zeta := zeta) (beta := beta))
  · rcases h with ⟨hbefore, hafter, hx⟩
    subst before; subst after; subst x
    simpa using jump_at_zeta hF hg hgz hzb a
  · rcases h with ⟨hbefore, hafter, hx⟩
    subst before; subst after; subst x
    simpa using (jump_at_gamma (F := F) (gamma := gamma) (a := a) (zeta := zeta) (beta := beta))
  · rcases h with ⟨hbefore, hafter, hx⟩
    subst before; subst after; subst x
    simpa using jump_at_beta hF hg ha hgz haz hzb

theorem bias_C1 (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a) (i : Fin 3) :
    ContDiff ℝ 1 (bias F gamma a zeta beta i) := by
  fin_cases i
  · exact down_C1 hF ha
  · exact contDiff_const.add (middle_C1 hF hg _ beta)
  · exact contDiff_const.add (up_C1 hF zeta)

theorem bias_C2 (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (i : Fin 3) (hx : 0 < x) (hn : x ∉ knots gamma a zeta beta) :
    ContDiffAt ℝ 2 (bias F gamma a zeta beta i) x := by
  have hn' : x ≠ gamma ∧ x ≠ a ∧ x ≠ zeta ∧ x ≠ beta := by
    simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hn
  fin_cases i
  · exact down_C2 hF ha hn'.2.1
  · exact contDiffAt_const.add (middle_C2 hF hg hx hn'.1 hn'.2.2.2 _)
  · exact contDiffAt_const.add (up_C2 hF hx hn'.2.2.1)

/-- Literal generator equality on the full policy's strict holding domains. -/
theorem generator_eq_of_holding (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (i : Fin 3) (hx : 0 < x)
    (h : FourThresholdPolicy.ContinuationOpen gamma a zeta beta i x) :
    GeneratorIdentity.generator F (bias F gamma a zeta beta i) x = -1 := by
  fin_cases i
  · exact down_generator hF ha (h.1 rfl)
  · change GeneratorIdentity.generator F (fun y => _ + middle F _ gamma beta y) x = _
    rw [GeneratorIntegrability.generator_const_add]
    exact middle_generator hF hg (h.2.1 rfl).1 (h.2.1 rfl).2 _
  · change GeneratorIdentity.generator F (fun y => _ + up F zeta y) x = _
    rw [GeneratorIntegrability.generator_const_add]
    exact up_generator hF hx (h.2.2 rfl)

/-- Finite linear combinations preserve the actual derivative and primitive bounds. -/
theorem linear_combination_bounds {f g : ℝ → ℝ} (c d : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfb : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv f x| ≤ K ∧ |f x| ≤ K * |x|)
    (hgb : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv g x| ≤ K ∧ |g x| ≤ K * |x|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      |deriv (fun y => c * f y + d * g y) x| ≤ K ∧
      |c * f x + d * g x| ≤ K * |x| := by
  obtain ⟨Kf, hKf, hbf⟩ := hfb
  obtain ⟨Kg, hKg, hbg⟩ := hgb
  refine ⟨|c| * Kf + |d| * Kg, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [deriv_fun_add ((hf.differentiable one_ne_zero x).const_mul c)
      ((hg.differentiable one_ne_zero x).const_mul d),
      deriv_const_mul c (hf.differentiable one_ne_zero x),
      deriv_const_mul d (hg.differentiable one_ne_zero x)]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbf x).1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hbg x).1 (abs_nonneg _)))
  · calc
      _ ≤ |c| * |f x| + |d| * |g x| := by simpa only [abs_mul] using abs_add_le (c*f x) (d*g x)
      _ ≤ |c| * (Kf * |x|) + |d| * (Kg * |x|) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbf x).2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hbg x).2 (abs_nonneg _))
      _ = _ := by ring

theorem shift_bounds {f : ℝ → ℝ} (c : ℝ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv f x| ≤ K ∧ |f x| ≤ K * |x|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (fun y => c + f y) x| ≤ K ∧
      |c + f x| ≤ K * (1 + |x|) := by
  obtain ⟨K, hK, hb⟩ := h
  refine ⟨K + |c|, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [deriv_const_add']
    exact (hb x).1.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hh := abs_add_le c (f x)
    nlinarith [(hb x).2, abs_nonneg c, abs_nonneg x,
      mul_nonneg (abs_nonneg c) (abs_nonneg x)]

theorem up_bounds (hF : 1 < F) (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (up F r) x| ≤ K ∧ |up F r x| ≤ K * |x| :=
  PathCyclePoisson.upBias_bounds hF hr 0 0 (-1)

theorem down_bounds (hF : 1 < F) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (down F r) x| ≤ K ∧ |down F r x| ≤ K * |x| :=
  PathCyclePoisson.downBias_bounds hF hr 0 0 (-1)

theorem middle_bounds (hF : 1 < F) (hg : 0 < gamma) (hb : 0 ≤ beta) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (middle F c gamma beta) x| ≤ K ∧
      |middle F c gamma beta x| ≤ K * |x| :=
  linear_combination_bounds c (1-c) (down_C1 hF hg) (up_C1 hF beta)
    (down_bounds hF hg) (up_bounds hF hb)

theorem bias_bounds (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hz : 0 ≤ zeta) (hb : 0 ≤ beta) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (bias F gamma a zeta beta i) x| ≤ K ∧
      |bias F gamma a zeta beta i x| ≤ K * (1 + |x|) := by
  fin_cases i
  · change ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (down F a) x| ≤ K ∧
      |down F a x| ≤ K * (1 + |x|)
    simpa only [zero_add] using shift_bounds 0 (down_bounds hF ha)
  · exact shift_bounds _ (middle_bounds hF hg hb _)
  · exact shift_bounds _ (up_bounds hF hz)

theorem uniform_bounds (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hz : 0 ≤ zeta) (hb : 0 ≤ beta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, ∀ x : ℝ, 0 ≤ x →
      |deriv (bias F gamma a zeta beta i) x| ≤ K ∧
      |bias F gamma a zeta beta i x| ≤ K * (1 + x) := by
  choose K hK hbnd using bias_bounds hF hg ha hz hb
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x hx => ?_⟩
  have hi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  refine ⟨(hbnd i x).1.trans hi, ?_⟩
  have h := (hbnd i x).2
  rw [abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right hi (by positivity))

private theorem branch_bound {f : ℝ → ℝ} {K x F : ℝ} (hK : 0 ≤ K)
    (hx : 0 < x) (hb : |deriv f x| ≤ K)
    (hbranch : GeneratorIdentity.generator F f x = -1 ∨
      GeneratorIdentity.generator F f x = (1-x) * deriv f x) :
    |GeneratorIdentity.generator F f x| ≤ (1+K)*(1+x) := by
  rcases hbranch with h | h
  · rw [h]
    norm_num
    nlinarith
  · rw [h, abs_mul]
    have hlin : |1-x| ≤ 1+x := by
      simpa only [abs_one, abs_of_nonneg hx.le] using abs_sub (1 : ℝ) x
    have hh := mul_le_mul hlin hb (abs_nonneg (deriv f x)) (by positivity : 0 ≤ 1+x)
    nlinarith

theorem up_generator_bound (hF : 1 < F) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≠ r →
      |GeneratorIdentity.generator F (up F r) x| ≤ C * (1+x) := by
  obtain ⟨K, hK, hb⟩ := up_bounds hF hr
  refine ⟨1+K, by positivity, fun x hx hxr => branch_bound hK hx (hb x).1 ?_⟩
  rcases lt_or_gt_of_ne hxr with hl | hrx
  · exact Or.inl (up_generator hF hx hl)
  · right
    change GeneratorIdentity.generator F (PathCyclePoisson.upBias F 0 0 (-1) r) x = _
    unfold GeneratorIdentity.generator
    rw [(PathCyclePoisson.upBias_second_zero_of_gt hF hrx 0 0 (-1)).deriv]
    simp [up]

theorem down_generator_bound (hF : 1 < F) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≠ r →
      |GeneratorIdentity.generator F (down F r) x| ≤ C * (1+x) := by
  obtain ⟨K, hK, hb⟩ := down_bounds hF hr
  refine ⟨1+K, by positivity, fun x hx hxr => branch_bound hK hx (hb x).1 ?_⟩
  rcases lt_or_gt_of_ne hxr with hl | hrx
  · right
    change GeneratorIdentity.generator F (PathCyclePoisson.downBias F 0 0 (-1) r) x = _
    unfold GeneratorIdentity.generator
    rw [(PathCyclePoisson.downBias_second_zero_of_lt hF hr hl 0 0 (-1)).deriv]
    simp [down]
  · exact Or.inl (down_generator hF hr hrx)

theorem middle_generator_bound (hF : 1 < F) (hg : 0 < gamma) (hb : 0 ≤ beta) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≠ gamma → x ≠ beta →
      |GeneratorIdentity.generator F (middle F c gamma beta) x| ≤ C * (1+x) := by
  obtain ⟨D, hD, hd⟩ := down_generator_bound hF hg
  obtain ⟨U, hU, hu⟩ := up_generator_bound hF hb
  refine ⟨|c| * D + |1-c| * U, by positivity, fun x hx hxg hxb => ?_⟩
  change |GeneratorIdentity.generator F (fun y => c * down F gamma y + (1-c) * up F beta y) x| ≤ _
  rw [generator_linear_combination F c (1-c) x (down_C1 hF hg) (up_C1 hF beta)
    (down_C2 hF hg hxg) (up_C2 hF hx hxb)]
  calc
    _ ≤ |c| * |GeneratorIdentity.generator F (down F gamma) x| +
        |1-c| * |GeneratorIdentity.generator F (up F beta) x| := by
      simpa only [abs_mul] using abs_add_le
        (c * GeneratorIdentity.generator F (down F gamma) x)
        ((1-c) * GeneratorIdentity.generator F (up F beta) x)
    _ ≤ |c| * (D*(1+x)) + |1-c| * (U*(1+x)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hd x hx hxg) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hu x hx hxb) (abs_nonneg _))
    _ = _ := by ring

theorem generator_bound (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hz : 0 ≤ zeta) (hb : 0 ≤ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 3, ∀ x : ℝ, 0 < x →
      x ∉ knots gamma a zeta beta →
      |GeneratorIdentity.generator F (bias F gamma a zeta beta i) x| ≤ C * (1+x) := by
  obtain ⟨D, hD, hd⟩ := down_generator_bound hF ha
  obtain ⟨M, hM, hm⟩ := middle_generator_bound hF hg hb (coefficient F gamma a beta)
  obtain ⟨U, hU, hu⟩ := up_generator_bound hF hz
  refine ⟨D+M+U, by positivity, fun i x hx hn => ?_⟩
  have hn' : x ≠ gamma ∧ x ≠ a ∧ x ≠ zeta ∧ x ≠ beta := by
    simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hn
  fin_cases i
  · exact (hd x hx hn'.2.1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · change |GeneratorIdentity.generator F (fun y => _ + middle F _ gamma beta y) x| ≤ _
    rw [GeneratorIntegrability.generator_const_add]
    exact (hm x hx hn'.1 hn'.2.2.2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · change |GeneratorIdentity.generator F (fun y => _ + up F zeta y) x| ≤ _
    rw [GeneratorIntegrability.generator_const_add]
    exact (hu x hx hn'.2.2.1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Actual finite-knot regularity needed by the original switching Itô theorem. -/
theorem bias_regularity (hF : 1 < F) (hg : 0 < gamma) (ha : 0 < a)
    (hz : 0 ≤ zeta) (hb : 0 ≤ beta) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F gamma a zeta beta)) := by
  obtain ⟨K, hK, hbnd⟩ := uniform_bounds hF hg ha hz hb
  obtain ⟨C, hC, hgen⟩ := generator_bound hF hg ha hz hb
  exact ⟨{
    knots := fun _ => knots gamma a zeta beta
    first := fun i => (bias_C1 hF hg ha i).contDiffOn
    second := fun i x hx => (bias_C2 hF hg ha i hx.1 hx.2).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i x hx => (hbnd i x hx.le).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := hgen
  }⟩

end ItoPort.CanonicalEntryClock
