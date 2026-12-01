import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Genuine positive-domain C² approximations of C¹,¹ functions

A one-sided Steklov average is defined through an actual primitive based at
one. Its first and second derivatives are difference quotients. The second
quotient converges at almost every state for locally Lipschitz first
derivatives, and all three quantities have bounds uniform in the averaging
index on each positive compact interval. No finite exceptional set, Itô
formula, or convergence premise is imposed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.C11Steklov
open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff

/-- A fixed positive base point avoids any entrance regularity premise. -/
def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (1 : ℝ)..x, f y

def average (f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (primitive f (x + ε) - primitive f x) / ε

def first (f : ℝ → ℝ) (ε x : ℝ) : ℝ := (f (x + ε) - f x) / ε

def second (f : ℝ → ℝ) (ε x : ℝ) : ℝ := (deriv f (x + ε) - deriv f x) / ε

def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def approx (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := average f (width n)

variable {f : ℝ → ℝ} {ε x a b : ℝ}

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_le_one (n : ℕ) : width n ≤ 1 := by
  unfold width
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem width_tendsto : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem width_tendsto_right : Tendsto width atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_tendsto, Eventually.of_forall width_pos⟩

theorem primitive_hasDerivAt (hf : ContinuousOn f (Ioi 0)) (hx : 0 < x) :
    HasDerivAt (primitive f) (f x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hf.mono (fun y hy => (lt_min zero_lt_one hx).trans_le hy.1)).intervalIntegrable
  · exact hf.stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hf.continuousAt (isOpen_Ioi.mem_nhds hx)

theorem average_hasDerivAt (hf : ContinuousOn f (Ioi 0)) (hε : 0 ≤ ε) (hx : 0 < x) :
    HasDerivAt (average f ε) (first f ε x) x := by
  have hh := ((primitive_hasDerivAt hf (by linarith : 0 < x + ε)).comp x
    ((hasDerivAt_id x).add_const ε)).sub (primitive_hasDerivAt hf hx)
  change HasDerivAt (fun y => (primitive f (y + ε) - primitive f y) / ε)
    ((f (x + ε) - f x) / ε) x
  simpa only [mul_one, Function.comp_def, id_eq, Pi.sub_apply] using hh.div_const ε

theorem average_deriv (hf : ContinuousOn f (Ioi 0)) (hε : 0 ≤ ε) (hx : 0 < x) :
    deriv (average f ε) x = first f ε x := (average_hasDerivAt hf hε hx).deriv

theorem first_hasDerivAt (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hε : 0 ≤ ε) (hx : 0 < x) :
    HasDerivAt (first f ε) (second f ε x) x := by
  have hd (y : ℝ) (hy : 0 < y) :=
    ((hf.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
  have hh := ((hd (x + ε) (by linarith)).comp x ((hasDerivAt_id x).add_const ε)).sub (hd x hx)
  change HasDerivAt (fun y => (f (y + ε) - f y) / ε)
    ((deriv f (x + ε) - deriv f x) / ε) x
  simpa only [mul_one, Function.comp_def, id_eq, Pi.sub_apply] using hh.div_const ε

theorem average_second_deriv (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hε : 0 ≤ ε) (hx : 0 < x) :
    deriv (deriv (average f ε)) x = second f ε x := by
  apply HasDerivAt.deriv
  apply (first_hasDerivAt hf hε hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact average_deriv hf.continuousOn hε hy

theorem average_C2 (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hε : 0 ≤ ε) :
    ContDiffOn ℝ 2 (average f ε) (Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (average_hasDerivAt hf.continuousOn hε hx).differentiableAt.differentiableWithinAt,
    by norm_num, ?_⟩
  have hc : ContDiffOn ℝ 1 (first f ε) (Ioi 0) := by
    have hshift : ContDiffOn ℝ 1 (fun y : ℝ => y + ε) (Ioi 0) :=
      contDiffOn_id.add contDiffOn_const
    exact ((hf.comp hshift (fun _ hy => add_pos_of_pos_of_nonneg hy hε)).sub hf).div_const ε
  exact hc.congr (fun y hy => average_deriv hf.continuousOn hε hy)

theorem approx_C2 (hf : ContDiffOn ℝ 1 f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ 2 (approx f n) (Ioi 0) := average_C2 hf (width_pos n).le

theorem average_tendsto (hf : ContinuousOn f (Ioi 0)) (hx : 0 < x) :
    Tendsto (fun ε => average f ε x) (𝓝[>] 0) (𝓝 (f x)) := by
  simpa only [average, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (primitive_hasDerivAt hf hx).tendsto_slope_zero_right

theorem first_tendsto (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hx : 0 < x) :
    Tendsto (fun ε => first f ε x) (𝓝[>] 0) (𝓝 (deriv f x)) := by
  simpa only [first, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    ((hf.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt.tendsto_slope_zero_right

theorem second_tendsto (hf : DifferentiableAt ℝ (deriv f) x) :
    Tendsto (fun ε => second f ε x) (𝓝[>] 0) (𝓝 (deriv (deriv f) x)) := by
  simpa only [second, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hf.hasDerivAt.tendsto_slope_zero_right

theorem approx_tendsto (hf : ContinuousOn f (Ioi 0)) (hx : 0 < x) :
    Tendsto (fun n => approx f n x) atTop (𝓝 (f x)) :=
  (average_tendsto hf hx).comp width_tendsto_right

theorem approx_deriv_tendsto (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hx : 0 < x) :
    Tendsto (fun n => deriv (approx f n) x) atTop (𝓝 (deriv f x)) := by
  simpa only [Function.comp_def, approx, average_deriv hf.continuousOn (width_pos _).le hx] using
    (first_tendsto hf hx).comp width_tendsto_right

theorem approx_second_deriv_tendsto (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hx : 0 < x) (hd : DifferentiableAt ℝ (deriv f) x) :
    Tendsto (fun n => deriv (deriv (approx f n)) x) atTop (𝓝 (deriv (deriv f) x)) := by
  simpa only [Function.comp_def, approx, average_second_deriv hf (width_pos _).le hx] using
    (second_tendsto hd).comp width_tendsto_right

/-- This compact estimate also applies to a primitive, hence to the actual
Steklov averages. Only actual derivative bounds are used. -/
theorem quotient_bound {g : ℝ → ℝ} {K : ℝ}
    (hg : ∀ y ∈ Icc a (b + 1), DifferentiableAt ℝ g y)
    (hK : ∀ y ∈ Icc a (b + 1), |deriv g y| ≤ K)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc a b) :
    |(g (x + ε) - g x) / ε| ≤ K := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hg
    (fun y hy => by simpa only [Real.norm_eq_abs] using hK y hy)
    (convex_Icc a (b + 1))
    (show x ∈ Icc a (b + 1) by constructor <;> linarith [hx.1, hx.2])
    (show x + ε ∈ Icc a (b + 1) by constructor <;> linarith [hx.1, hx.2])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hε] at hh
  rw [abs_div, abs_of_pos hε]
  exact (div_le_iff₀ hε).mpr hh

theorem average_bound (hf : ContinuousOn f (Ioi 0)) (ha : 0 < a) {K : ℝ}
    (hK : ∀ y ∈ Icc a (b + 1), |f y| ≤ K)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc a b) : |average f ε x| ≤ K := by
  exact quotient_bound (fun y hy => (primitive_hasDerivAt hf (ha.trans_le hy.1)).differentiableAt)
    (fun y hy => by rw [(primitive_hasDerivAt hf (ha.trans_le hy.1)).deriv]; exact hK y hy)
    hε hε1 hx

theorem first_bound (hf : ContDiffOn ℝ 1 f (Ioi 0)) (ha : 0 < a) {K : ℝ}
    (hK : ∀ y ∈ Icc a (b + 1), |deriv f y| ≤ K)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc a b) : |first f ε x| ≤ K :=
  quotient_bound (fun _y hy =>
    (hf.contDiffAt (isOpen_Ioi.mem_nhds (ha.trans_le hy.1))).differentiableAt one_ne_zero)
    hK hε hε1 hx

theorem second_bound {K : ℝ≥0}
    (hlip : LipschitzOnWith K (deriv f) (Icc a (b + 1)))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc a b) : |second f ε x| ≤ K := by
  have hh := hlip.dist_le_mul (x + ε)
    (show x + ε ∈ Icc a (b + 1) by constructor <;> linarith [hx.1, hx.2])
    x (show x ∈ Icc a (b + 1) by constructor <;> linarith [hx.1, hx.2])
  simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε] at hh
  rw [second, abs_div, abs_of_pos hε]
  exact (div_le_iff₀ hε).mpr hh

/-- Local Lipschitz continuity gives a common compact bound, independent
of the averaging index, for values and both derivatives. -/
theorem exists_uniform_bound (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f)) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, y ∈ Icc a b →
      |approx f n y| ≤ C ∧ |deriv (approx f n) y| ≤ C ∧
        |deriv (deriv (approx f n)) y| ≤ C := by
  have hs : Icc a (b + 1) ⊆ Ioi (0 : ℝ) := fun y hy => ha.trans_le hy.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hs)
  obtain ⟨K, hK⟩ := (hlip.mono hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨max C 0 + max D 0 + K, by positivity, ?_⟩
  intro n y hy
  have hv := average_bound hf.continuousOn ha
    (fun z hz => (show |f z| ≤ C by simpa only [Real.norm_eq_abs] using hC z hz).trans
      (le_max_left C 0)) (width_pos n) (width_le_one n) hy
  have hd := first_bound hf ha
    (fun z hz => (show |deriv f z| ≤ D by simpa only [Real.norm_eq_abs] using hD z hz).trans
      (le_max_left D 0)) (width_pos n) (width_le_one n) hy
  have hdd := second_bound hK (width_pos n) (width_le_one n) hy
  rw [← average_deriv hf.continuousOn (width_pos n).le (ha.trans_le hy.1)] at hd
  rw [← average_second_deriv hf (width_pos n).le (ha.trans_le hy.1)] at hdd
  change |approx f n y| ≤ max C 0 at hv
  change |deriv (approx f n) y| ≤ max D 0 at hd
  change |deriv (deriv (approx f n)) y| ≤ K at hdd
  have hC0 := le_max_right C (0 : ℝ)
  have hD0 := le_max_right D (0 : ℝ)
  have hK0 := K.coe_nonneg
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The genuine second derivatives converge Lebesgue-a.e. on a positive
compact interval; local Lipschitz regularity discharges differentiability. -/
theorem approx_second_deriv_tendsto_ae (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f)) (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ y ∂volume.restrict (Icc a b),
      Tendsto (fun n => deriv (deriv (approx f n)) y) atTop (𝓝 (deriv (deriv f) y)) := by
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy => ha.trans_le hy.1
  obtain ⟨K, hK⟩ := (hlip.mono hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval (deriv f) a b :=
    (show LipschitzOnWith K (deriv f) (uIcc a b) by simpa only [uIcc_of_le hab] using hK).absolutelyContinuousOnInterval
  have hdiff := hac.ae_differentiableAt
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hdiff] with y hy hymem
  exact approx_second_deriv_tendsto hf (hs hymem) (hy (by simpa only [uIcc_of_le hab] using hymem))

end ItoPort.C11Steklov
