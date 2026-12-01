import ItoPort.ShapeTwoBandTouch
import ItoPort.ShapeTwoNNTransition
import ItoPort.AdjacentControl
import ItoPort.ActualCIRControl
import Switching.PairDeficitFactor
import Switching.PairAreaQuadraticBounds
import Switching.ThetaTaylor

/-!
# A certified positive-cost interval reaching zero

For shape two, premium 3/2 and levels 1,2,3, explicit rational bounds
on the actual Gamma density and flux give quadratic envelopes at the two
peaks. The actual area equation localizes the optimal bands and cancels
the apparent singularity in the smoothing error divided by cost.
No numerical root or asymptotic estimate is an input.
-/

noncomputable section
namespace ItoPort.ShapeTwoZeroAnchor
open Switching Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

/-- The menu of Proposition 4.3. -/
def level : Fin 3 → ℝ := ![1, 2, 3]

def lower (c : ℝ) (r : Fin 2) : ℝ :=
  PairPremiumRegularity.lower 2 c (level r.castSucc) (level r.succ) (3 / 2)

def upper (c : ℝ) (r : Fin 2) : ℝ :=
  PairPremiumRegularity.upper 2 c (level r.castSucc) (level r.succ) (3 / 2)

private theorem density_two (x : ℝ) :
    GammaMeasure.density 2 x = 4 * x / Real.exp (2 * x) := by
  norm_num [GammaMeasure.density, CIRRatio.density, CIRRatio.gammaNormalization,
    Real.exp_neg, div_eq_mul_inv]

private theorem flux_two (x : ℝ) :
    GreenPoisson.flux 2 x = 2 * x ^ 2 / Real.exp (2 * x) := by
  norm_num [GreenPoisson.flux, CIRRatio.flux, CIRRatio.density,
    CIRRatio.gammaNormalization, Real.exp_neg, div_eq_mul_inv]
  ring

private theorem exp_upper : Real.exp (51 / 25 : ℝ) ≤ 8 := by
  apply (ThetaTaylor.exp_le_sum_add 12 (by norm_num) (by norm_num)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Uniform rational bounds on both actual local density/flux windows. -/
theorem density_flux_bounds {x : ℝ} (hx : x ∈ Icc (29 / 50 : ℝ) (51 / 50)) :
    1 / 4 ≤ GammaMeasure.density 2 x ∧ GammaMeasure.density 2 x ≤ 1 ∧
      1 / 12 ≤ GreenPoisson.flux 2 x ∧ GreenPoisson.flux 2 x ≤ 1 / 2 := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have he : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h8 : Real.exp (2 * x) ≤ 8 :=
    (Real.exp_le_exp.mpr (by linarith [hx.2])).trans exp_upper
  have h1 : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have h2 : 2 * x ≤ Real.exp x := by
    have hh := Real.quadratic_le_exp_of_nonneg hx0
    nlinarith [sq_nonneg (x - 1)]
  have hs : Real.exp (2 * x) = (Real.exp x) ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have he4 : 4 * x ≤ Real.exp (2 * x) := by
    rw [hs]
    nlinarith [sq_nonneg (x - 1), mul_self_le_mul_self (by linarith : 0 ≤ 1 + x) h1]
  have he4sq : 4 * x ^ 2 ≤ Real.exp (2 * x) := by
    rw [hs]
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2 * x) h2]
  rw [density_two, flux_two]
  refine ⟨(le_div_iff₀ he).mpr ?_, (div_le_iff₀ he).mpr ?_,
    (le_div_iff₀ he).mpr ?_, (div_le_iff₀ he).mpr ?_⟩
  · nlinarith [hx.1]
  · nlinarith
  · nlinarith [sq_nonneg (x - 29 / 50), hx.1]
  · nlinarith

private theorem peak_bounds {i j : ℝ} (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) :
    0 ≤ i ∧ i < j ∧ 0 < (i + j) / 2 ∧
      3 / 5 ≤ PairArea.peak (3 / 2) i j ∧ PairArea.peak (3 / 2) i j ≤ 1 ∧
      3 / 2 ≤ (j - i) * ((i + j) / 2) ∧ (j - i) * ((i + j) / 2) ≤ 5 / 2 := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [PairArea.peak]

private theorem window_subset {i j y : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
    (hy : y ∈ Icc (PairArea.peak (3 / 2) i j - 1 / 50)
      (PairArea.peak (3 / 2) i j + 1 / 50)) :
    y ∈ Icc (29 / 50 : ℝ) (51 / 50) := by
  have hh := peak_bounds hp
  constructor <;> linarith [hy.1, hy.2, hh.2.2.2.1, hh.2.2.2.2.1]

/-- Actual deficit-factor bounds, obtained by integrating the actual density. -/
theorem factor_bounds {i j h : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) (hh : |h| ≤ 1 / 50) :
    1 / 8 ≤ PairDeficitFactor.factor 2 (3 / 2) i j h ∧
      PairDeficitFactor.factor 2 (3 / 2) i j h ≤ 2 := by
  have hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      PairArea.peak (3 / 2) i j + s * h ∈ Icc (29 / 50 : ℝ) (51 / 50) := by
    intro s hs
    apply window_subset hp
    have hab : |s * h| ≤ 1 / 50 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)).trans (by simpa using hh)
    constructor <;> linarith [(abs_le.mp hab).1, (abs_le.mp hab).2]
  have hcont : Continuous (fun s : ℝ =>
      s * GammaMeasure.density 2 (PairArea.peak (3 / 2) i j + s * h)) :=
    continuous_id.mul ((GammaMeasure.density_continuous (by norm_num)).comp (by fun_prop))
  have hlo := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (show IntervalIntegrable (fun s : ℝ => s / 4) volume 0 1 from (by fun_prop : Continuous _).intervalIntegrable _ _)
    (hcont.intervalIntegrable 0 1) (fun s hs => by
      have hd := (density_flux_bounds (hsegment s hs)).1
      nlinarith [hs.1])
  have hhi := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (continuous_id.intervalIntegrable (μ := volume) 0 1)
    (fun s hs => by
      have hd := (density_flux_bounds (hsegment s hs)).2.1
      simpa using mul_le_mul_of_nonneg_left hd hs.1)
  have hi0 : (1 / 8 : ℝ) ≤ ∫ s in (0 : ℝ)..1,
      s * GammaMeasure.density 2 (PairArea.peak (3 / 2) i j + s * h) := by
    convert hlo using 1
    norm_num [intervalIntegral.integral_div]
  have hi1 : (∫ s in (0 : ℝ)..1,
      s * GammaMeasure.density 2 (PairArea.peak (3 / 2) i j + s * h)) ≤ 1 / 2 := by
    convert hhi using 1
    norm_num
  have hp' := peak_bounds hp
  have hloM := mul_le_mul hp'.2.2.2.2.2.1 hi0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (show 0 ≤ (j - i) * ((i + j) / 2) by linarith [hp'.2.2.2.2.2.1])
  have hhiM := mul_le_mul hp'.2.2.2.2.2.2 hi1 (by linarith : 0 ≤ ∫ s in (0 : ℝ)..1,
    s * GammaMeasure.density 2 (PairArea.peak (3 / 2) i j + s * h)) (by norm_num : (0 : ℝ) ≤ 5 / 2)
  dsimp [PairDeficitFactor.factor]
  constructor <;> linarith

/-- Common explicit quadratic envelopes at both actual pair peaks. -/
theorem quadratic_bounds {i j y : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
    (hy : y ∈ Icc (PairArea.peak (3 / 2) i j - 1 / 50)
      (PairArea.peak (3 / 2) i j + 1 / 50)) :
    (1 / 8 : ℝ) * (y - PairArea.peak (3 / 2) i j) ^ 2 ≤
      PairArea.curve 2 (3 / 2) i j (PairArea.peak (3 / 2) i j) - PairArea.curve 2 (3 / 2) i j y ∧
    PairArea.curve 2 (3 / 2) i j (PairArea.peak (3 / 2) i j) - PairArea.curve 2 (3 / 2) i j y ≤
      2 * (y - PairArea.peak (3 / 2) i j) ^ 2 := by
  have hp' := peak_bounds hp
  have hh : |y - PairArea.peak (3 / 2) i j| ≤ 1 / 50 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have he := PairDeficitFactor.deficit_eq_sq_mul_factor (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) hp'.1 hp'.2.1
    (show |y - PairArea.peak (3 / 2) i j| ≤ PairArea.peak (3 / 2) i j / 2 by
      linarith [hp'.2.2.2.1])
  rw [add_sub_cancel] at he
  rw [he]
  have hf := factor_bounds hp hh
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hf.1 (sq_nonneg (y - PairArea.peak (3 / 2) i j))]
  · nlinarith [mul_le_mul_of_nonneg_right hf.2 (sq_nonneg (y - PairArea.peak (3 / 2) i j))]

/-- A fixed positive parabola forces every sufficiently low-cost actual band
inside its certified neighborhood; no root-location premise is used. -/
theorem band_localization {i j cost g u w : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
    (hb : ActivePairHuber.Band 2 (3 / 2) cost i j g u w)
    (hc : cost ≤ 1 / 10000000) :
    PairArea.peak (3 / 2) i j - 1 / 50 < u ∧
      w < PairArea.peak (3 / 2) i j + 1 / 50 ∧
      PairAreaQuadraticBounds.deficit 2 (3 / 2) i j g < 1 / 20000 := by
  let p := PairArea.peak (3 / 2) i j
  let D := PairAreaQuadraticBounds.deficit 2 (3 / 2) i j g
  have hp' := peak_bounds hp
  have hp0 : (3 / 5 : ℝ) ≤ p := hp'.2.2.2.1
  have hD : D < 1 / 20000 := by
    by_contra hn
    have hDlo : (1 / 20000 : ℝ) ≤ D := le_of_not_gt hn
    have hcomp : ∀ x ∈ Ioi (0 : ℝ),
        QuadraticArea.kernel (1 / 20000) 2 p (1 / 2) x ≤
          PairArea.areaDensity 2 (3 / 2) i j g x := by
      intro x hx
      by_cases hwin : x ∈ Icc (p - 1 / 50) (p + 1 / 50)
      · have hquad := (quadratic_bounds hp hwin).2
        have hflux := (density_flux_bounds (window_subset hp hwin)).2.2.2
        have hq := GreenPoisson.flux_pos hb.parameter hx
        have hnum : (1 / 20000 : ℝ) - 2 * (x - p) ^ 2 ≤
            PairArea.curve 2 (3 / 2) i j x - g := by
          dsimp [D, PairAreaQuadraticBounds.deficit] at hDlo
          linarith
        exact (div_le_div_of_nonneg_left (le_max_right _ _) hq hflux).trans
          (div_le_div_of_nonneg_right (max_le_max_right 0 hnum) hq.le)
      · have hs := PairAreaQuadraticBounds.square_radius_le_of_not_mem
          (by norm_num : (0 : ℝ) ≤ 1 / 50) hwin
        have hn : (1 / 20000 : ℝ) - 2 * (x - p) ^ 2 ≤ 0 := by nlinarith
        simp only [QuadraticArea.kernel, max_eq_right hn, zero_div]
        exact PairArea.areaDensity_nonneg hb.parameter hx _ _ _ _
    have hi := integral_mono_ae
      ((QuadraticArea.kernel_integrable (p := p) (q := (1 / 2 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 20000) (by norm_num : (0 : ℝ) < 2)).integrableOn
        (s := Ioi (0 : ℝ)))
      (PairAreaQuadraticBounds.areaDensity_integrable hb)
      (ae_restrict_of_forall_mem measurableSet_Ioi hcomp)
    have hr : QuadraticArea.radius (1 / 20000) 2 = (1 / 200 : ℝ) := by
      dsimp [QuadraticArea.radius]
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    rw [QuadraticArea.integral_kernel_Ioi (by norm_num) (by norm_num)
      (show 0 ≤ p - QuadraticArea.radius (1 / 20000) 2 by rw [hr]; linarith), hr] at hi
    change (4 / 3 : ℝ) * (1 / 20000) * (1 / 200) / (1 / 2) ≤
      PairArea.area 2 (3 / 2) i j g at hi
    rw [hb.area_eq] at hi
    linarith
  have hleft : PairArea.curve 2 (3 / 2) i j (p - 1 / 50) < g := by
    have hq := (quadratic_bounds hp (show p - 1 / 50 ∈ Icc (p - 1 / 50) (p + 1 / 50)
      from ⟨le_rfl, by linarith⟩)).1
    dsimp [D, PairAreaQuadraticBounds.deficit] at hD
    dsimp [p] at hq ⊢
    nlinarith
  have hright : PairArea.curve 2 (3 / 2) i j (p + 1 / 50) < g := by
    have hq := (quadratic_bounds hp (show p + 1 / 50 ∈ Icc (p - 1 / 50) (p + 1 / 50)
      from ⟨by linarith, le_rfl⟩)).1
    dsimp [D, PairAreaQuadraticBounds.deficit] at hD
    dsimp [p] at hq ⊢
    nlinarith
  refine ⟨?_, ?_, hD⟩
  · by_contra h
    have hu := le_of_not_gt h
    have hm := (PairArea.curve_strictMonoOn hb.parameter hb.premium hb.labels hb.midpoint).monotoneOn
      ⟨hb.lower_pos.le, hb.lower_lt_peak.le⟩
      (show p - 1 / 50 ∈ Icc 0 p from ⟨by linarith, by linarith⟩) hu
    rw [hb.lower_root] at hm
    linarith
  · by_contra h
    have hw := le_of_not_gt h
    have hm := (PairArea.curve_strictAntiOn hb.parameter hb.premium hb.labels hb.midpoint).antitoneOn
      (show p ≤ p + 1 / 50 by linarith) hb.peak_lt_upper.le hw
    rw [hb.upper_root] at hm
    linarith

/-- The genuine area equation cancels the small cost denominator. -/
theorem deficit_sq_le_cost {i j cost g u w : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
    (hb : ActivePairHuber.Band 2 (3 / 2) cost i j g u w)
    (hc : cost ≤ 1 / 10000000) :
    (PairAreaQuadraticBounds.deficit 2 (3 / 2) i j g) ^ 2 ≤ (3 / 500) * cost := by
  let D := PairAreaQuadraticBounds.deficit 2 (3 / 2) i j g
  have hD : 0 < D := PairAreaQuadraticBounds.deficit_pos hb
  have hl := band_localization hp hb hc
  have ha := PairAreaQuadraticBounds.lower_area_bound hb
    (by norm_num : (0 : ℝ) ≤ 1 / 50)
    (show 0 ≤ PairArea.peak (3 / 2) i j - 1 / 50 by
      linarith [(peak_bounds hp).2.2.2.1])
    (by norm_num : (0 : ℝ) < 2) hl.1.le
    (fun y hy => (quadratic_bounds hp hy).2)
    (fun y hy => (density_flux_bounds (window_subset hp hy)).2.2.2)
  rw [hb.area_eq] at ha
  change (4 / 3 : ℝ) * D * Real.sqrt (D / 2) / (1 / 2) ≤ 2 * cost at ha
  have hs := Real.sqrt_nonneg (D / 2)
  have hs2 : Real.sqrt (D / 2) ^ 2 = D / 2 := Real.sq_sqrt (by positivity)
  have hmul : D * Real.sqrt (D / 2) ≤ 3 * cost / 4 := by linarith
  have hsmall : Real.sqrt (D / 2) < 1 / 250 := by
    by_contra hn
    have hh : (1 / 250 : ℝ) ≤ Real.sqrt (D / 2) := le_of_not_gt hn
    have hdlo : (2 / 62500 : ℝ) ≤ D := by nlinarith
    have hprod := mul_le_mul hdlo hh (by norm_num : (0 : ℝ) ≤ 1 / 250) hD.le
    nlinarith
  have heq : D ^ 2 = 2 * Real.sqrt (D / 2) * (D * Real.sqrt (D / 2)) := by
    nlinarith [congrArg (fun z : ℝ => D * z) hs2]
  change D ^ 2 ≤ (3 / 500) * cost
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * Real.sqrt (D / 2) by positivity)
  have hh' := mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ cost by exact hb.cost_pos.le)
  nlinarith

/-- Even the narrower original Huber smoothing satisfies the explicit
uniform margin throughout 0 < cost ≤ 10⁻⁷. -/
theorem smoothing_error_lt {i j cost g u w x : ℝ}
    (hp : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
    (hb : ActivePairHuber.Band 2 (3 / 2) cost i j g u w)
    (hc : cost ≤ 1 / 10000000) (hx : x ∈ Icc u w) :
    (x / 2) / cost *
      ((PairArea.curve 2 (3 / 2) i j (PairArea.peak (3 / 2) i j) - g) /
        GreenPoisson.flux 2 x) ^ 2 < (13 / 25 : ℝ) := by
  have hl := band_localization hp hb hc
  have hw : x ∈ Icc (PairArea.peak (3 / 2) i j - 1 / 50)
      (PairArea.peak (3 / 2) i j + 1 / 50) :=
    ⟨hl.1.le.trans hx.1, hx.2.trans hl.2.1.le⟩
  have hxw := window_subset hp hw
  have hq := (density_flux_bounds hxw).2.2.1
  have hD := deficit_sq_le_cost hp hb hc
  have hq0 : 0 < GreenPoisson.flux 2 x := by linarith
  have hsquare : (1 / 144 : ℝ) ≤ (GreenPoisson.flux 2 x) ^ 2 := by nlinarith
  have hx0 : 0 ≤ x := by linarith [hxw.1]
  have hc0 := hb.cost_pos
  let D := PairAreaQuadraticBounds.deficit 2 (3 / 2) i j g
  have herr : (x / 2) / cost * (D / GreenPoisson.flux 2 x) ^ 2 ≤ (2754 / 6250 : ℝ) := by
    have heq : (x / 2) / cost * (D / GreenPoisson.flux 2 x) ^ 2 =
        (x * D ^ 2) / (2 * cost * GreenPoisson.flux 2 x ^ 2) := by ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : 0 < 2 * cost * GreenPoisson.flux 2 x ^ 2)).mpr
    have h1 := mul_le_mul_of_nonneg_left hD hx0
    have h2 := mul_le_mul_of_nonneg_right hxw.2 hb.cost_pos.le
    have h3 := mul_le_mul_of_nonneg_left hsquare hb.cost_pos.le
    change x * D ^ 2 ≤ x * (3 / 500 * cost) at h1
    nlinarith
  change (x / 2) / cost * (D / GreenPoisson.flux 2 x) ^ 2 < 13 / 25
  exact herr.trans_lt (by norm_num)

theorem level_nonnegative (k : Fin 3) : 0 ≤ level k := by
  fin_cases k <;> norm_num [level]

theorem level_strictMono : StrictMono level := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [level]
  norm_num

private theorem adjacent_pair (r : Fin 2) :
    (level r.castSucc = 1 ∧ level r.succ = 2) ∨
      (level r.castSucc = 2 ∧ level r.succ = 3) := by
  fin_cases r <;> norm_num [level]

/-- These are the actual optimal pair bands, not separately chosen roots. -/
theorem actual_band {c : ℝ} (hc : 0 < c) (hsmall : c ≤ 1 / 10000000) (r : Fin 2) :
    ActivePairHuber.Band 2 (3 / 2) c (level r.castSucc) (level r.succ)
      (SmallCostAdjacentLower.pairValue 2 (3 / 2) level c r) (lower c r) (upper c r) := by
  have ha := ShapeTwoBandTouch.bothActive hc (show c ≤ 38 / 625 by linarith)
  have har : PairPremiumRegularity.Active 2 c (level r.castSucc) (level r.succ) (3 / 2) := by
    fin_cases r
    · simpa [level] using ha.2.1
    · simpa [level] using ha.2.2
  have hr := PairPremiumRegularity.roots_spec (by norm_num : (1 : ℝ) < 2) hc
    (level_nonnegative r.castSucc) (SmallCostAdjacentLower.adjacent_level_lt level_strictMono r) har
  exact ⟨by norm_num, by norm_num, hc,
    SmallCostAdjacentLower.adjacent_level_lt level_strictMono r,
    SmallCostAdjacentLower.midpoint_pos level_nonnegative level_strictMono r,
    hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Quantitative original smoothing criteria on the entire open-at-zero interval. -/
theorem bands {c : ℝ} (hc : 0 < c) (hsmall : c ≤ 1 / 10000000) :
    SmallCostAdjacentCriteria.Bands 2 (3 / 2) level c (lower c) (upper c) (fun _ => 13 / 25) := by
  have hb := actual_band hc hsmall
  have hloc := fun r => band_localization (adjacent_pair r) (hb r) hsmall
  have hsep : ∀ r s : Fin 2, r < s → upper c s < lower c r := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> norm_num at hrs
    have hu := (hloc 0).1
    have hw := (hloc 1).2.1
    norm_num [level, PairArea.peak] at hu hw
    change upper c 1 < lower c 0
    linarith
  refine ⟨⟨fun r => (hb r).lower_pos, fun r => (hb r).lower_lt_peak,
    fun r => (hb r).peak_lt_upper, fun r s hrs => (hsep r s hrs).le,
    fun r => (hb r).lower_root, fun r => (hb r).upper_root,
    fun r => (hb r).area_eq, ?_⟩, hsep, (by intro r; norm_num), ?_, ?_⟩
  · intro r
    exact PairBandValue.objective_eq_of_roots (hb r).parameter (hb r).premium
      (hb r).labels (hb r).midpoint (hb r).lower_pos (hb r).lower_lt_peak
      (hb r).peak_lt_upper (hb r).lower_root (hb r).upper_root (hb r).area_eq
  · intro r x hx k hkl hku
    have hwindow : x ∈ Icc (PairArea.peak (3 / 2) (level r.castSucc) (level r.succ) - 1 / 50)
        (PairArea.peak (3 / 2) (level r.castSucc) (level r.succ) + 1 / 50) :=
      ⟨(hloc r).1.le.trans hx.1, hx.2.trans (hloc r).2.1.le⟩
    fin_cases r <;> fin_cases k
    all_goals first | exact (hkl rfl).elim | exact (hku rfl).elim | skip
    all_goals
      norm_num [level] at hwindow ⊢
      apply le_sub_iff_add_le.mpr
      apply le_min
      all_goals
        norm_num [level, PairArea.peak] at hwindow
        dsimp [GeneratorIdentity.reward]
        linarith [hwindow.1, hwindow.2]
  · intro r x hx
    exact smoothing_error_lt (adjacent_pair r) (hb r) hsmall hx

private theorem incrementSum_eq (c : ℝ) :
    SmallCostAdjacentLower.incrementSum 2 (3 / 2) level c =
      CertifiedNNTransition.gain 2 (3 / 2) c := by
  norm_num [SmallCostAdjacentLower.incrementSum, SmallCostAdjacentLower.pairValue,
    level, Fin.sum_univ_two, PairCost.meanReward, CertifiedNNTransition.gain,
    CertifiedNNTransition.auxiliary, CertifiedNNTransition.pairValue, PairPremiumRegularity.value]
  ring

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : ProbabilityTheory.IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hsmall : c ≤ 1 / 10000000)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont
  2 x (by norm_num) hx

include hnull hsmall

/-- Actual full-policy value equality at every strictly positive cost at or
below the explicit zero anchor, from every prescribed initial label. -/
theorem value_eq_incrementSum (initialLabel : Fin 3) :
    CIRSwitchingControl.value S level (fun _ => 0) (3 / 2) c hc.le 𝓕 initialLabel =
      (SmallCostAdjacentLower.incrementSum 2 (3 / 2) level c : EReal) := by
  exact AdjacentControl.value_eq_incrementSum hBF hBmeas hBcont hnull 2 x (by norm_num) hx
    (by norm_num) hc level_nonnegative level_strictMono (bands hc hsmall) initialLabel

/-- Genuine adjacent-policy attainment, finite expected switch counts, and
expected-average convergence on the same explicit interval. -/
theorem exists_optimal_adjacent (initialLabel : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
      CIRSwitchingControl.gain S level (fun _ => 0) (3 / 2) c hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) (3 / 2) c hc.le 𝓕 initialLabel ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) (3 / 2) c hc.le p t.toNNReal /
          (t : EReal)) atTop
        (𝓝 (SmallCostAdjacentLower.incrementSum 2 (3 / 2) level c : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  exact AdjacentControl.exists_optimal_adjacent hBF hBmeas hBcont hnull 2 x (by norm_num) hx
    (by norm_num) hc level_nonnegative level_strictMono (bands hc hsmall) initialLabel

/-- A uniform consumer shared with the finite-cost cover: the full and
adjacent values coincide, with one actual adjacent optimizer and its limit. -/
theorem adjacent_optimal (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal S c hc.le 𝓕 initial := by
  have hv := value_eq_incrementSum hBF hBmeas hBcont hnull hx hc hsmall initial
  rw [incrementSum_eq] at hv
  obtain ⟨p, hgp, hcount, hlim, hadj⟩ :=
    exists_optimal_adjacent hBF hBmeas hBcont hnull hx hc hsmall initial
  rw [incrementSum_eq] at hlim
  have hp : CompatibleAdjacentUpper.Adjacent p := by
    filter_upwards [hadj] with outcome ho
    intro n hn
    simpa only [Nat.add_sub_cancel] using ho (n + 1) (by omega) hn
  have hgain := hgp.trans hv
  have hva : CompatibleAdjacentUpper.value S (3 / 2) c hc.le 𝓕 initial =
      (CertifiedNNTransition.gain 2 (3 / 2) c : EReal) := by
    apply le_antisymm
    · exact (CompatibleAdjacentUpper.value_le_full S (3 / 2) c hc.le).trans hv.le
    · rw [← hgain]
      exact CompatibleAdjacentUpper.gain_le_value S (3 / 2) c hc.le p hp
  exact ⟨hv, hva, p, hp, hcount, hlim, hgain⟩

end ActualControl

/-- The same explicit anchor on an a.e.-continuous Brownian basis. -/
theorem value_eq_incrementSum_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : ProbabilityTheory.IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hsmall : c ≤ 1 / 10000000)
    (initial : Fin 3) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx)
      level (fun _ => 0) (3 / 2) c hc.le 𝓕 initial =
        (SmallCostAdjacentLower.incrementSum 2 (3 / 2) level c : EReal) :=
  value_eq_incrementSum (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    hx hc hsmall initial

/-- Actual optimal adjacent policies at every cost in (0,10⁻⁷], with no
all-path continuity strengthening of the supplied Brownian driver. -/
theorem exists_optimal_adjacent_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : ProbabilityTheory.IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hsmall : c ≤ 1 / 10000000)
    (initial : Fin 3) :
    let S := ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CIRSwitchingControl.gain S level (fun _ => 0) (3 / 2) c hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) (3 / 2) c hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) (3 / 2) c hc.le p t.toNNReal /
          (t : EReal)) atTop
        (𝓝 (SmallCostAdjacentLower.incrementSum 2 (3 / 2) level c : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) :=
  exists_optimal_adjacent (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    hx hc hsmall initial

/-- The uniform adjacent-optimality consumer on the a.e.-continuous basis. -/
theorem adjacent_optimal_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : ProbabilityTheory.IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hsmall : c ≤ 1 / 10000000)
    (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal
      (ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx) c hc.le 𝓕 initial :=
  adjacent_optimal (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    hx hc hsmall initial

end ItoPort.ShapeTwoZeroAnchor
