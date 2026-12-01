import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit finite concave majorant agreeing with a concave right tail

The variable is the real scale coordinate, not the positive CIR state. A
bounded-above obstacle with a differentiable concave right tail, eventually
negative slope, and diverging tangent intercept admits the explicit majorant
`min M (tangent at Y)` to the left of `Y`, and the obstacle itself to its right.
The tangent is selected from the stated analytic hypotheses, rather than
assuming existence of a majorant. No stochastic statement is made here.
-/

noncomputable section
namespace ItoPort.ConcaveTailMajorant

open Set Filter
open scoped Topology

/-- The genuine derivative tangent to the obstacle at `Y`. -/
def tangent (v : ℝ → ℝ) (Y x : ℝ) : ℝ :=
  v Y + deriv v Y * (x - Y)

/-- Continue the concave tail to the left by its tangent at the join. -/
def tailExtension (v : ℝ → ℝ) (Y x : ℝ) : ℝ :=
  if x ≤ Y then tangent v Y x else v x

/-- The explicit, finite capped tangent extension. -/
def majorant (v : ℝ → ℝ) (M Y x : ℝ) : ℝ :=
  min M (tailExtension v Y x)

variable {v : ℝ → ℝ} {R M Y x : ℝ}

@[simp] theorem tangent_self (v : ℝ → ℝ) (Y : ℝ) : tangent v Y Y = v Y := by
  simp [tangent]

@[simp] theorem tangent_zero (v : ℝ → ℝ) (Y : ℝ) :
    tangent v Y 0 = v Y - Y * deriv v Y := by
  unfold tangent
  ring

theorem tangent_hasDerivAt (v : ℝ → ℝ) (Y x : ℝ) :
    HasDerivAt (tangent v Y) (deriv v Y) x := by
  change HasDerivAt (fun z => v Y + deriv v Y * (z - Y)) (deriv v Y) x
  convert (hasDerivAt_const x (v Y)).add
    (((hasDerivAt_id x).sub_const Y).const_mul (deriv v Y)) using 1 <;>
    first | (ext z; rfl) | simp

theorem tangent_convex (v : ℝ → ℝ) (Y : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s (tangent v Y) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have he : tangent v Y (a * x + b * y) =
      a * tangent v Y x + b * tangent v Y y := by
    unfold tangent
    linear_combination -(v Y - deriv v Y * Y) * hab
  exact le_of_eq he

theorem tangent_concave (v : ℝ → ℝ) (Y : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConcaveOn ℝ s (tangent v Y) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have he : tangent v Y (a * x + b * y) =
      a * tangent v Y x + b * tangent v Y y := by
    unfold tangent
    linear_combination -(v Y - deriv v Y * Y) * hab
  exact le_of_eq he.symm

/-- A differentiable concave tail lies below each of its derivative tangents. -/
theorem le_tangent (hconc : ConcaveOn ℝ (Ici R) v)
    (hY : R ≤ Y) (hdY : DifferentiableAt ℝ v Y) (hx : R ≤ x) :
    v x ≤ tangent v Y x := by
  rcases lt_trichotomy x Y with hxy | rfl | hyx
  · have h := hconc.deriv_le_slope hx hY hxy hdY
    rw [slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr hxy)).mp h
    unfold tangent
    nlinarith
  · simp
  · have h := hconc.slope_le_deriv hY hx hyx hdY
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    unfold tangent
    nlinarith

/-- Subtracting the tangent leaves a decreasing concave function on its right. -/
theorem tail_deviation_antitone (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hY : R ≤ Y) :
    AntitoneOn (fun x => v x - tangent v Y x) (Ici Y) := by
  have hd : ∀ x ∈ Ici Y, DifferentiableAt ℝ (fun x => v x - tangent v Y x) x := by
    intro x hx
    exact (hdiff x (hY.trans hx)).sub (tangent_hasDerivAt v Y x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici Y)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt) ?_
  intro x hx
  have hyx : Y ≤ x := interior_subset hx
  have he := ((hdiff x (hY.trans hyx)).hasDerivAt.sub (tangent_hasDerivAt v Y x)).deriv
  change deriv (v - tangent v Y) x ≤ 0
  rw [he]
  exact sub_nonpos.mpr (hconc.antitoneOn_deriv (fun z hz => hdiff z hz) hY
    (hY.trans hyx) hyx)

/-- Concavity of the actual tangent extension, including the joining point. -/
theorem tailExtension_concave (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hY : R ≤ Y) :
    ConcaveOn ℝ univ (tailExtension v Y) := by
  have htail : ConcaveOn ℝ (Ici Y) v :=
    hconc.subset (fun _ hx => hY.trans hx) (convex_Ici Y)
  have hg : ConcaveOn ℝ (Ici Y) (fun x => v x - tangent v Y x) :=
    htail.sub (tangent_convex v Y (Ici Y) (convex_Ici Y))
  have hp := concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici
    (concaveOn_const (0 : ℝ) (convex_Iic Y)) hg
    (fun _ _ _ _ _ => le_rfl) (tail_deviation_antitone hconc hdiff hY)
    (by simp : (0 : ℝ) = v Y - tangent v Y Y)
  have hadd := (tangent_concave v Y univ convex_univ).add hp
  convert hadd using 1
  ext x
  by_cases hx : x ≤ Y
  · simp [tailExtension, piecewise, hx]
  · simp [tailExtension, piecewise, hx]

theorem majorant_concave (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hY : R ≤ Y) (M : ℝ) :
    ConcaveOn ℝ univ (majorant v M Y) :=
  (concaveOn_const M convex_univ).inf (tailExtension_concave hconc hdiff hY)

theorem majorant_continuous (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hY : R ≤ Y) (M : ℝ) :
    Continuous (majorant v M Y) :=
  continuousOn_univ.mp ((majorant_concave hconc hdiff hY M).continuousOn isOpen_univ)

theorem majorant_le (v : ℝ → ℝ) (M Y x : ℝ) : majorant v M Y x ≤ M :=
  min_le_left _ _

theorem majorant_eq_left (hx : x ≤ Y) :
    majorant v M Y x = min M (tangent v Y x) := by
  simp [majorant, tailExtension, hx]

theorem majorant_eq_right (hbound : ∀ x, v x ≤ M) (hx : Y ≤ x) :
    majorant v M Y x = v x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [majorant, tailExtension, min_eq_right (hbound Y)]
  · simp [majorant, tailExtension, not_le.mpr hx, min_eq_right (hbound x)]

/-- The negative tangent is above the cap everywhere to the left of `R`. -/
theorem majorant_eq_cap (hY : R ≤ Y) (hslope : deriv v Y ≤ 0)
    (hcap : M ≤ tangent v Y R) (hx : x ≤ R) : majorant v M Y x = M := by
  rw [majorant_eq_left (hx.trans hY), min_eq_left]
  unfold tangent at *
  nlinarith

/-- Dominance follows from the tail supporting line and its height at the tail start. -/
theorem le_majorant (hconc : ConcaveOn ℝ (Ici R) v)
    (hdY : DifferentiableAt ℝ v Y) (hbound : ∀ x, v x ≤ M)
    (hY : R ≤ Y) (hslope : deriv v Y ≤ 0) (hcap : M ≤ tangent v Y R) (x : ℝ) :
    v x ≤ majorant v M Y x := by
  by_cases hxR : x ≤ R
  · rw [majorant_eq_cap hY hslope hcap hxR]
    exact hbound x
  · by_cases hxY : x ≤ Y
    · rw [majorant_eq_left hxY]
      exact le_min (hbound x) (le_tangent hconc hY hdY (le_of_not_ge hxR))
    · rw [majorant_eq_right hbound (le_of_not_ge hxY)]

/-- Divergence of the tangent intercept at zero also forces its value at any
positive tail start to diverge. The lower bound at twice that start is supplied
by concavity; no extra shifted-intercept hypothesis is used. -/
theorem tangent_at_tail_tendsto (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hR : 0 ≤ R)
    (hintercept : Tendsto (fun Y => v Y - Y * deriv v Y) atTop atTop) :
    Tendsto (fun Y => tangent v Y R) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [hintercept.eventually (eventually_ge_atTop (2 * L - v (2 * R))),
    eventually_ge_atTop R] with Y hI hY
  have hsupport := le_tangent hconc hY (hdiff Y hY) (show R ≤ 2 * R by linarith)
  unfold tangent at *
  nlinarith

/-- Choose the actual joining point from the asymptotic hypotheses. -/
theorem exists_join (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hR : 0 ≤ R)
    (hnegative : ∀ᶠ Y in atTop, deriv v Y < 0)
    (hintercept : Tendsto (fun Y => v Y - Y * deriv v Y) atTop atTop) (M : ℝ) :
    ∃ Y, R ≤ Y ∧ deriv v Y < 0 ∧ M ≤ tangent v Y R := by
  have hheight := (tangent_at_tail_tendsto hconc hdiff hR hintercept).eventually
    (eventually_ge_atTop M)
  obtain ⟨Y, hY, hn, ht⟩ := (eventually_ge_atTop R |>.and (hnegative.and hheight)).exists
  exact ⟨Y, hY, hn, ht⟩

/-- Explicit finite concave majorant: it is constant on a left half-line and
agrees exactly with the obstacle on a right half-line. No regularity or lower
bound on the obstacle outside its concave right tail is required. -/
theorem exists_majorant_of_bound (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x) (hbound : ∀ x, v x ≤ M)
    (hnegative : ∀ᶠ Y in atTop, deriv v Y < 0)
    (hintercept : Tendsto (fun Y => v Y - Y * deriv v Y) atTop atTop) :
    ∃ Y, max R 0 ≤ Y ∧ deriv v Y < 0 ∧
      ConcaveOn ℝ univ (majorant v M Y) ∧ Continuous (majorant v M Y) ∧
      (∀ x, v x ≤ majorant v M Y x) ∧ (∀ x, majorant v M Y x ≤ M) ∧
      (∀ x ≤ max R 0, majorant v M Y x = M) ∧
      (∀ x, Y ≤ x → majorant v M Y x = v x) := by
  have hc : ConcaveOn ℝ (Ici (max R 0)) v :=
    hconc.subset (fun _ hx => (le_max_left R 0).trans hx) (convex_Ici _)
  have hd : ∀ x, max R 0 ≤ x → DifferentiableAt ℝ v x :=
    fun x hx => hdiff x ((le_max_left R 0).trans hx)
  obtain ⟨Y, hY, hn, ht⟩ := exists_join hc hd (le_max_right R 0) hnegative hintercept M
  exact ⟨Y, hY, hn, majorant_concave hc hd hY M, majorant_continuous hc hd hY M,
    le_majorant hc (hd Y hY) hbound hY hn.le ht, majorant_le v M Y,
    fun _ hx => majorant_eq_cap hY hn.le ht hx, fun _ hx => majorant_eq_right hbound hx⟩

/-- Bounded-above formulation, suitable as input to the least-envelope construction. -/
theorem exists_majorant (hbounded : BddAbove (range v))
    (hconc : ConcaveOn ℝ (Ici R) v)
    (hdiff : ∀ x, R ≤ x → DifferentiableAt ℝ v x)
    (hnegative : ∀ᶠ Y in atTop, deriv v Y < 0)
    (hintercept : Tendsto (fun Y => v Y - Y * deriv v Y) atTop atTop) :
    ∃ U : ℝ → ℝ, ∃ M Y : ℝ, ConcaveOn ℝ univ U ∧ Continuous U ∧
      (∀ x, v x ≤ U x) ∧ (∀ x, U x ≤ M) ∧
      (∀ x ≤ max R 0, U x = M) ∧ (∀ x, Y ≤ x → U x = v x) := by
  obtain ⟨M, hM⟩ := hbounded
  have hb : ∀ x, v x ≤ M := fun x => hM (mem_range_self x)
  obtain ⟨Y, _, _, hc, hct, hdom, hupper, hleft, hright⟩ :=
    exists_majorant_of_bound hconc hdiff hb hnegative hintercept
  exact ⟨majorant v M Y, M, Y, hc, hct, hdom, hupper, hleft, hright⟩

end ItoPort.ConcaveTailMajorant
