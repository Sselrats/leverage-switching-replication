import Switching.PairCurveSmooth
import Switching.PairPremiumDerivative
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth local charts for actual pair-curve roots

For fixed CIR shape and labels, the parameter is the pair `(premium, level)`.
At any positive simple state root, the implicit function theorem constructs
an actual smooth root chart. Neither the root family nor its regularity is
assumed. The chart is local and need not select a root away from its base point.
-/

noncomputable section
namespace Switching.PairRootChart
open Set Filter
open scoped Topology ContDiff

/-- The premium coefficient is smooth in a positive state, as the difference
of two actual smooth pair curves. -/
theorem leverageCurve_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (i j : ℝ) :
    ContDiffAt ℝ ∞ (PairPremiumDerivative.leverageCurve F i j) x := by
  have heq : PairPremiumDerivative.leverageCurve F i j =
      fun y => PairArea.curve F 1 i j y - PairArea.curve F 0 i j y := by
    funext y
    have h := PairPremiumDerivative.curve_affine F 1 0 i j y
    simp only [sub_zero, one_mul] at h
    linarith
  rw [heq]
  exact (PairCurveSmooth.curve_contDiffAt hF hx 1 i j).sub
    (PairCurveSmooth.curve_contDiffAt hF hx 0 i j)

/-- Joint smoothness uses the actual affine dependence on premium. -/
theorem curve_joint_contDiffAt {F eta x : ℝ} (hF : 1 < F) (hx : 0 < x) (i j : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => PairArea.curve F p.1 i j p.2) (eta, x) := by
  have heq : (fun p : ℝ × ℝ => PairArea.curve F p.1 i j p.2) =
      fun p => PairArea.curve F eta i j p.2 +
        (p.1 - eta) * PairPremiumDerivative.leverageCurve F i j p.2 := by
    funext p
    exact PairPremiumDerivative.curve_affine F p.1 eta i j p.2
  rw [heq]
  have hG : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => PairArea.curve F eta i j p.2) (eta, x) :=
    (PairCurveSmooth.curve_contDiffAt hF hx eta i j).comp (eta, x) contDiffAt_snd
  have hL : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => PairPremiumDerivative.leverageCurve F i j p.2)
      (eta, x) := (leverageCurve_contDiffAt hF hx i j).comp (f := Prod.snd) (eta, x) contDiffAt_snd
  exact hG.add ((contDiffAt_fst.sub contDiffAt_const).mul hL)

def equation (F i j : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  PairArea.curve F z.1.1 i j z.2 - z.1.2

theorem equation_contDiffAt {F eta g x : ℝ} (hF : 1 < F) (hx : 0 < x) (i j : ℝ) :
    ContDiffAt ℝ ∞ (equation F i j) ((eta, g), x) := by
  have hm : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)) ((eta, g), x) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hG := (curve_joint_contDiffAt (eta := eta) hF hx i j).comp ((eta, g), x) hm
  exact hG.sub contDiffAt_fst.snd

theorem equation_state_partial {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x) :
    fderiv ℝ (equation F i j) ((eta, g), x) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      PairPremiumDerivative.stateSlope F eta i j x • ContinuousLinearMap.id ℝ ℝ := by
  have hc := (equation_contDiffAt (eta := eta) (g := g) hF hx i j).differentiableAt (by simp)
  have hd := hc.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (eta, g) x)
  have hd' := ((PairArea.curve_hasDerivAt hF hx eta i j).sub_const g).hasFDerivAt
  have he := hd.unique hd'
  calc
    _ = (1 : ℝ →L[ℝ] ℝ).smulRight (PairPremiumDerivative.stateSlope F eta i j x) := he
    _ = _ := by ext; simp [PairPremiumDerivative.stateSlope, mul_comm]

theorem equation_state_invertible {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) :
    (fderiv ℝ (equation F i j) ((eta, g), x) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  rw [equation_state_partial hF hx]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext
    simp [hs]
  · ext
    simp [hs]

/-- The actual local root chart supplied by the scalar implicit function theorem. -/
def root {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) : ℝ × ℝ → ℝ :=
  (equation_contDiffAt (eta := eta) (g := g) hF hx i j).implicitFunction
    (by simp) (equation_state_invertible hF hx hs)

theorem root_self {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) :
    root (g := g) hF hx hs (eta, g) = x :=
  (equation_contDiffAt (eta := eta) (g := g) hF hx i j).implicitFunction_apply_self
    (by simp) (equation_state_invertible hF hx hs)

theorem root_contDiffAt {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) :
    ContDiffAt ℝ ∞ (root (g := g) hF hx hs) (eta, g) :=
  (equation_contDiffAt (eta := eta) (g := g) hF hx i j).contDiffAt_implicitFunction
    (by simp) (equation_state_invertible hF hx hs)

theorem eventually_curve_root {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (eta, g),
      PairArea.curve F p.1 i j (root (g := g) hF hx hs p) = p.2 := by
  have h := (equation_contDiffAt (eta := eta) (g := g) hF hx i j).eventually_apply_implicitFunction
    (by simp) (equation_state_invertible hF hx hs)
  filter_upwards [h] with p hp
  change PairArea.curve F p.1 i j (root (g := g) hF hx hs p) - p.2 =
    PairArea.curve F eta i j x - g at hp
  rw [he, sub_self] at hp
  exact sub_eq_zero.mp hp

/-- Local uniqueness quantifies over both parameters and the nearby state. -/
theorem eventually_root_unique {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((eta, g), x),
      PairArea.curve F z.1.1 i j z.2 = z.1.2 ↔ root (g := g) hF hx hs z.1 = z.2 := by
  have h := (equation_contDiffAt (eta := eta) (g := g) hF hx i j).eventually_apply_eq_iff_implicitFunction
    (by simp) (equation_state_invertible hF hx hs)
  filter_upwards [h] with z hz
  change equation F i j z = equation F i j ((eta, g), x) ↔
    root (g := g) hF hx hs z.1 = z.2 at hz
  simpa only [equation, he, sub_self, sub_eq_zero] using hz

/-- The full derivative of the actual curve in `(premium,state)` coordinates. -/
theorem curve_joint_hasFDerivAt {F eta x i j : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasFDerivAt (fun p : ℝ × ℝ => PairArea.curve F p.1 i j p.2)
      (PairPremiumDerivative.leverageCurve F i j x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        PairPremiumDerivative.stateSlope F eta i j x • ContinuousLinearMap.snd ℝ ℝ ℝ) (eta, x) := by
  have hG := (PairArea.curve_hasDerivAt hF hx eta i j).hasFDerivAt.comp
    (eta, x) (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (eta, x))
  have hL := ((leverageCurve_contDiffAt hF hx i j).differentiableAt (by simp)).hasFDerivAt.comp
    (eta, x) (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (eta, x))
  have hd := hG.add ((hasFDerivAt_fst (p := (eta, x))).sub_const eta |>.mul hL)
  convert! hd using 1
  · funext p
    exact PairPremiumDerivative.curve_affine F p.1 eta i j p.2
  · apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [PairPremiumDerivative.stateSlope]
    ring

/-- Both root partial derivatives in a single actual Frechet derivative. -/
theorem root_hasFDerivAt {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    HasFDerivAt (root (g := g) hF hx hs)
      ((-PairPremiumDerivative.leverageCurve F i j x /
          PairPremiumDerivative.stateSlope F eta i j x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (eta, g) := by
  let r := root (g := g) hF hx hs
  let D := fderiv ℝ r (eta, g)
  have hr : HasFDerivAt r D (eta, g) :=
    (root_contDiffAt (g := g) hF hx hs).differentiableAt (by simp) |>.hasFDerivAt
  have hx' : 0 < r (eta, g) := by dsimp [r]; rw [root_self]; exact hx
  have hd := (curve_joint_hasFDerivAt (eta := eta) (i := i) (j := j) hF hx').comp
    (eta, g) ((hasFDerivAt_fst).prodMk hr)
  have hid : (fun p : ℝ × ℝ => PairArea.curve F p.1 i j (r p)) =ᶠ[𝓝 (eta, g)] Prod.snd :=
    eventually_curve_root hF hx hs he
  have heq := (hd.congr_of_eventuallyEq hid.symm).unique hasFDerivAt_snd
  have hval (v : ℝ × ℝ) : PairPremiumDerivative.leverageCurve F i j x * v.1 +
      PairPremiumDerivative.stateSlope F eta i j x * D v = v.2 := by
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) heq
    simpa [r, root_self] using hh
  have hD : D = (-PairPremiumDerivative.leverageCurve F i j x /
      PairPremiumDerivative.stateSlope F eta i j x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    change D v = (-PairPremiumDerivative.leverageCurve F i j x /
      PairPremiumDerivative.stateSlope F eta i j x) * v.1 +
      (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ * v.2
    apply (mul_right_inj' hs).mp
    have hv := hval v
    field_simp
    nlinarith
  rw [hD] at hr
  exact hr

/-- Partial derivative in premium, with the level coordinate fixed. -/
theorem root_premium_hasDerivAt {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    HasDerivAt (fun b => root (g := g) hF hx hs (b, g))
      (-PairPremiumDerivative.leverageCurve F i j x / PairPremiumDerivative.stateSlope F eta i j x)
      eta := by
  convert (root_hasFDerivAt hF hx hs he).comp_hasDerivAt eta
    ((hasDerivAt_id eta).prodMk (hasDerivAt_const eta g)) using 1
  · rfl
  · simp

/-- Partial derivative in the area level, with premium fixed. -/
theorem root_level_hasDerivAt {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    HasDerivAt (fun v => root (g := g) hF hx hs (eta, v))
      (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ g := by
  convert (root_hasFDerivAt hF hx hs he).comp_hasDerivAt g
    ((hasDerivAt_const g eta).prodMk (hasDerivAt_id g)) using 1
  · rfl
  · simp

theorem root_tendsto {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) :
    Tendsto (root (g := g) hF hx hs) (𝓝 (eta, g)) (𝓝 x) := by
  simpa only [root_self] using (root_contDiffAt (g := g) hF hx hs).continuousAt.tendsto

theorem root_eventually_pos {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (eta, g), 0 < root (g := g) hF hx hs p :=
  (root_tendsto (g := g) hF hx hs).eventually (eventually_gt_nhds hx)

/-- For increasing labels with positive midpoint, the unique nonsimple
positive state is the peak. Premium positivity is not needed for this implication. -/
theorem stateSlope_ne_zero_of_ne_peak {F eta x i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : 0 < (i + j) / 2) (hx : 0 < x)
    (hne : x ≠ PairArea.peak eta i j) : PairPremiumDerivative.stateSlope F eta i j x ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (PairPremiumDerivative.stateSlope_pos hF hij hm hx hlt).ne'
  · exact (PairPremiumDerivative.stateSlope_neg hF hij hm hx hgt).ne

/-- A proof-independent existence package for the constructed actual root chart. -/
theorem exists_root_chart {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    ∃ r : ℝ × ℝ → ℝ, r (eta, g) = x ∧ ContDiffAt ℝ ∞ r (eta, g) ∧
      HasFDerivAt r
        ((-PairPremiumDerivative.leverageCurve F i j x /
            PairPremiumDerivative.stateSlope F eta i j x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (PairPremiumDerivative.stateSlope F eta i j x)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (eta, g) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (eta, g), 0 < r p ∧ PairArea.curve F p.1 i j (r p) = p.2) ∧
      (∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((eta, g), x),
        PairArea.curve F z.1.1 i j z.2 = z.1.2 ↔ r z.1 = z.2) :=
  ⟨root (g := g) hF hx hs, root_self hF hx hs, root_contDiffAt hF hx hs,
    root_hasFDerivAt hF hx hs he, (root_eventually_pos hF hx hs).and
      (eventually_curve_root hF hx hs he), eventually_root_unique hF hx hs he⟩

/-- The manuscript's positive simple-root geometry discharges the slope hypothesis. -/
theorem exists_root_chart_of_ne_peak {F eta g x i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : 0 < (i + j) / 2) (hx : 0 < x)
    (hne : x ≠ PairArea.peak eta i j) (he : PairArea.curve F eta i j x = g) :
    ∃ r : ℝ × ℝ → ℝ, r (eta, g) = x ∧ ContDiffAt ℝ ∞ r (eta, g) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (eta, g), 0 < r p ∧ PairArea.curve F p.1 i j (r p) = p.2) ∧
      (∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 ((eta, g), x),
        PairArea.curve F z.1.1 i j z.2 = z.1.2 ↔ r z.1 = z.2) := by
  obtain ⟨r, hr, hc, _, heq, hu⟩ := exists_root_chart hF hx
    (stateSlope_ne_zero_of_ne_peak hF hij hm hx hne) he
  exact ⟨r, hr, hc, heq, hu⟩

/-- A fixed finite regularity order holds throughout a neighborhood of the
base parameters, together with positivity and the actual root equation. -/
theorem root_eventually_spec {F eta g x i j : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F eta i j x ≠ 0)
    (he : PairArea.curve F eta i j x = g) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (eta, g),
      ContDiffAt ℝ 3 (root (g := g) hF hx hs) p ∧
      0 < root (g := g) hF hx hs p ∧
      PairArea.curve F p.1 i j (root (g := g) hF hx hs p) = p.2 := by
  have hc : ContDiffAt ℝ 3 (root (g := g) hF hx hs) (eta, g) :=
    (root_contDiffAt hF hx hs).of_le (by simp)
  exact (hc.eventually (by norm_num)).and
    ((root_eventually_pos hF hx hs).and (eventually_curve_root hF hx hs he))

end Switching.PairRootChart
end
