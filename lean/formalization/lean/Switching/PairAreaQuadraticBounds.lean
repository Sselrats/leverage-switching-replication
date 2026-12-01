import Switching.ActivePairHuber
import Switching.HighPremiumArea
import Switching.QuadraticArea

/-!
# Quadratic envelopes for the actual pair area

Local quadratic bounds for the actual curve and positive bounds for its
actual flux sandwich the genuine positive-part area. Support localization
is proved from the actual two root equations; integrability is not assumed.
-/

noncomputable section
namespace Switching.PairAreaQuadraticBounds
open Set Filter MeasureTheory
open scoped Topology

def deficit (F eta i j g : ℝ) : ℝ :=
  PairArea.curve F eta i j (PairArea.peak eta i j) - g

variable {F eta cost i j g u w : ℝ}

theorem deficit_pos (hb : ActivePairHuber.Band F eta cost i j g u w) :
    0 < deficit F eta i j g := by
  have hs := PairArea.superlevel_eq_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hp : PairArea.peak eta i j ∈ {x : ℝ | 0 < x ∧ g < PairArea.curve F eta i j x} := by
    rw [hs]
    exact ⟨hb.lower_lt_peak, hb.peak_lt_upper⟩
  exact sub_pos.mpr hp.2

theorem areaDensity_integrable (hb : ActivePairHuber.Band F eta cost i j g u w) :
    IntegrableOn (PairArea.areaDensity F eta i j g) (Ioi 0) :=
  HighPremiumArea.areaDensity_integrable_of_lower_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root le_rfl

theorem areaDensity_zero_of_not_mem_band (hb : ActivePairHuber.Band F eta cost i j g u w)
    {x : ℝ} (hx : 0 < x) (hout : x ∉ Ioo u w) : PairArea.areaDensity F eta i j g x = 0 := by
  have hs := PairArea.superlevel_eq_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root
  have hle : PairArea.curve F eta i j x ≤ g := by
    by_contra h
    exact hout (hs ▸ (show 0 < x ∧ g < PairArea.curve F eta i j x from ⟨hx, lt_of_not_ge h⟩))
  simp only [PairArea.areaDensity, max_eq_right (sub_nonpos.mpr hle), zero_div]

theorem square_radius_le_of_not_mem {p ρ x : ℝ} (hρ : 0 ≤ ρ)
    (hx : x ∉ Icc (p - ρ) (p + ρ)) : ρ ^ 2 ≤ (x - p) ^ 2 := by
  have h := not_and_or.mp hx
  rcases h with h | h
  · have hh : x < p - ρ := lt_of_not_ge h
    nlinarith [sq_nonneg (x - p + ρ)]
  · have hh : p + ρ < x := lt_of_not_ge h
    nlinarith [sq_nonneg (x - p - ρ)]

theorem lower_quadratic_le_areaDensity (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aHi qHi x : ℝ} (hρ : 0 ≤ ρ) (haHi : 0 ≤ aHi)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ≤
        aHi * (y - PairArea.peak eta i j) ^ 2)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      GreenPoisson.flux F y ≤ qHi)
    (hsmall : deficit F eta i j g ≤ aHi * ρ ^ 2) (hx : 0 < x) :
    max (deficit F eta i j g - aHi * (x - PairArea.peak eta i j) ^ 2) 0 / qHi ≤
      PairArea.areaDensity F eta i j g x := by
  by_cases hxI : x ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ)
  · have hn : deficit F eta i j g - aHi * (x - PairArea.peak eta i j) ^ 2 ≤
        PairArea.curve F eta i j x - g := by
      have hh := hquad x hxI
      dsimp [deficit]
      linarith
    have hqpos := GreenPoisson.flux_pos hb.parameter hx
    exact (div_le_div_of_nonneg_left (le_max_right _ _) hqpos (hq x hxI)).trans
      (div_le_div_of_nonneg_right (max_le_max_right 0 hn) hqpos.le)
  · have hs := mul_le_mul_of_nonneg_left (square_radius_le_of_not_mem hρ hxI) haHi
    have hn : deficit F eta i j g - aHi * (x - PairArea.peak eta i j) ^ 2 ≤ 0 := by linarith
    rw [max_eq_right hn, zero_div]
    exact PairArea.areaDensity_nonneg hb.parameter hx eta i j g

theorem areaDensity_le_upper_quadratic (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aLo qLo x : ℝ} (hqLo : 0 < qLo)
    (hu : PairArea.peak eta i j - ρ ≤ u) (hw : w ≤ PairArea.peak eta i j + ρ)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      aLo * (y - PairArea.peak eta i j) ^ 2 ≤
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      qLo ≤ GreenPoisson.flux F y) (hx : 0 < x) :
    PairArea.areaDensity F eta i j g x ≤
      max (deficit F eta i j g - aLo * (x - PairArea.peak eta i j) ^ 2) 0 / qLo := by
  by_cases hxband : x ∈ Ioo u w
  · have hxI : x ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ) :=
      ⟨hu.trans hxband.1.le, hxband.2.le.trans hw⟩
    have hn : PairArea.curve F eta i j x - g ≤
        deficit F eta i j g - aLo * (x - PairArea.peak eta i j) ^ 2 := by
      have hh := hquad x hxI
      dsimp [deficit]
      linarith
    exact (div_le_div_of_nonneg_right (max_le_max_right 0 hn)
      (GreenPoisson.flux_pos hb.parameter hx).le).trans
        (div_le_div_of_nonneg_left (le_max_right _ _) hqLo (hq x hxI))
  · rw [areaDensity_zero_of_not_mem_band hb hx hxband]
    exact div_nonneg (le_max_right _ _) hqLo.le

theorem sqrt_div_le_radius {D a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hsmall : D ≤ a * ρ ^ 2) : Real.sqrt (D / a) ≤ ρ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨hρ, (div_le_iff₀ ha).mpr (by nlinarith [hsmall])⟩

/-- The lower comparison parabola fits in the neighborhood automatically:
evaluate the quadratic bound at the actual lower root. -/
theorem deficit_le_upper_radius_sq (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aHi : ℝ} (hρ : 0 ≤ ρ) (haHi : 0 ≤ aHi)
    (hu : PairArea.peak eta i j - ρ ≤ u)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ≤
        aHi * (y - PairArea.peak eta i j) ^ 2) :
    deficit F eta i j g ≤ aHi * ρ ^ 2 := by
  have huI : u ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ) :=
    ⟨hu, by linarith [hb.lower_lt_peak]⟩
  have hroot := hquad u huI
  rw [hb.lower_root] at hroot
  have hsq : (u - PairArea.peak eta i j) ^ 2 ≤ ρ ^ 2 := by
    have hdist : 0 ≤ PairArea.peak eta i j - u := sub_nonneg.mpr hb.lower_lt_peak.le
    have hle : PairArea.peak eta i j - u ≤ ρ := by linarith
    have hs := (sq_le_sq₀ hdist hρ).mpr hle
    nlinarith [hs]
  exact hroot.trans (mul_le_mul_of_nonneg_left hsq haHi)

/-- The exact lower comparison integral lies entirely in the positive
state space. Its support localization follows from the actual lower root. -/
theorem lower_area_bound (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aHi qHi : ℝ} (hρ : 0 ≤ ρ) (hleft : 0 ≤ PairArea.peak eta i j - ρ)
    (haHi : 0 < aHi) (hu : PairArea.peak eta i j - ρ ≤ u)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ≤
        aHi * (y - PairArea.peak eta i j) ^ 2)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      GreenPoisson.flux F y ≤ qHi) :
    (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aHi) / qHi ≤
      PairArea.area F eta i j g := by
  have hD := (deficit_pos hb).le
  have hsmall := deficit_le_upper_radius_sq hb hρ haHi.le hu hquad
  have hrad := sqrt_div_le_radius haHi hρ hsmall
  have hint : IntegrableOn
      (QuadraticArea.kernel (deficit F eta i j g) aHi (PairArea.peak eta i j) qHi) (Ioi 0) :=
    (QuadraticArea.kernel_integrable hD haHi).integrableOn
  have hmono : (∫ x in Ioi (0 : ℝ),
      QuadraticArea.kernel (deficit F eta i j g) aHi (PairArea.peak eta i j) qHi x) ≤
      PairArea.area F eta i j g := by
    apply integral_mono_ae hint (areaDensity_integrable hb)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact lower_quadratic_le_areaDensity hb hρ haHi.le hquad hq hsmall hx
  rw [QuadraticArea.integral_kernel_Ioi hD haHi
    (show 0 ≤ PairArea.peak eta i j - QuadraticArea.radius (deficit F eta i j g) aHi by
      dsimp [QuadraticArea.radius]; linarith)] at hmono
  exact hmono

/-- The upper comparison parabola may extend outside the positive state
space: its whole-real-line integral is still an upper bound. -/
theorem upper_area_bound (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aLo qLo : ℝ} (haLo : 0 < aLo) (hqLo : 0 < qLo)
    (hu : PairArea.peak eta i j - ρ ≤ u) (hw : w ≤ PairArea.peak eta i j + ρ)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      aLo * (y - PairArea.peak eta i j) ^ 2 ≤
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      qLo ≤ GreenPoisson.flux F y) :
    PairArea.area F eta i j g ≤
      (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aLo) / qLo := by
  have hD := (deficit_pos hb).le
  have hint : Integrable
      (QuadraticArea.kernel (deficit F eta i j g) aLo (PairArea.peak eta i j) qLo) :=
    QuadraticArea.kernel_integrable hD haLo
  calc
    PairArea.area F eta i j g ≤ ∫ x in Ioi (0 : ℝ),
        QuadraticArea.kernel (deficit F eta i j g) aLo (PairArea.peak eta i j) qLo x := by
      apply integral_mono_ae (areaDensity_integrable hb) hint.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact areaDensity_le_upper_quadratic hb hqLo hu hw hquad hq hx
    _ ≤ ∫ x, QuadraticArea.kernel (deficit F eta i j g) aLo (PairArea.peak eta i j) qLo x :=
      setIntegral_le_integral hint (Eventually.of_forall (fun x => QuadraticArea.kernel_nonneg hqLo.le _ _ _ x))
    _ = _ := QuadraticArea.integral_kernel hD haLo

/-- Explicit quadratic/flux envelopes sandwich the genuine pair area.
No final area comparison or asymptotic formula occurs among the premises. -/
theorem area_bounds (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aLo aHi qLo qHi : ℝ} (hρ : 0 ≤ ρ) (hleft : 0 ≤ PairArea.peak eta i j - ρ)
    (haLo : 0 < aLo) (haHi : 0 < aHi) (hqLo : 0 < qLo)
    (hu : PairArea.peak eta i j - ρ ≤ u) (hw : w ≤ PairArea.peak eta i j + ρ)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      aLo * (y - PairArea.peak eta i j) ^ 2 ≤
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ∧
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ≤
        aHi * (y - PairArea.peak eta i j) ^ 2)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      qLo ≤ GreenPoisson.flux F y ∧ GreenPoisson.flux F y ≤ qHi) :
    (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aHi) / qHi ≤
      PairArea.area F eta i j g ∧
    PairArea.area F eta i j g ≤
      (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aLo) / qLo :=
  ⟨lower_area_bound hb hρ hleft haHi hu (fun y hy => (hquad y hy).2) (fun y hy => (hq y hy).2),
    upper_area_bound hb haLo hqLo hu hw (fun y hy => (hquad y hy).1) (fun y hy => (hq y hy).1)⟩

theorem cost_bounds (hb : ActivePairHuber.Band F eta cost i j g u w)
    {ρ aLo aHi qLo qHi : ℝ} (hρ : 0 ≤ ρ) (hleft : 0 ≤ PairArea.peak eta i j - ρ)
    (haLo : 0 < aLo) (haHi : 0 < aHi) (hqLo : 0 < qLo)
    (hu : PairArea.peak eta i j - ρ ≤ u) (hw : w ≤ PairArea.peak eta i j + ρ)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      aLo * (y - PairArea.peak eta i j) ^ 2 ≤
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ∧
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j y ≤
        aHi * (y - PairArea.peak eta i j) ^ 2)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j - ρ) (PairArea.peak eta i j + ρ),
      qLo ≤ GreenPoisson.flux F y ∧ GreenPoisson.flux F y ≤ qHi) :
    (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aHi) / qHi ≤ 2 * cost ∧
    2 * cost ≤ (4 / 3 : ℝ) * deficit F eta i j g * Real.sqrt (deficit F eta i j g / aLo) / qLo := by
  simpa only [hb.area_eq] using area_bounds hb hρ hleft haLo haHi hqLo hu hw hquad hq

end Switching.PairAreaQuadraticBounds
end
