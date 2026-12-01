import Switching.GeneralPairActiveRoots
import Switching.PairCurveSmooth
import Switching.PairAreaQuadraticBounds
import Switching.CubicAreaInversion
import Switching.PairSmallCostAsymptotic

/-!
# Leading widths of the actual canonical pair band

The canonical roots are the inverse-branch roots at the actual balanced
measure value. Evaluating the actual local quadratic bounds at these roots
determines each root distance divided by the square root of the deficit.
No higher-order root remainder or higher-order value expansion is claimed.
-/

noncomputable section
namespace Switching.PairBandWidthAsymptotic
open Set Filter
open scoped Topology

def deficit (F eta i j cost : ℝ) : ℝ :=
  PairArea.curve F eta i j (PairArea.peak eta i j) - GeneralPairActiveRoots.value F eta i j cost

def lowerWidth (F eta i j cost : ℝ) : ℝ :=
  PairArea.peak eta i j - GeneralPairActiveRoots.lower F eta i j cost

def upperWidth (F eta i j cost : ℝ) : ℝ :=
  GeneralPairActiveRoots.upper F eta i j cost - PairArea.peak eta i j

theorem eventually_deficit_pos {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < deficit F eta i j cost := by
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij] with cost hb
  exact PairAreaQuadraticBounds.deficit_pos hb

theorem squared_ratio_bounds {D t aLo aHi : ℝ} (hD : 0 < D) (haLo : 0 < aLo) (haHi : 0 < aHi)
    (hl : aLo * t ^ 2 ≤ D) (hh : D ≤ aHi * t ^ 2) :
    1 / aHi ≤ t ^ 2 / D ∧ t ^ 2 / D ≤ 1 / aLo := by
  constructor
  · apply (div_le_div_iff₀ haHi hD).mpr
    nlinarith
  · apply (div_le_div_iff₀ hD haLo).mpr
    nlinarith

/-- Any actual root converging to the nondegenerate peak obeys the squared
width ratio. The premises are root identities and convergence, not the ratio. -/
theorem root_sq_div_deficit_tendsto {F eta i j : ℝ} {z : ℝ → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hz : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (PairArea.peak eta i j)))
    (hroot : ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      PairArea.curve F eta i j (z cost) = GeneralPairActiveRoots.value F eta i j cost) :
    Tendsto (fun cost => (z cost - PairArea.peak eta i j) ^ 2 / deficit F eta i j cost)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / PairCurveSmooth.peakCurvature F eta i j)) := by
  let A := PairCurveSmooth.peakCurvature F eta i j
  have hA : 0 < A := PairCurveSmooth.peakCurvature_pos hF heta hi hij
  have hLo : Tendsto (fun ε : ℝ => 1 / (A / 2 + ε)) (𝓝[>] 0) (𝓝 (2 / A)) := by
    have hh : ContinuousAt (fun ε : ℝ => 1 / (A / 2 + ε)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by dsimp; linarith)
    simpa only [add_zero, one_div_div] using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hHi : Tendsto (fun ε : ℝ => 1 / (A / 2 - ε)) (𝓝[>] 0) (𝓝 (2 / A)) := by
    have hh : ContinuousAt (fun ε : ℝ => 1 / (A / 2 - ε)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by dsimp; linarith)
    simpa only [sub_zero, one_div_div] using hh.tendsto.mono_left nhdsWithin_le_nhds
  apply CubicAreaInversion.limit_of_parameter_bounds (E := A / 2) (by positivity) hLo hHi
  intro ε hε hεA
  obtain ⟨ρ, hρ, _, hquad⟩ := PairCurveSmooth.exists_quadratic_deficit_bounds hF heta hi hij hε
  have hdist : Tendsto (fun cost => |z cost - PairArea.peak eta i j|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hz.sub_const (PairArea.peak eta i j)).abs
  filter_upwards [hroot, eventually_deficit_pos hF heta hi hij,
    hdist.eventually (eventually_lt_nhds hρ)] with cost hc hD hclose
  have hq := hquad (z cost) hclose.le
  rw [hc] at hq
  exact squared_ratio_bounds hD (by dsimp [A] at hεA ⊢; linarith)
    (by dsimp [A] at hA ⊢; positivity) hq.1 hq.2

theorem lower_sq_div_deficit_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => (lowerWidth F eta i j cost) ^ 2 / deficit F eta i j cost)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / PairCurveSmooth.peakCurvature F eta i j)) := by
  have hz := root_sq_div_deficit_tendsto hF heta hi hij
    (GeneralPairActiveRoots.lower_tendsto_peak hF heta hi hij)
    ((GeneralPairActiveRoots.eventually_band hF heta hi hij).mono fun _ hb => hb.lower_root)
  simpa only [lowerWidth, sub_sq_comm] using hz

theorem upper_sq_div_deficit_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => (upperWidth F eta i j cost) ^ 2 / deficit F eta i j cost)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 / PairCurveSmooth.peakCurvature F eta i j)) :=
  root_sq_div_deficit_tendsto hF heta hi hij
    (GeneralPairActiveRoots.upper_tendsto_peak hF heta hi hij)
    ((GeneralPairActiveRoots.eventually_band hF heta hi hij).mono fun _ hb => hb.upper_root)

theorem lower_div_sqrt_deficit_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => lowerWidth F eta i j cost / Real.sqrt (deficit F eta i j cost))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 / PairCurveSmooth.peakCurvature F eta i j))) := by
  apply (lower_sq_div_deficit_tendsto hF heta hi hij).sqrt.congr'
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij] with cost hb
  rw [Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (show 0 ≤ lowerWidth F eta i j cost from
    (sub_pos.mpr hb.lower_lt_peak).le)]

theorem upper_div_sqrt_deficit_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => upperWidth F eta i j cost / Real.sqrt (deficit F eta i j cost))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 / PairCurveSmooth.peakCurvature F eta i j))) := by
  apply (upper_sq_div_deficit_tendsto hF heta hi hij).sqrt.congr'
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij] with cost hb
  rw [Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (show 0 ≤ upperWidth F eta i j cost from
    (sub_pos.mpr hb.peak_lt_upper).le)]

theorem width_cost_normalization {D cost width : ℝ} (hD : 0 < D) (hc : 0 < cost) :
    width / cost ^ (1 / 3 : ℝ) =
      (width / Real.sqrt D) * Real.sqrt (D / cost ^ (2 / 3 : ℝ)) := by
  have hp : Real.sqrt (cost ^ (2 / 3 : ℝ)) = cost ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
    norm_num
  rw [Real.sqrt_div hD.le, hp]
  have hs : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  field_simp

theorem width_div_cost_pow_tendsto_of_deficit {width D : ℝ → ℝ} {L C : ℝ}
    (hD : ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < D cost)
    (hwidth : Tendsto (fun cost => width cost / Real.sqrt (D cost)) (𝓝[>] 0) (𝓝 L))
    (hdeficit : Tendsto (fun cost => D cost / cost ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun cost => width cost / cost ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (L * Real.sqrt C)) := by
  apply (hwidth.mul hdeficit.sqrt).congr'
  filter_upwards [hD, self_mem_nhdsWithin] with cost hd hc
  exact (width_cost_normalization hd hc).symm

/-- The actual value-deficit asymptotic supplies the one-third cost scale
for the lower root, with the same coefficient as the upper root. -/
theorem lower_div_cost_pow_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => lowerWidth F eta i j cost / cost ^ (1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (PairSmallCostAsymptotic.coefficient F eta i j) *
        Real.sqrt (2 / PairCurveSmooth.peakCurvature F eta i j))) := by
  have hD : Tendsto (fun cost => deficit F eta i j cost / cost ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (PairSmallCostAsymptotic.coefficient F eta i j)) :=
    PairSmallCostAsymptotic.deficit_div_cost_pow_tendsto hF heta hi hij
  have h := width_div_cost_pow_tendsto_of_deficit (eventually_deficit_pos hF heta hi hij)
    (lower_div_sqrt_deficit_tendsto hF heta hi hij) hD
  simpa only [mul_comm] using h

theorem upper_div_cost_pow_tendsto {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => upperWidth F eta i j cost / cost ^ (1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (PairSmallCostAsymptotic.coefficient F eta i j) *
        Real.sqrt (2 / PairCurveSmooth.peakCurvature F eta i j))) := by
  have hD : Tendsto (fun cost => deficit F eta i j cost / cost ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (PairSmallCostAsymptotic.coefficient F eta i j)) :=
    PairSmallCostAsymptotic.deficit_div_cost_pow_tendsto hF heta hi hij
  have h := width_div_cost_pow_tendsto_of_deficit (eventually_deficit_pos hF heta hi hij)
    (upper_div_sqrt_deficit_tendsto hF heta hi hij) hD
  simpa only [mul_comm] using h

end Switching.PairBandWidthAsymptotic
end
