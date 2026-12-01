import ItoPort.AdjacentBiasGrowth
import ItoPort.PiecewiseTaylor

/-!
# Compact second-derivative bounds from actual CIR generator estimates

On a compact interval inside the positive state space, the coefficient
`x/F` is bounded away from zero. A two-sided generator growth estimate and
a bounded first derivative therefore bound the actual second derivative.
This supplies the additional regularity needed by the piecewise Itô proof;
piecewise C² regularity alone would not imply such a bound.
-/

noncomputable section
namespace ItoPort.CIRBiasRegularity

open Set Switching

/-- An algebraic estimate for the actual second derivative, with an explicit
constant. No differentiability assumption is needed for this identity-based
estimate because the CIR generator is defined using these same derivatives. -/
theorem second_deriv_abs_le {F a b x K C : ℝ} {f : ℝ → ℝ}
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (hC : 0 ≤ C)
    (hslope : |deriv f x| ≤ K)
    (hgen : |GeneratorIdentity.generator F f x| ≤ C * (1 + x)) :
    |deriv (deriv f) x| ≤ ((C + K) * (1 + b)) / (a / F) := by
  have hx0 : 0 < x := ha.trans_le hx.1
  have hlin : |1 - x| ≤ 1 + b := by
    calc
      _ ≤ |(1 : ℝ)| + |x| := abs_sub _ _
      _ = 1 + x := by rw [abs_one, abs_of_pos hx0]
      _ ≤ 1 + b := by linarith [hx.2]
  have hid : (x / F) * deriv (deriv f) x =
      GeneratorIdentity.generator F f x - (1 - x) * deriv f x := by
    unfold GeneratorIdentity.generator
    ring
  have hb : (x / F) * |deriv (deriv f) x| ≤ (C + K) * (1 + b) := by
    calc
      _ = |(x / F) * deriv (deriv f) x| := by
        rw [abs_mul, abs_of_pos (div_pos hx0 hF)]
      _ ≤ |GeneratorIdentity.generator F f x| + |(1 - x) * deriv f x| := by
        rw [hid]
        exact abs_sub _ _
      _ ≤ C * (1 + b) + (1 + b) * K := by
        apply add_le_add
          (hgen.trans (mul_le_mul_of_nonneg_left (show 1 + x ≤ 1 + b by linarith [hx.2]) hC))
        rw [abs_mul]
        exact mul_le_mul hlin hslope (abs_nonneg _) (by linarith [hx.2])
      _ = _ := by ring
  apply (le_div_iff₀ (div_pos ha hF)).mpr
  calc
    _ = (a / F) * |deriv (deriv f) x| := mul_comm _ _
    _ ≤ (x / F) * |deriv (deriv f) x| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.1 hF.le) (abs_nonneg _)
    _ ≤ _ := hb

/-- The actual adjacent attaining biases have a common compact second-order
bound at every point outside their finite contact set. -/
theorem adjacent_compact_second_bound {N : ℕ} {F eta cost a b : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k x, x ∈ Icc a b →
      x ∉ AdjacentBiasGrowth.knots u w →
      |iteratedDeriv 2 (AdjacentBias.barBias F eta cost level g u w k) x| ≤ D := by
  obtain ⟨K, hK, hb⟩ := AdjacentBiasGrowth.uniform_bounds (cost := cost) hF hr
  let C := AdjacentBiasGrowth.generatorGrowth eta level g
  have hC : 0 ≤ C := AdjacentBiasGrowth.generatorGrowth_nonneg eta level g
  refine ⟨((C + K) * (1 + b)) / (a / F), ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (add_nonneg hC hK) (by linarith))
      (div_nonneg ha.le (lt_trans zero_lt_one hF).le)
  · intro k x hx hk
    have hx0 : 0 < x := ha.trans_le hx.1
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      second_deriv_abs_le (lt_trans zero_lt_one hF) ha hx hC (hb k x hx0.le).1
        (AdjacentBiasGrowth.generator_abs_le hF hr hx0 hk k)

end ItoPort.CIRBiasRegularity
