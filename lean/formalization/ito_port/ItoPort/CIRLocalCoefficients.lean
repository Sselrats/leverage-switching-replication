import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local and clipped CIR coefficients

The normalized CIR drift is `1 - x` and its diffusion coefficient is
`sqrt (2 * x / F)`. On every interval `[a,b]` with `0 < a ≤ b`, both coefficients
are Lipschitz. Composing them with the explicit clipping map gives globally
Lipschitz coefficients that agree with the original coefficients on `[a,b]`.

These are deterministic coefficient estimates. No stochastic equation,
local solution, stopping-time identification, or global CIR process is constructed.
-/

noncomputable section

namespace ItoPort.CIRLocalCoefficients

open Set Filter
open scoped NNReal Topology

/-- The normalized CIR drift. -/
def drift (x : ℝ) : ℝ := 1 - x

/-- The normalized CIR diffusion coefficient. -/
def diffusion (F x : ℝ) : ℝ := Real.sqrt (2 * x / F)

/-- Explicit clipping to a closed interval, without a proof argument in the definition. -/
def clip (a b x : ℝ) : ℝ := max a (min b x)

/-- The drift after clipping the state. -/
def clippedDrift (a b x : ℝ) : ℝ := drift (clip a b x)

/-- The diffusion coefficient after clipping the state. -/
def clippedDiffusion (F a b x : ℝ) : ℝ := diffusion F (clip a b x)

/-- The derivative bound determined by the strictly positive lower endpoint. -/
def diffusionConstant (F a : ℝ) : ℝ≥0 :=
  Real.toNNReal ((2 / F) / (2 * Real.sqrt (2 * a / F)))

theorem coe_diffusionConstant {F a : ℝ} (hF : 0 < F) :
    (diffusionConstant F a : ℝ) = (2 / F) / (2 * Real.sqrt (2 * a / F)) := by
  apply Real.coe_toNNReal
  positivity

theorem clip_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clip a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clip_eq {a b x : ℝ} (hx : x ∈ Icc a b) : clip a b x = x := by
  simp only [clip, min_eq_right hx.2, max_eq_right hx.1]

theorem clip_lipschitz (a b : ℝ) : LipschitzWith 1 (clip a b) :=
  (LipschitzWith.id.const_min b).const_max a

theorem drift_lipschitz : LipschitzWith 1 drift := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [drift, Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]

theorem diffusion_hasDerivAt {F x : ℝ} (hF : 0 < F) (hx : 0 < x) :
    HasDerivAt (diffusion F) ((2 / F) / (2 * Real.sqrt (2 * x / F))) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y / F) (2 / F) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).div_const F
  exact hlin.sqrt (ne_of_gt (by positivity))

/-- The positive lower endpoint bounds the actual derivative of the square-root coefficient. -/
theorem diffusion_derivative_bound {F a x : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hax : a ≤ x) :
    ‖(2 / F) / (2 * Real.sqrt (2 * x / F))‖₊ ≤ diffusionConstant F a := by
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, coe_diffusionConstant hF, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hax (by norm_num)) hF.le))
    (by norm_num)

/-- On an arbitrary positive interval, the diffusion has an explicit Lipschitz constant. -/
theorem diffusion_lipschitzOn {F a b : ℝ} (hF : 0 < F) (ha : 0 < a) :
    LipschitzOnWith (diffusionConstant F a) (diffusion F) (Icc a b) := by
  apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc a b)
    (fun x hx => (diffusion_hasDerivAt hF (ha.trans_le hx.1)).hasDerivWithinAt)
  intro x hx
  exact diffusion_derivative_bound hF ha hx.1

theorem drift_lipschitzOn (a b : ℝ) : LipschitzOnWith 1 drift (Icc a b) :=
  drift_lipschitz.lipschitzOnWith

/-- The square-root coefficient is locally Lipschitz on the strictly positive state space. -/
theorem diffusion_locallyLipschitzOn {F : ℝ} (hF : 0 < F) :
    LocallyLipschitzOn (Ioi 0) (diffusion F) := by
  intro x hx
  change 0 < x at hx
  refine ⟨diffusionConstant F (x / 2), Icc (x / 2) (x + 1), ?_,
    diffusion_lipschitzOn hF (by linarith)⟩
  exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))

theorem clippedDrift_eq {a b x : ℝ} (hx : x ∈ Icc a b) :
    clippedDrift a b x = drift x := by
  rw [clippedDrift, clip_eq hx]

theorem clippedDiffusion_eq {F a b x : ℝ} (hx : x ∈ Icc a b) :
    clippedDiffusion F a b x = diffusion F x := by
  rw [clippedDiffusion, clip_eq hx]

/-- Clipped drift is globally Lipschitz, including outside the clipping interval. -/
theorem clippedDrift_lipschitz (a b : ℝ) : LipschitzWith 1 (clippedDrift a b) := by
  change LipschitzWith 1 (drift ∘ clip a b)
  simpa only [one_mul] using drift_lipschitz.comp (clip_lipschitz a b)

/-- Clipped diffusion is globally Lipschitz and keeps the same explicit constant. -/
theorem clippedDiffusion_lipschitz {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hab : a ≤ b) : LipschitzWith (diffusionConstant F a) (clippedDiffusion F a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (diffusion_lipschitzOn hF ha).dist_le_mul
    (clip a b x) (clip_mem hab x) (clip a b y) (clip_mem hab y) |>.trans
  simpa only [NNReal.coe_one, one_mul] using
    mul_le_mul_of_nonneg_left ((clip_lipschitz a b).dist_le_mul x y)
      (NNReal.coe_nonneg (diffusionConstant F a))

/-- The clipped state remains uniformly away from zero. -/
theorem clipped_state_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    0 < clip a b x := ha.trans_le (clip_mem hab x).1

theorem clippedDiffusion_pos {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hab : a ≤ b) (x : ℝ) : 0 < clippedDiffusion F a b x := by
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos (by norm_num) (clipped_state_pos ha hab x)) hF

/-- The clipped diffusion is bounded by its upper-endpoint value. -/
theorem clippedDiffusion_le {F a b : ℝ} (hF : 0 < F) (hab : a ≤ b) (x : ℝ) :
    clippedDiffusion F a b x ≤ diffusion F b := by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (clip_mem hab x).2 (by norm_num)) hF.le

/-- The clipped diffusion has a uniformly bounded squared coefficient. -/
theorem clippedDiffusion_sq_le {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hab : a ≤ b) (x : ℝ) : (clippedDiffusion F a b x) ^ 2 ≤ 2 * b / F := by
  change (Real.sqrt (2 * clip a b x / F)) ^ 2 ≤ _
  rw [Real.sq_sqrt (le_of_lt (div_pos
    (mul_pos (by norm_num) (clipped_state_pos ha hab x)) hF))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (clip_mem hab x).2 (by norm_num)) hF.le

/-- The clipped drift is uniformly bounded on the whole real state space. -/
theorem abs_clippedDrift_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    |clippedDrift a b x| ≤ 1 + b := by
  calc
    |clippedDrift a b x| = |1 - clip a b x| := rfl
    _ ≤ |(1 : ℝ)| + |clip a b x| := abs_sub _ _
    _ = 1 + clip a b x := by rw [abs_one, abs_of_pos (clipped_state_pos ha hab x)]
    _ ≤ 1 + b := add_le_add le_rfl (clip_mem hab x).2

end ItoPort.CIRLocalCoefficients

end
