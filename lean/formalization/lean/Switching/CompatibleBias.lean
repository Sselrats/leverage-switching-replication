import Switching.CompatibleAreas
import Switching.HuberGlueBalance

/-!
# The actual three-label compatible bias

Two matched primitives implement the middle continuation equation and its
outer tails. The apparent reciprocal-flux singularities cancel in the sum
outside the middle interval. C1 regularity and a concrete C2 approximation
are obtained at the actual roots, without assuming a full certificate.
-/

noncomputable section
namespace Switching.CompatibleBias
open Set MeasureTheory Filter
open CompatibleAreas
open scoped Topology

def middleSlope (F eta g k x : ℝ) : ℝ :=
  ActivePairBias.entranceSlope F eta 2 g x - k / GreenPoisson.flux F x

def lower (F eta g k gamma a beta x : ℝ) : ℝ :=
  ActivePairBias.lowerBias F eta (coupling F eta g k gamma a beta) 1 3 g a x

def upper (F eta g b x : ℝ) : ℝ := ActivePairBias.upperBias F eta 1 3 g b x

def middleBase (F eta g k gamma beta x : ℝ) : ℝ :=
  SmoothGlue.primitive (ActivePairBias.entranceSlope F eta 3 g)
    (middleSlope F eta g k) gamma x +
  SmoothGlue.primitive (fun _ => 0)
    (fun y => ActivePairBias.tailSlope F eta 1 g y - middleSlope F eta g k y) beta x

def middle (F eta g k gamma a beta x : ℝ) : ℝ :=
  middleBase F eta g k gamma beta x + lower F eta g k gamma a beta beta -
    middleBase F eta g k gamma beta beta

def bias (F eta cost g k gamma a b beta : ℝ) : Fin 3 → ℝ → ℝ :=
  ![lower F eta g k gamma a beta, (fun x => middle F eta g k gamma a beta x - cost),
    upper F eta g b]

theorem middleSlope_sub_entrance {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta g k : ℝ) :
    middleSlope F eta g k x - ActivePairBias.entranceSlope F eta 3 g x =
      (middleIncrement F eta x - k) / GreenPoisson.flux F x := by
  have htheta := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at htheta
  rw [middleSlope, ActivePairBias.entranceSlope, ActivePairBias.entranceSlope,
    ← htheta, middleIncrement_eq]
  unfold PairCost.meanReward
  field_simp [(GreenPoisson.flux_pos hF hx).ne']
  ring

theorem middleSlope_sub_tail {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta g k : ℝ) :
    middleSlope F eta g k x - ActivePairBias.tailSlope F eta 1 g x =
      (g - k - PairArea.curve F eta 1 2 x) / GreenPoisson.flux F x := by
  have he := ActivePairBias.slope_sub_eq hF hx eta 1 2 g
  unfold middleSlope
  rw [show ActivePairBias.entranceSlope F eta 2 g x - k / GreenPoisson.flux F x -
      ActivePairBias.tailSlope F eta 1 g x =
      (ActivePairBias.entranceSlope F eta 2 g x - ActivePairBias.tailSlope F eta 1 g x) -
        k / GreenPoisson.flux F x by ring, he]
  ring

theorem middleSlope_contDiffOn {F : ℝ} (hF : 1 < F) (eta g k : ℝ) :
    ContDiffOn ℝ 1 (middleSlope F eta g k) (Ioi 0) := by
  intro x hx
  exact ((ActivePairBias.entranceSlope_contDiff_one hF eta 2 g).contDiffAt.sub
    (contDiffAt_const.div ((PairCurveSmooth.flux_contDiffAt F hx).of_le (by simp))
      (GreenPoisson.flux_pos hF hx).ne')).contDiffWithinAt

variable {F eta g k gamma a u zeta b beta : ℝ}

theorem slopes_match_gamma (h : RootOrder F eta g k gamma a u zeta b beta) :
    ActivePairBias.entranceSlope F eta 3 g gamma = middleSlope F eta g k gamma := by
  have he := middleSlope_sub_entrance h.parameter h.gamma_pos eta g k
  rw [h.gamma_root, sub_self, zero_div] at he
  exact (sub_eq_zero.mp he).symm

theorem slopes_match_beta (h : RootOrder F eta g k gamma a u zeta b beta) :
    middleSlope F eta g k beta = ActivePairBias.tailSlope F eta 1 g beta := by
  have he := middleSlope_sub_tail h.parameter h.beta_pos eta g k
  rw [h.beta_root, sub_self, zero_div] at he
  exact sub_eq_zero.mp he

def middleBaseApproximation (h : RootOrder F eta g k gamma a u zeta b beta) :
    HuberGlueBalance.Approximation (middleBase F eta g k gamma beta) :=
  (HuberGlueBalance.primitiveApproximation
    (ActivePairBias.entranceSlope_contDiff_one h.parameter eta 3 g)
    (middleSlope_contDiffOn h.parameter eta g k) h.gamma_pos (slopes_match_gamma h)).add
  (HuberGlueBalance.primitiveApproximation contDiff_const
    ((ActivePairBias.tailSlope_contDiffOn_one h.parameter eta 1 g).sub
      (middleSlope_contDiffOn h.parameter eta g k)) h.beta_pos
    (by simp only [slopes_match_beta h, sub_self]))

def middleApproximation (h : RootOrder F eta g k gamma a u zeta b beta) :
    HuberGlueBalance.Approximation (middle F eta g k gamma a beta) :=
  ((middleBaseApproximation h).add (HuberGlueBalance.Approximation.const
    (lower F eta g k gamma a beta beta))).sub
      (HuberGlueBalance.Approximation.const (middleBase F eta g k gamma beta beta))

theorem middle_C1 (h : RootOrder F eta g k gamma a u zeta b beta) :
    ContDiff ℝ 1 (middle F eta g k gamma a beta) := (middleApproximation h).regular

theorem middle_hasDerivAt (h : RootOrder F eta g k gamma a u zeta b beta) (x : ℝ) :
    HasDerivAt (middle F eta g k gamma a beta)
      (SmoothGlue.slope (ActivePairBias.entranceSlope F eta 3 g)
        (middleSlope F eta g k) gamma x +
        SmoothGlue.slope (fun _ => 0)
          (fun y => ActivePairBias.tailSlope F eta 1 g y - middleSlope F eta g k y) beta x) x := by
  have h₁ := SmoothGlue.primitive_hasDerivAt
    (ActivePairBias.entranceSlope_contDiff_one h.parameter eta 3 g).continuous
    (middleSlope_contDiffOn h.parameter eta g k).continuousOn
    h.gamma_pos (slopes_match_gamma h) x
  have h₂ := SmoothGlue.primitive_hasDerivAt continuous_const
    ((ActivePairBias.tailSlope_contDiffOn_one h.parameter eta 1 g).sub
      (middleSlope_contDiffOn h.parameter eta g k)).continuousOn
    h.beta_pos (show (0 : ℝ) = ActivePairBias.tailSlope F eta 1 g beta - middleSlope F eta g k beta by
      rw [slopes_match_beta h, sub_self]) x
  exact ((h₁.add h₂).add_const (lower F eta g k gamma a beta beta)).sub_const
    (middleBase F eta g k gamma beta beta)

theorem middle_deriv_of_le_gamma (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : x ≤ gamma) :
    deriv (middle F eta g k gamma a beta) x = ActivePairBias.entranceSlope F eta 3 g x := by
  rw [(middle_hasDerivAt h x).deriv]
  simp only [SmoothGlue.slope, ite_eq_left hx, ite_eq_left (hx.trans h.gamma_lt_beta.le), add_zero]

theorem middle_deriv_of_between (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hγx : gamma < x) (hxβ : x ≤ beta) :
    deriv (middle F eta g k gamma a beta) x = middleSlope F eta g k x := by
  rw [(middle_hasDerivAt h x).deriv]
  simp only [SmoothGlue.slope, ite_eq_right hγx.not_ge, ite_eq_left hxβ, add_zero]

theorem middle_deriv_of_gt_beta (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : beta < x) :
    deriv (middle F eta g k gamma a beta) x = ActivePairBias.tailSlope F eta 1 g x := by
  rw [(middle_hasDerivAt h x).deriv]
  simp only [SmoothGlue.slope, ite_eq_right hx.not_ge, ite_eq_right (h.gamma_lt_beta.trans hx).not_ge]
  ring

@[simp] theorem middle_beta (F eta g k gamma a beta : ℝ) :
    middle F eta g k gamma a beta beta = lower F eta g k gamma a beta beta := by
  unfold middle
  ring

end Switching.CompatibleBias
end
