import ItoPort.TransverseContactControl
import ItoPort.ControlPremiumRate
import ItoPort.ControlMenuMonotonicity
import ItoPort.FourThresholdLeverage
import Switching.LocalWeightTaylor

/-!
# Actual outer-policy regret at a transverse contact

Actual pair affinity supplies one frozen outer policy in the full three-label
menu. Constructed contact branches identify the actual full value on both sides.
Their proved smoothness gives quadratic Taylor remainders: zero first-order loss
on the left, and the strictly positive contact slope gap on the right.

The physical statement is the explicit paper normalization
`theta * normalizedValue(b / theta)`, with the same scaling of the frozen gain.
It is a scaling result for the normalized actual CIR control problem; it does
not assert a newly constructed physical SDE Brownian time-change or kappa-cost
conversion. No desired branch optimality or regret bound is an input.
-/
noncomputable section
namespace ItoPort.TransverseContactRegret
open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open ContactBranches CIRSwitchingControl
open scoped NNReal ENNReal Topology Asymptotics ContDiff

/-- A genuine C2 germ has a quadratic first-order Taylor remainder. -/
theorem quadratic_remainder {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    (fun h => f h - f 0 - deriv f 0 * h) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
  obtain ⟨r, C, hr, _, _, hb⟩ := LocalWeightTaylor.exists_quadratic_taylor_bound hf
  apply Asymptotics.IsBigO.of_bound C
  have he : ∀ᶠ h : ℝ in 𝓝 0, |h| < r := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).eventually (eventually_lt_nhds (by simpa only [abs_zero] using hr))
  filter_upwards [he] with h hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using hb h hh.le

/-- Left displacement uses the negative derivative of the shifted branch. -/
theorem left_taylor {f : ℝ → ℝ} {eta d : ℝ}
    (hf : ContDiffAt ℝ 2 f eta) (hd : HasDerivAt f d eta) :
    (fun h => f (eta - h) - f eta + d * h) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
  have hc0 : ContDiffAt ℝ 2 (fun h : ℝ => eta - h) 0 := by fun_prop
  have hc : ContDiffAt ℝ 2 (fun h : ℝ => f (eta - h)) 0 :=
    (show ContDiffAt ℝ 2 f (eta - 0) by simpa only [sub_zero] using hf).comp 0 hc0
  have hd' : HasDerivAt (fun h : ℝ => f (eta - h)) (-d) 0 := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      hd.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_sub eta) (by simp)
  simpa only [sub_zero, hd'.deriv, neg_mul, sub_neg_eq_add] using quadratic_remainder hc

/-- Right displacement retains the actual branch derivative. -/
theorem right_taylor {f : ℝ → ℝ} {eta d : ℝ}
    (hf : ContDiffAt ℝ 2 f eta) (hd : HasDerivAt f d eta) :
    (fun h => f (eta + h) - f eta - d * h) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
  have hc0 : ContDiffAt ℝ 2 (fun h : ℝ => eta + h) 0 := by fun_prop
  have hc : ContDiffAt ℝ 2 (fun h : ℝ => f (eta + h)) 0 :=
    (show ContDiffAt ℝ 2 f (eta + 0) by simpa only [add_zero] using hf).comp 0 hc0
  have hd' : HasDerivAt (fun h : ℝ => f (eta + h)) d 0 := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      hd.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add eta) (by simp)
  simpa only [add_zero, hd'.deriv] using quadratic_remainder hc

theorem tendsto_left (eta : ℝ) :
    Tendsto (fun h : ℝ => eta - h) (𝓝[>] 0) (𝓝[<] eta) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [sub_zero] using
      ((show Continuous (fun h : ℝ => eta - h) by fun_prop).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    change eta - h < eta
    linarith

theorem tendsto_right (eta : ℝ) :
    Tendsto (fun h : ℝ => eta + h) (𝓝[>] 0) (𝓝[>] eta) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [add_zero] using
      ((show Continuous (fun h : ℝ => eta + h) by fun_prop).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    change eta < eta + h
    linarith

/-- Positive change of premium units preserves quadratic error order. -/
theorem scaled_quadratic {f : ℝ → ℝ} {theta : ℝ} (hθ : 0 < theta)
    (hf : f =O[𝓝[>] 0] (fun h : ℝ => h ^ 2)) :
    (fun h => theta * f (h / theta)) =O[𝓝[>] 0] (fun h : ℝ => h ^ 2) := by
  have ht : Tendsto (fun h : ℝ => h / theta) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_div] using
        ((show Continuous (fun h : ℝ => h / theta) by fun_prop).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_pos hh hθ
  obtain ⟨C, hC⟩ := hf.bound
  apply Asymptotics.IsBigO.of_bound (C / theta)
  filter_upwards [ht.eventually hC] with h hh
  simp only [Real.norm_eq_abs] at hh ⊢
  rw [abs_of_nonneg (sq_nonneg (h / theta))] at hh
  rw [abs_of_nonneg (sq_nonneg h), abs_mul, abs_of_pos hθ]
  calc
    theta * |f (h / theta)| ≤ theta * (C * (h / theta) ^ 2) :=
      mul_le_mul_of_nonneg_left hh hθ.le
    _ = C / theta * h ^ 2 := by field_simp

/-- The contact derivative is exactly the paper's actual four-threshold
leverage coefficient, with the same reciprocal-flux duration normalization. -/
theorem contactSlope_eq_ellQ {F cost eta g gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g (auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h23 : PairPremiumRegularity.Active F cost 2 3 eta) :
    ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2) =
      FourThresholdLeverage.ellQ F gamma a zeta beta := by
  rw [FourThresholdLeverage.ellQ_eq_actual_middleSlope h hc h23]
  unfold ContactTransition.contactSlope
  rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {initial : Fin 3}

/-- Real regret of the actual extended objectives. In the contact conclusions
below both objectives are explicitly finite on each punctured side. -/
def regret (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (cost : ℝ) (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initial) (eta : ℝ) : ℝ :=
  (value S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le 𝓕 initial).toReal -
    (gain S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le p).toReal

/-- The paper's stated positive premium scaling, applied to actual normalized
value and actual frozen gain at `physicalPremium / theta`. -/
def physicalRegret (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (cost : ℝ) (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initial)
    (theta physicalPremium : ℝ) : ℝ := theta * regret S cost hc p (physicalPremium / theta)

end Actual

section Contact
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels
local notation "gap" => ContactTransition.contactSlope F gamma a beta
  (middleSlope F cost eta - 2) - outerSlope F cost eta

include hnull

/-- A frozen actual outer-pair policy, embedded with the prescribed full-menu
initial label, has the same affine gain at every premium. -/
theorem exists_outer_affine (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta) (initial : Fin 3) :
    ∃ p : Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      ∀ e : ℝ, gain S levels (fun _ => 0) e cost hc.le p =
        ((outerGain F cost eta + (e - eta) * outerSlope F cost eta : ℝ) : EReal) := by
  obtain ⟨p, hN, _, _, hline⟩ := ControlPremiumRate.exists_active_policy_affine
    hBF hBmeas hBcont hnull F x hF hx hc (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 3) h13 0
  let q := ControlMenuMonotonicity.embedWithInitial p ContactCoattainment.outerEmbedding
    ContactCoattainment.outerEmbedding_injective initial
  refine ⟨q, fun T => (ControlMenuMonotonicity.embedWithInitial_count_integrable_iff
    p ContactCoattainment.outerEmbedding ContactCoattainment.outerEmbedding_injective initial T).2
      (hN T), ?_⟩
  intro e
  rw [show gain S levels (fun _ => 0) e cost hc.le q =
      gain S (PairBandValue.levels 1 3) (fun _ => 0) e cost hc.le p from
    ControlMenuMonotonicity.embedWithInitial_gain S (PairBandValue.levels 1 3) (fun _ => 0)
      levels (fun _ => 0) e cost hc.le p ContactCoattainment.outerEmbedding
        ContactCoattainment.outerEmbedding_injective ContactCoattainment.outerEmbedding_level
        (fun _ => rfl) initial]
  exact (hline e).1

/-- Actual one-sided regret expansions at the transverse contact. The policy
and both optimal-value branches are constructed from the analytic contact
conditions. The linear coefficient on the right is strictly positive. -/
theorem exists_outer_policy_regret
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) :
    ∃ p : Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      gain S levels (fun _ => 0) eta cost hc.le p =
        value S levels (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ e : ℝ, gain S levels (fun _ => 0) e cost hc.le p =
        ((outerGain F cost eta + (e - eta) * outerSlope F cost eta : ℝ) : EReal)) ∧
      (fun d => regret S cost hc p (eta - d)) =O[𝓝[>] 0] (fun d : ℝ => d ^ 2) ∧
      (fun d => regret S cost hc p (eta + d) - gap * d) =O[𝓝[>] 0]
        (fun d : ℝ => d ^ 2) := by
  obtain ⟨C, hdC, hleft, hright⟩ := TransverseContactControl.exists_two_sided_control
    hBF hBmeas hBcont hnull F x hF hx h hc h13 h23 hQ h12 hgap
  obtain ⟨p, hN, hline⟩ := exists_outer_affine hBF hBmeas hBcont hnull F x hF hx hc h13 initial
  have hv0 := (ContactCoattainment.coattainment hBF hBmeas hBcont hnull F x hF hx h hc hQ
    (ContactBranches.area13_eq_of_outerGain h hc h13)
    (ContactBranches.area23_eq_of_auxLevel h hc h23) h12.le initial).1
  refine ⟨p, hN, ?_, hline, ?_, ?_⟩
  · have hg0 : gain S levels (fun _ => 0) eta cost hc.le p = (outerGain F cost eta : EReal) := by
      simpa only [sub_self, zero_mul, add_zero] using hline eta
    exact hg0.trans hv0.symm
  · have ht := (left_taylor (outerGain_contDiffAt hF hc h13 |>.of_le (by simp))
      (outerGain_hasDerivAt hF hc h13)).mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply ht.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [(tendsto_left eta).eventually hleft] with d hd
    unfold regret
    rw [hd.1 initial, hline, EReal.toReal_coe, EReal.toReal_coe]
    ring
  · have ht := (right_taylor (C.gain_smooth.of_le (by simp)) hdC).mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply ht.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [(tendsto_right eta).eventually hright] with d hd
    unfold regret
    rw [hd.1 initial, hline, EReal.toReal_coe, EReal.toReal_coe, C.gain_self]
    ring

/-- Physical premium scaling preserves the slope-gap coefficient. Only the
quadratic constants change; no physical-process time-change is asserted. -/
theorem exists_outer_policy_physical_regret
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) (theta : ℝ) (hθ : 0 < theta) :
    ∃ p : Policy (μ := μ) 𝓕 initial,
      gain S levels (fun _ => 0) eta cost hc.le p =
        value S levels (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (fun d => physicalRegret S cost hc p theta (theta * eta - d)) =O[𝓝[>] 0]
        (fun d : ℝ => d ^ 2) ∧
      (fun d => physicalRegret S cost hc p theta (theta * eta + d) - gap * d) =O[𝓝[>] 0]
        (fun d : ℝ => d ^ 2) := by
  obtain ⟨p, _, hopt, _, hl, hr⟩ := exists_outer_policy_regret
    hBF hBmeas hBcont hnull F x hF hx h hc h13 h23 hQ h12 hgap initial
  refine ⟨p, hopt, ?_, ?_⟩
  · apply (scaled_quadratic hθ hl).congr_left
    intro d
    unfold physicalRegret
    congr 2
    field_simp
  · apply (scaled_quadratic hθ hr).congr_left
    intro d
    unfold physicalRegret
    have he : (theta * eta + d) / theta = eta + d / theta := by field_simp
    rw [he]
    field_simp

end Contact
end ItoPort.TransverseContactRegret
