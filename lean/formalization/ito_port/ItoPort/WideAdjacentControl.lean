import ItoPort.WideAdjacentHuber
import ItoPort.AdjacentPolicyControl
import ItoPort.CIRSwitchingIto
import ItoPort.ActualCIRControl

/-!
# Actual control verification with wide quadratic interpolation

The scalar smoothing width is the actual intervention cost. The only new
numerical premise is `WideAdjacentHuber.Margin`, a pointwise weighted reward
inequality. C1/finite-piecewise-C2 regularity, absolute generator growth,
finite-index Itô identities and the all-policy upper bound are proved from
the actual pair bands. Weak separation, including touching, suffices for the
upper bound. The existing adjacent policy constructor requires strict
separation for the attainment statements below; this condition is explicit.
-/

noncomputable section
namespace ItoPort.WideAdjacentControl
open Switching Set Filter MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped BigOperators NNReal ENNReal Topology

variable {N : ℕ} {F eta cost : ℝ} {level : Fin (N + 1) → ℝ}
  {g u w : Fin N → ℝ}

theorem bias_regularity (hF : 1 < F) (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    Nonempty (CIRSwitchingIto.Regularity F (WideAdjacentHuber.bias F eta cost level g u w)) := by
  classical
  obtain ⟨K, hK, hbound⟩ := WideAdjacentHuber.uniform_bounds hF hc hb.roots
  obtain ⟨C, hC, hgen⟩ := WideAdjacentHuber.uniform_generator_abs_bound hF hc hb hsep
  let D := (AdjacentBiasGrowth.finite_knots u w).toFinset
  have hD (x : ℝ) : x ∈ D ↔ x ∈ AdjacentBiasGrowth.knots u w := Set.Finite.mem_toFinset _
  exact ⟨{
    knots := fun _ => D
    first := fun k => (WideAdjacentHuber.bias_C1 hF hc hb.roots k).contDiffOn
    second := fun k x hx => (WideAdjacentHuber.bias_C2 hF hb
      (fun hh => hx.2 ((hD x).mpr hh)) k).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun k x hx => (hbound k x hx.le).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := fun k x hx hk => hgen k x hx (fun hh => hk ((hD x).mpr hh))
  }⟩

section Stochastic
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull in
/-- The actual finite-index stochastic identity, with no stochastic identity
or moment premise left to the numerical certificate. -/
theorem finiteIdentity (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    {initial : Fin (N + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels (S).process
      (WideAdjacentHuber.bias F eta cost level g u w)
      (fun k => GeneratorIdentity.generator F (WideAdjacentHuber.bias F eta cost level g u w k)) := by
  obtain ⟨R⟩ := bias_regularity hF hc hb hsep
  exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p

/-- Actual generator verification holds simultaneously for all labels along
state-time occupation; endpoint avoidance follows from singleton occupation. -/
theorem generator_le_product_ae (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ k : Fin (N + 1),
      GeneratorIdentity.generator F (WideAdjacentHuber.bias F eta cost level g u w k)
          ((S).process z.1 z.2) +
        GeneratorIdentity.reward eta (level k) ((S).process z.1 z.2) ≤
      AdjacentBias.gain eta level g := by
  filter_upwards [CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal
    hBmeas hBcont F x hF hx T (AdjacentBiasGrowth.finite_knots u w).countable] with z hz
  exact fun k => WideAdjacentHuber.generator_bias_le hF hc hb hsep hnonneg hlevel hm
    ((S).positive z.1 z.2) hz k

include hnull in
/-- The actual full-policy supremum is bounded above even at touching bands. -/
theorem value_le_gain (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ≤
      (AdjacentBias.gain eta level g : EReal) := by
  obtain ⟨K, hK, hbound⟩ := WideAdjacentHuber.uniform_bounds hF hc hb.roots
  apply StochasticVerificationLimit.value_le_of_bounded_slopes S level (fun _ => 0)
    eta cost hc (WideAdjacentHuber.bias F eta cost level g u w)
    (fun k => GeneratorIdentity.generator F (WideAdjacentHuber.bias F eta cost level g u w k))
    (fun k => (WideAdjacentHuber.bias_C1 hF hc hb.roots k).continuous.measurable)
    (fun k y _ => (WideAdjacentHuber.bias_C1 hF hc hb.roots k).differentiable one_ne_zero y)
    (fun k => ⟨K, hK, fun y hy => (hbound k y hy.le).1⟩)
    (fun p => finiteIdentity hBF hBmeas hBcont hnull F x hF hx hc hb hsep p)
  · intro T
    filter_upwards [generator_le_product_ae hBF hBmeas hBcont F x hF hx
      hc hb hsep hnonneg hlevel hm T] with z hz
    intro k
    convert hz k using 1
    simp only [OccupationPremium.reward, GeneratorIdentity.reward, id_eq, sub_zero]
    ring
  · exact fun k l y _ => WideAdjacentHuber.all_jump_inequality hc hb hsep k l y

include hnull in
/-- Under strict separation the already constructed adjacent hitting policy
matches the wide upper certificate. -/
theorem value_eq_gain (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial =
      (AdjacentBias.gain eta level g : EReal) := by
  apply le_antisymm (value_le_gain hBF hBmeas hBcont hnull F x hF hx hc hb
    (fun r s hrs => (hsep r s hrs).le) hnonneg hlevel hm initial)
  obtain ⟨p, _, _, hg, _⟩ := AdjacentPolicyControl.exists_attaining_calibrated
    hBF hBmeas hBcont hnull hF hx hc hb hsep initial
  rw [← hg]
  exact CIRSwitchingControl.gain_le_value S level (fun _ => 0) eta cost hc.le p

include hnull in
/-- Actual attainment, genuine expected count integrability, expected-average
convergence and adjacent interventions are outputs of the analytic certificate. -/
theorem exists_optimal_adjacent (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
        eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  obtain ⟨p, hN, hlim, hg, hadj⟩ := AdjacentPolicyControl.exists_attaining_calibrated
    hBF hBmeas hBcont hnull hF hx hc hb hsep initial
  refine ⟨p, ?_, hN, hlim, hadj⟩
  rw [value_eq_gain hBF hBmeas hBcont hnull F x hF hx hc hb hsep hnonneg hlevel hm initial]
  exact hg

/-- The upper bound on the original a.e.-continuous Brownian basis, using the
proved same-filtration repair rather than an all-path driver assumption. -/
theorem value_le_gain_ae_driver
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω)) (hc : 0 < cost)
    (hb : WideAdjacentHuber.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      level (fun _ => 0) eta cost hc.le 𝓕 initial ≤ (AdjacentBias.gain eta level g : EReal) :=
  value_le_gain (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    F x hF hx hc hb hsep hnonneg hlevel hm initial

end Stochastic
end ItoPort.WideAdjacentControl
