import ItoPort.AdjacentStochasticCertificate
import ItoPort.StochasticVerificationLimit
import ItoPort.CIRSwitchingIto

/-!
# Adjacent-certificate upper bounds for the actual CIR control problem

The state is the canonical constructed CIR process and the policy class is
in the supplied Brownian filtration. All admissible switching policies remain
in the supremum, including those with infinite expected count. The actual
adjacent Huber family supplies the common strip and generator inequality.

The finite-index switching bridge is kept separate from the deterministic
certificate; the final theorem below discharges that bridge by the proved
modewise CIR Itô formula. This file concerns the upper bound, not attainment
by an adjacent hitting policy.
-/

noncomputable section
namespace ItoPort.AdjacentControlUpper

open Switching Set Filter MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped BigOperators NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

variable {N : ℕ} {eta cost : ℝ} {level : Fin (N + 1) → ℝ}
  {u w δ : Fin N → ℝ}

/-- The control objective uses exactly the no-fee normalized running reward
in the deterministic adjacent certificate. -/
theorem reward_eq (i : Fin (N + 1)) (y : ℝ) :
    OccupationPremium.reward level (fun _ => 0) id eta i y =
      GeneratorIdentity.reward eta (level i) y := by
  unfold OccupationPremium.reward GeneratorIdentity.reward
  simp only [id_eq, sub_zero]
  ring

/-- Intermediate certificate adapter. Its finite-identity obligation is
explicit here and is discharged for the canonical CIR process below. -/
theorem value_le_of_finiteIdentity (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initialLabel : Fin (N + 1))
    (hfinite : ∀ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
      StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels (S).process
        (AdjacentHuberFamily.bias F eta cost level
          (SmallCostAdjacentLower.pairValue F eta level cost) u w)
        (fun k => GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
          (SmallCostAdjacentLower.pairValue F eta level cost) u w k))) :
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ≤
      (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) := by
  obtain ⟨D, K, C, hK, _, _, hbias, _, _, hstrip, _⟩ :=
    AdjacentStochasticCertificate.criteria_certificate hF heta hc hnonneg hlevel hb
  apply StochasticVerificationLimit.value_le_of_bounded_slopes S level (fun _ => 0)
    eta cost hc
    (AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w)
    (fun k => GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w k))
    (fun k => (AdjacentHuberFamily.bias_C1 hF hc hb.roots k).continuous.measurable)
    (fun k y _ => (AdjacentHuberFamily.bias_C1 hF hc hb.roots k).differentiable one_ne_zero y)
    (fun k => ⟨K, hK, fun y hy => (hbias k y hy).1⟩) hfinite
  · intro T
    filter_upwards [AdjacentStochasticCertificate.criteria_generator_le_product_ae
      hBF.toIsPreBrownianReal hBmeas hBcont x hF hx heta hc hnonneg hlevel hb T] with z hz
    intro k
    simpa only [reward_eq, CIRConstructedProcess.construct] using hz k
  · exact fun i j y _ => hstrip i j y

include hF in
/-- Every analytic field required by the actual CIR switching Itô theorem
is furnished by the actual adjacent Huber certificate. -/
theorem bias_regularity (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    Nonempty (CIRSwitchingIto.Regularity F (AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w)) := by
  obtain ⟨D, K, C, hK, hC, hreg, hbias, _, hgen, _, _⟩ :=
    AdjacentStochasticCertificate.criteria_certificate hF heta hc hnonneg hlevel hb
  exact ⟨{
    knots := fun _ => D
    first := fun i => (hreg i).1
    second := fun i => (hreg i).2
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i y hy => (hbias i y hy).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := hgen
  }⟩

/-- Upper bound for the actual supremum over all admissible policies in the
supplied Brownian filtration. The modewise CIR formula and finite-index
expected identity are derived, and policies with infinite expected switch
count are included. The displayed band hypotheses are the actual analytic
small-cost criteria, not a verification or value conclusion. -/
theorem value_le_incrementSum
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ≤
      (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) := by
  obtain ⟨R⟩ := bias_regularity F hF heta hc hnonneg hlevel hb
  apply value_le_of_finiteIdentity hBF hBmeas hBcont F x hF hx
    heta hc hnonneg hlevel hb initialLabel
  intro p
  exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p

/-- The same bound holds individually for every actual admissible policy. -/
theorem gain_le_incrementSum
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    {initialLabel : Fin (N + 1)}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p ≤
      (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) :=
  (CIRSwitchingControl.gain_le_value S level (fun _ => 0) eta cost hc.le p).trans
    (value_le_incrementSum hBF hBmeas hBcont F x hF hx hnull
      heta hc hnonneg hlevel hb initialLabel)

/-- The actual band-existence theorem removes the band witnesses: every
sufficiently small positive cost has the upper bound, for every initial label.
The empty adjacent-band family (`N = 0`) is included. -/
theorem exists_cost_interval_value_le
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ≤
        (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) := by
  obtain ⟨cost₀, hc₀, hbands⟩ :=
    SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hc₀, fun cost hc hsmall initialLabel => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hsmall
  exact value_le_incrementSum hBF hBmeas hBcont F x hF hx hnull
    heta hc hnonneg hlevel hb initialLabel

end ItoPort.AdjacentControlUpper
