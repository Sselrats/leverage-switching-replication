import ItoPort.CompactItoFormula
import ItoPort.PiecewiseTaylor
import ItoPort.PiecewiseTaylorRemainder
import ItoPort.ExceptionalItoQuadraticVariation

/-!
# Finite-contact extensions of the actual compact Itô formula

The second derivative is represented by zero at the finite contacts and outside
the open regularity domain. Its measurability and its continuity off the contacts
are proved from the actual piecewise `C²` hypotheses. Continuous cutoff weights
are linked to the constructed state quadratic variation without assuming a
quadratic-variation limit.
-/

noncomputable section

namespace ItoPort.PiecewiseItoFormula

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation CompactItoFormula
open scoped NNReal ENNReal BigOperators Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A measurable representative of the piecewise second derivative. Values
outside the regularity domain and at its finite contacts are explicitly zero. -/
def secondCoefficient (f : ℝ → ℝ) (U : Set ℝ) (S : Finset ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ U \ (S : Set ℝ) then iteratedDeriv 2 f x else 0

theorem secondCoefficient_eq (f : ℝ → ℝ) (U : Set ℝ) (S : Finset ℝ)
    {x : ℝ} (hx : x ∈ U) :
    secondCoefficient f U S x = PiecewiseTaylor.secondDerivative f S x := by
  classical
  by_cases hs : x ∈ S
  · simp [secondCoefficient, PiecewiseTaylor.secondDerivative, hs]
  · simp [secondCoefficient, PiecewiseTaylor.secondDerivative, hx, hs]

/-- Ordinary second derivatives are continuous on the actual open smooth
pieces, irrespective of the function's behavior outside those pieces. -/
theorem continuousOn_piecewise_second_deriv {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ))) :
    ContinuousOn (iteratedDeriv 2 f) (U \ (S : Set ℝ)) := by
  have hopen := hU.sdiff S.isClosed
  have hcont := hf2.continuousOn_iteratedDerivWithin (m := 2) (by norm_num)
    hopen.uniqueDiffOn
  apply hcont.congr
  intro x hx
  exact (iteratedDerivWithin_eq_iteratedDeriv hopen.uniqueDiffOn
    (hf2.contDiffAt (hopen.mem_nhds hx)) hx).symm

/-- Global measurability is derived for the chosen representative; it is not
assumed for an arbitrary extension of the ordinary second derivative. -/
theorem secondCoefficient_measurable {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ))) :
    Measurable (secondCoefficient f U S) := by
  classical
  change Measurable ((U \ (S : Set ℝ)).piecewise (iteratedDeriv 2 f) (fun _ => (0 : ℝ)))
  exact (continuousOn_piecewise_second_deriv hU S hf2).measurable_piecewise
    continuousOn_const (hU.sdiff S.isClosed).measurableSet

/-- The representative is continuous at every state away from the contacts
inside the open regularity domain. -/
theorem secondCoefficient_continuousAt {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {x : ℝ} (hx : x ∈ U) (hxS : x ∉ S) :
    ContinuousAt (secondCoefficient f U S) x := by
  have hopen := hU.sdiff S.isClosed
  have hxmem : x ∈ U \ (S : Set ℝ) := ⟨hx, hxS⟩
  apply ((continuousOn_piecewise_second_deriv hU S hf2).continuousAt
    (hopen.mem_nhds hxmem)).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hxmem] with y hy
  simp [secondCoefficient, hy]

/-- The same explicit bound as the genuine second derivative on the smooth
pieces also bounds the chosen representative at all compact states. -/
theorem secondCoefficient_abs_le {f : ℝ → ℝ} {U : Set ℝ}
    (S : Finset ℝ) {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ x ∈ Icc a b, x ∉ S → |iteratedDeriv 2 f x| ≤ K)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |secondCoefficient f U S x| ≤ K := by
  rw [secondCoefficient_eq f U S (hsub hx)]
  exact PiecewiseTaylor.abs_secondDerivative_le f S hbound hx

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Product-almost-everywhere weighted avoidance gives one pathwise event
on which every contact has zero occupation while the weight is nonzero.
No assertion is made about time spent at contacts after the weight vanishes. -/
theorem ae_path_occupation_null_of_product (T : ℝ≥0) (S : Finset ℝ)
    (X V : ℝ≥0 → Ω → ℝ)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ, V z.1 z.2 ≠ 0 → X z.1 z.2 ∉ S) :
    ∀ᵐ ω ∂μ, ∀ c ∈ S,
      (timeMeasure_T T) {t | X t ω = c ∧ V t ω ≠ 0} = 0 := by
  have hswap : ∀ᵐ z ∂μ.prod (timeMeasure_T T),
      V z.2 z.1 ≠ 0 → X z.2 z.1 ∉ S := by
    apply ae_of_ae_map (μ := μ.prod (timeMeasure_T T))
      (p := fun z : ℝ≥0 × Ω => V z.1 z.2 ≠ 0 → X z.1 z.2 ∉ S)
      measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using havoid
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
  intro c hc
  have ht : ∀ᵐ t ∂timeMeasure_T T, ¬(X t ω = c ∧ V t ω ≠ 0) := by
    filter_upwards [hω] with t ht
    intro h
    apply ht h.2
    simpa only [h.1] using hc
  simpa only [ae_iff, not_not] using ht

/-- Every continuous state-space weight has the actual weighted state
quadratic-variation limit. This supplies continuous cutoff weights for the
near-contact Taylor argument. -/
theorem continuous_weight_stateQV_tendsto
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {a b : ℝ} (X β σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hβ : StronglyAdapted (augFiltration (μ := μ) hBmeas) β)
    (hβleft : ∀ ω, IsLeftContinuous (fun t => β t ω))
    (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {Kβ Kσ : ℝ} (hKβ : 0 ≤ Kβ) (hKσ : 0 ≤ Kσ)
    (hβbound : ∀ t ∈ Icc 0 T, ∀ ω, |β t ω| ≤ Kβ)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ Kσ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + DriftQuadraticVariation.drift (fun s => β s ω) t +
        itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound) t ω)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
    TendstoInMeasure μ (fun k =>
      ItoQuadraticVariation.weightedQV (Partition.uniform T k) (fun t ω => g (X t ω)) X)
      atTop (fun ω => ∫ s, g (X s ω) * σ s ω ^ 2 ∂timeMeasure_T T) := by
  let 𝓕 := augFiltration (μ := μ) hBmeas
  let W : ℝ≥0 → Ω → ℝ := fun t ω => g (X t ω)
  have hW : StronglyAdapted 𝓕 W := compact_comp_stronglyAdapted 𝓕 hg hX hcompact
  have hWc : ∀ ω, Continuous (fun t => W t ω) := compact_comp_continuous hg hXcont hcompact
  have hWl : ∀ ω, IsLeftContinuous (fun t => W t ω) :=
    fun ω t => (hWc ω).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hLb⟩ := exists_compact_abs_bound hg
  have hWb : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ L :=
    fun t _ ω => hLb _ (hcompact t ω)
  have hnoise := ItoQuadraticVariation.weightedQV_uniform_tendsto
    hB T hBmeas hBcont σ hσ hσleft hKσ hσbound W hW hWl hL hWb
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hX t).mono (𝓕.le t)).measurable
  obtain ⟨LX, _, hLX⟩ := exists_compact_abs_bound (a := a) (b := b)
    (g := id) continuousOn_id
  have hXb : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ LX :=
    fun t _ ω => hLX _ (hcompact t ω)
  have hβp := hβ.isStronglyPredictable_of_leftContinuous hβleft
  have hbm (ω : Ω) : AEStronglyMeasurable (fun s => β s ω) (timeMeasure_T T) :=
    (predictable_time_measurable 𝓕 hβp ω).aestronglyMeasurable
  have hbb (ω : Ω) : ∀ᵐ s ∂timeMeasure_T T, |β s ω| ≤ Kβ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hβbound s ⟨hs.1.le, hs.2⟩ ω
  have hdiff := StateQuadraticVariation.weighted_state_noise_difference_tendsto
    hB hBmeas hBcont (Partition.uniform T) X β x₀
    (coefficientClass T hBmeas σ hσ hσleft hσbound) hXm hXb hKβ hbm hbb heq
    (fun k i ω => W ((Partition.uniform T k).time i.castSucc) ω) hL
    (fun k => Eventually.of_forall fun ω i =>
      hWb _ ((Partition.uniform T k).node_mem i.castSucc) ω)
    (ItoQuadraticVariation.uniform_maxMesh_tendsto T)
  apply tendstoInMeasure_of_difference hnoise
  simpa only [ItoQuadraticVariation.weightedQV, ItoQuadraticVariation.increment] using hdiff

/-- The actual bounded state equation supplies all stochastic inputs to the
piecewise Taylor remainder theorem, including continuous cutoff quadratic
variation and genuine uniform integrability bounds. -/
theorem actual_remainder_tendstoInMeasure
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K₂ : ℝ≥0}
    (hsecond : ∀ x ∈ Icc a b, x ∉ S → |iteratedDeriv 2 f x| ≤ K₂)
    (X β σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hβ : StronglyAdapted (augFiltration (μ := μ) hBmeas) β)
    (hβleft : ∀ ω, IsLeftContinuous (fun t => β t ω))
    (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {Kβ Kσ : ℝ} (hKβ : 0 ≤ Kβ) (hKσ : 0 ≤ Kσ)
    (hβbound : ∀ t ∈ Icc 0 T, ∀ ω, |β t ω| ≤ Kβ)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ Kσ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + DriftQuadraticVariation.drift (fun s => β s ω) t +
        itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound) t ω)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      σ z.1 z.2 ^ 2 ≠ 0 → X z.1 z.2 ∉ S) :
    TendstoInMeasure μ (fun n =>
      PiecewiseTaylorRemainder.remainderSum (Partition.uniform T n) f S X) atTop 0 := by
  let 𝓕 := augFiltration (μ := μ) hBmeas
  let φ := coefficientClass T hBmeas σ hσ hσleft hσbound
  have hXj : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) :=
    ((CIRPredictable.state_stronglyPredictable hX hXcont).mono 𝓕.predictable_le_prod).measurable
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hX t).mono (𝓕.le t)).measurable
  have hβp := hβ.isStronglyPredictable_of_leftContinuous hβleft
  have hσp := hσ.isStronglyPredictable_of_leftContinuous hσleft
  have hσ2p : IsStronglyPredictable 𝓕 (fun t ω => σ t ω ^ 2) := hσp.pow 2
  have hvj : Measurable (fun z : ℝ≥0 × Ω => σ z.1 z.2 ^ 2) :=
    (hσ2p.mono 𝓕.predictable_le_prod).measurable
  obtain ⟨LX, _, hLX⟩ := exists_compact_abs_bound (a := a) (b := b)
    (g := id) continuousOn_id
  have hXb : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ LX :=
    fun t _ ω => hLX _ (hcompact t ω)
  have hbm (ω : Ω) : AEStronglyMeasurable (fun s => β s ω) (timeMeasure_T T) :=
    (predictable_time_measurable 𝓕 hβp ω).aestronglyMeasurable
  have hbb (ω : Ω) : ∀ᵐ s ∂timeMeasure_T T, |β s ω| ≤ Kβ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hβbound s ⟨hs.1.le, hs.2⟩ ω
  have hvb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω ^ 2| ≤ Kσ ^ 2 := by
    intro t ht ω
    rw [abs_pow, sq_abs]
    nlinarith [hσbound t ht ω, sq_abs (σ t ω), abs_nonneg (σ t ω)]
  apply PiecewiseTaylorRemainder.remainderSum_tendstoInMeasure hU hf1 S hf2 hsub hsecond
    (Partition.uniform T) X (fun t ω => σ t ω ^ 2) hXj hvj
    (fun t _ ω => hcompact t ω)
    (Eventually.of_forall fun ω => (hXcont ω).continuousOn)
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T)
  · intro k
    change Integrable (BoundedItoPathEnergy.stateQV (Partition.uniform T k) X) μ
    exact BoundedItoPathEnergy.stateQV_integrable (Partition.uniform T k) X hXm hXb
  · exact (by positivity : 0 ≤ 2 * Kβ ^ 2 * (T : ℝ) ^ 2 + 2 * ‖φ‖ ^ 2)
  · intro k
    simpa only [TaylorRemainderInMeasure.quadraticVariation,
      TaylorRemainderInMeasure.sample, TaylorPartition.increment,
      BoundedItoPathEnergy.stateQV] using
      BoundedItoPathEnergy.integral_stateQV_le hB hBmeas hBcont
        (Partition.uniform T k) X β x₀ φ hXm hXb hKβ hbm hbb heq
  · exact Eventually.of_forall fun ω =>
      predictable_path_integrable 𝓕 hσ2p T hvb ω
  · exact ae_path_occupation_null_of_product T S X (fun t ω => σ t ω ^ 2) havoid
  · intro W hW
    exact continuous_weight_stateQV_tendsto hB T hBmeas hBcont X β σ x₀ hX hXcont hcompact
      hβ hβleft hσ hσleft hKβ hKσ hβbound hσbound heq W hW

/-- The actual compact Itô formula for a `C¹` function which is `C²` off
finitely many contacts and has bounded second derivative on its smooth pieces.

Weighted contact occupation is explicit: contacts may be occupied where the
actual volatility vanishes. All approximation, quadratic-variation, and Taylor
remainder limits are derived inside the proof. The second derivative in the
generator has its explicitly chosen value zero at the contacts. -/
theorem terminal_formula
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K₂ : ℝ≥0}
    (hsecond : ∀ x ∈ Icc a b, x ∉ S → |iteratedDeriv 2 f x| ≤ K₂)
    (X β σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hβ : StronglyAdapted (augFiltration (μ := μ) hBmeas) β)
    (hβleft : ∀ ω, IsLeftContinuous (fun t => β t ω))
    (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {Kβ Kσ : ℝ} (hKβ : 0 ≤ Kβ) (hKσ : 0 ≤ Kσ)
    (hβbound : ∀ t ∈ Icc 0 T, ∀ ω, |β t ω| ≤ Kβ)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ Kσ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + DriftQuadraticVariation.drift (fun s => β s ω) t +
        itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound) t ω)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      σ z.1 z.2 ^ 2 ≠ 0 → X z.1 z.2 ∉ S) :
    ∃ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      ⇑ψ =ᵐ[(timeMeasure_T T).prod μ]
        (fun z => deriv f (X z.1 z.2) * σ z.1 z.2) ∧
      ∀ᵐ ω ∂μ, f (X T ω) = f (X 0 ω) +
        (∫ s, deriv f (X s ω) * β s ω +
          (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f S (X s ω) *
            σ s ω ^ 2 ∂timeMeasure_T T) +
        itoContinuousMod T hBmeas ψ T ω := by
  let 𝓕 := augFiltration (μ := μ) hBmeas
  let H : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (X t ω)
  let g := secondCoefficient f U S
  let W : ℝ≥0 → Ω → ℝ := fun t ω => g (X t ω)
  have hFc : ContinuousOn (deriv f) (Icc a b) :=
    (hf1.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hsub
  have hH : StronglyAdapted 𝓕 H := compact_comp_stronglyAdapted 𝓕 hFc hX hcompact
  have hHc : ∀ ω, Continuous (fun t => H t ω) := compact_comp_continuous hFc hXcont hcompact
  have hHl : ∀ ω, IsLeftContinuous (fun t => H t ω) :=
    fun ω t => (hHc ω).continuousAt.continuousWithinAt
  obtain ⟨K, hK, hKb⟩ := exists_compact_abs_bound hFc
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K :=
    fun t _ ω => hKb _ (hcompact t ω)
  have hg : Measurable g := secondCoefficient_measurable hU S hf2
  have hgc : ∀ x ∈ Icc a b, x ∉ (S : Set ℝ) → ContinuousAt g x :=
    fun x hx hxS => secondCoefficient_continuousAt hU S hf2 (hsub hx) hxS
  have hgb : ∀ x ∈ Icc a b, |g x| ≤ K₂ :=
    fun x hx => secondCoefficient_abs_le S hsub hsecond hx
  have hWb : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ K₂ :=
    fun t _ ω => hgb _ (hcompact t ω)
  have hWeq (t : ℝ≥0) (ω : Ω) :
      W t ω = PiecewiseTaylor.secondDerivative f S (X t ω) :=
    secondCoefficient_eq f U S (hsub (hcompact t ω))
  have hWp : IsStronglyPredictable 𝓕 W :=
    ExceptionalQuadrature.comp_stronglyPredictable 𝓕 hg hX hXcont
  have hHp := hH.isStronglyPredictable_of_leftContinuous hHl
  have hβp := hβ.isStronglyPredictable_of_leftContinuous hβleft
  have hσp := hσ.isStronglyPredictable_of_leftContinuous hσleft
  have hσ2p : IsStronglyPredictable 𝓕 (fun t ω => σ t ω ^ 2) := hσp.pow 2
  let φ := coefficientClass T hBmeas σ hσ hσleft hσbound
  let ψ := ItoProductApproximation.productClass T hBmeas H σ hHp hσp hK hHb hσbound
  let M := itoContinuousMod T hBmeas φ
  let D : ℝ≥0 → Ω → ℝ := fun t ω => DriftQuadraticVariation.drift (fun s => β s ω) t
  have hnoise := ItoProductApproximation.incrementSum_tendstoInMeasure
    (Partition.uniform T) hBmeas H σ hH hHl hσp hK hKσ hHb hσbound
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T) hB hBcont
  change TendstoInMeasure μ
    (fun k => ItoProductApproximation.incrementSum (Partition.uniform T k) H M)
    atTop (itoContinuousMod T hBmeas ψ T) at hnoise
  have hdrift := ItoProductApproximation.drift_incrementSum_tendstoInMeasure
    (Partition.uniform T) hBmeas H β hH hHl hβp hK hKβ hHb hβbound
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T)
  have hnoiseQV := ExceptionalItoQuadraticVariation.weightedQV_uniform_tendsto
    hB T hBmeas hBcont σ hσ hσleft hKσ hσbound hX hXcont hcompact
    hg hgc K₂.coe_nonneg hgb havoid
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hX t).mono (𝓕.le t)).measurable
  obtain ⟨LX, _, hLX⟩ := exists_compact_abs_bound (a := a) (b := b)
    (g := id) continuousOn_id
  have hXb : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ LX :=
    fun t _ ω => hLX _ (hcompact t ω)
  have hbm (ω : Ω) : AEStronglyMeasurable (fun s => β s ω) (timeMeasure_T T) :=
    (predictable_time_measurable 𝓕 hβp ω).aestronglyMeasurable
  have hbb (ω : Ω) : ∀ᵐ s ∂timeMeasure_T T, |β s ω| ≤ Kβ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hβbound s ⟨hs.1.le, hs.2⟩ ω
  have hQVdiff := StateQuadraticVariation.weighted_state_noise_difference_tendsto
    hB hBmeas hBcont (Partition.uniform T) X β x₀ φ hXm hXb hKβ hbm hbb heq
    (fun k i ω => W ((Partition.uniform T k).time i.castSucc) ω) K₂.coe_nonneg
    (fun k => Eventually.of_forall fun ω i =>
      hWb _ ((Partition.uniform T k).node_mem i.castSucc) ω)
    (ItoQuadraticVariation.uniform_maxMesh_tendsto T)
  have hstateQV : TendstoInMeasure μ
      (fun k => ItoQuadraticVariation.weightedQV (Partition.uniform T k) W X) atTop
      (fun ω => ∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) := by
    apply tendstoInMeasure_of_difference hnoiseQV
    simpa only [ItoQuadraticVariation.weightedQV, ItoQuadraticVariation.increment] using hQVdiff
  have hrem := actual_remainder_tendstoInMeasure hB T hBmeas hBcont hU hf1 S hf2
    hsub hsecond X β σ x₀ hX hXcont hcompact hβ hβleft hσ hσleft hKβ hKσ
    hβbound hσbound heq havoid
  have hid (k : ℕ) : ∀ᵐ ω ∂μ, f (X T ω) - f (X 0 ω) =
      ItoProductApproximation.incrementSum (Partition.uniform T k) H D ω +
      ItoProductApproximation.incrementSum (Partition.uniform T k) H M ω +
      (1 / 2 : ℝ) * ItoQuadraticVariation.weightedQV (Partition.uniform T k) W X ω +
      PiecewiseTaylorRemainder.remainderSum (Partition.uniform T k) f S X ω := by
    filter_upwards [heq] with ω hω
    let p := Partition.uniform T k
    have ht := PiecewiseTaylorRemainder.partition_identity p f S X ω
    have hfirst :
        (∑ i : Fin (k + 1), deriv f (X (p.time i.castSucc) ω) *
          TaylorPartition.increment (TaylorRemainderInMeasure.sample p X ω) i) =
        ItoProductApproximation.incrementSum p H D ω +
          ItoProductApproximation.incrementSum p H M ω := by
      unfold ItoProductApproximation.incrementSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [TaylorPartition.increment, TaylorRemainderInMeasure.sample, H, D, M, φ]
      rw [hω _ (p.node_mem i.succ).2, hω _ (p.node_mem i.castSucc).2]
      ring
    have hsecond :
        (∑ i : Fin (k + 1), (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f S
          (X (p.time i.castSucc) ω) *
          TaylorPartition.increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2) =
        (1 / 2 : ℝ) * ItoQuadraticVariation.weightedQV p W X ω := by
      unfold ItoQuadraticVariation.weightedQV
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hWeq]
      dsimp only [TaylorPartition.increment, TaylorRemainderInMeasure.sample,
        ItoQuadraticVariation.increment]
      ring
    rw [hfirst, hsecond] at ht
    exact ht
  have hterminal := ae_eq_of_four_limits hdrift hnoise hstateQV hrem hid
  refine ⟨ψ, ?_, ?_⟩
  · exact ItoProductApproximation.productClass_ae_eq T hBmeas H σ hHp hσp hK hHb hσbound
  · filter_upwards [hterminal] with ω hω
    have hDb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω * β t ω| ≤ K * Kβ := by
      intro t ht ω
      rw [abs_mul]
      exact mul_le_mul (hHb t ht ω) (hβbound t ht ω) (abs_nonneg _) hK
    have hDint := predictable_path_integrable 𝓕 (hHp.mul hβp) T hDb ω
    change Integrable (fun t => H t ω * β t ω) (timeMeasure_T T) at hDint
    have hZb : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω * σ t ω ^ 2| ≤ (K₂ : ℝ) * Kσ ^ 2 := by
      intro t ht ω
      rw [abs_mul, abs_pow, sq_abs]
      apply mul_le_mul (hWb t ht ω) _ (sq_nonneg _) K₂.coe_nonneg
      nlinarith [hσbound t ht ω, sq_abs (σ t ω), abs_nonneg (σ t ω)]
    have hZint := predictable_path_integrable 𝓕 (hWp.mul hσ2p) T hZb ω
    change Integrable (fun t => W t ω * σ t ω ^ 2) (timeMeasure_T T) at hZint
    have hint :
        (∫ s, deriv f (X s ω) * β s ω +
          (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f S (X s ω) *
            σ s ω ^ 2 ∂timeMeasure_T T) =
        (∫ s, H s ω * β s ω ∂timeMeasure_T T) +
          (1 / 2 : ℝ) * (∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) := by
      calc
        _ = ∫ s, H s ω * β s ω +
            (1 / 2 : ℝ) * (W s ω * σ s ω ^ 2) ∂timeMeasure_T T := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by
            dsimp only
            rw [hWeq]
            dsimp [H]
            ring
        _ = _ := by rw [integral_add hDint (hZint.const_mul (1 / 2 : ℝ)), integral_const_mul]
    rw [hint]
    change f (X T ω) - f (X 0 ω) =
      (∫ s, H s ω * β s ω ∂timeMeasure_T T) + itoContinuousMod T hBmeas ψ T ω +
        (1 / 2 : ℝ) * (∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) + 0 at hω
    linarith

end ItoPort.PiecewiseItoFormula
