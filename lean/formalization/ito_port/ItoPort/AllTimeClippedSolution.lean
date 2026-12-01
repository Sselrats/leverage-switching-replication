import ItoPort.AllTimePathGluing
import ItoPort.FiniteHorizonContinuation

/-!
# Actual all-time solutions for globally Lipschitz and clipped CIR coefficients

Integer-horizon solutions are constructed by the finite Picard continuation theorem.
Finite-horizon uniqueness supplies their common-event compatibility. The resulting
continuous adapted process has an actual raw Itô integrand on each finite horizon,
with genuine finite-prefix moments and its common-event integral equation.

No integrability over the infinite time axis is asserted. In the CIR specialization,
the coefficients remain globally clipped; positivity and removal of clipping are
separate theorems that are not assumed or claimed here.
-/

noncomputable section

namespace ItoPort.AllTimeClippedSolution

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open FiniteHorizonSolution
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- An all-time path with actual finite-horizon Itô data. The finite-horizon
moment bounds may depend on the horizon, as may their actual integrand spaces. -/
structure GlobalSolution (hBmeas : ∀ t, Measurable (B t)) (b σ : ℝ → ℝ) (x₀ : ℝ) where
  process : ℝ≥0 → Ω → ℝ
  continuous : ∀ ω, Continuous fun t => process t ω
  adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas) process
  initial : ∀ ω, process 0 ω = x₀
  diffusion : ∀ T : ℝ≥0, Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)
  momentBound : ℝ≥0 → ℝ
  moments : ∀ T t : ℝ≥0, t ≤ T → MemLp (process t) 2 μ ∧
    (∫ ω, (process t ω) ^ 2 ∂μ) ≤ momentBound T
  coefficient : ∀ T : ℝ≥0, ⇑(diffusion T) =ᵐ[(timeMeasure_T T).prod μ]
    fun z => σ (process z.1 z.2)
  equation : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → process t ω = x₀ +
    (∫ s, b (process s ω) ∂timeMeasure_T t) + itoContinuousMod T hBmeas (diffusion T) t ω

namespace GlobalSolution

variable {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ}

/-- Every finite prefix is an actual finite solution after deterministic freezing. -/
def toFinite (S : GlobalSolution (μ := μ) hBmeas b σ x₀) (T : ℝ≥0) :
    FiniteHorizonSolution.Solution (μ := μ) T hBmeas b σ x₀ where
  process := PastForcing.frozenPast T S.process
  diffusion := S.diffusion T
  momentBound := S.momentBound T
  continuous := PastForcing.frozenPast_continuous T S.continuous
  adapted := PastForcing.frozenPast_stronglyAdapted T S.adapted
  initial := by
    intro ω
    simpa only [PastForcing.frozenPast, min_eq_left (show 0 ≤ T from zero_le)] using S.initial ω
  frozen := by
    intro t ht ω
    simp only [PastForcing.frozenPast, min_eq_right ht, min_self]
  moments := fun t => S.moments T (min t T) (min_le_right t T)
  coefficient := by
    have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ≤ T :=
      Measure.quasiMeasurePreserving_fst.ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2)
    filter_upwards [S.coefficient T, ht] with z hc hz
    rw [hc, PastForcing.frozenPast, min_eq_left hz]
  equation := by
    filter_upwards [S.equation T] with ω he t ht
    have hd : (∫ s, b (PastForcing.frozenPast T S.process s ω) ∂timeMeasure_T t) =
        ∫ s, b (S.process s ω) ∂timeMeasure_T t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [PastForcing.frozenPast, min_eq_left (hs.2.trans ht)]
    rw [PastForcing.frozenPast_eq_before T ht, hd]
    exact he t ht

theorem toFinite_process_eq (S : GlobalSolution (μ := μ) hBmeas b σ x₀)
    (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    (S.toFinite T).process t ω = S.process t ω :=
  PastForcing.frozenPast_eq_before T ht ω

/-- Actual integrands on different horizons are compatible under restriction. -/
theorem diffusion_restrict (S : GlobalSolution (μ := μ) hBmeas b σ x₀)
    (a T : ℝ≥0) (haT : a ≤ T) :
    HorizonRestriction.restrict a T haT hBmeas (S.diffusion T) = S.diffusion a := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have hle : (timeMeasure_T a).prod μ ≤ (timeMeasure_T T).prod μ := by
    rw [← HorizonCoefficientGluing.product_restrict_band a T haT]
    exact Measure.restrict_le_self
  filter_upwards [HorizonRestriction.restrict_coeFn_product a T haT hBmeas (S.diffusion T),
    (S.coefficient T).filter_mono (ae_mono hle), S.coefficient a] with z hr hT ha
  exact hr.trans (hT.trans ha.symm)

end GlobalSolution

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (x₀ : ℝ)

/-- Each selected solution is supplied by actual finite Picard continuation. -/
def finiteSolution (T : ℝ≥0) : Solution (μ := μ) T hBmeas b σ x₀ :=
  Classical.choice (FiniteHorizonContinuation.exists_solution hB hBmeas hBcont hb hσ x₀ T)

def integerPaths (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  (finiteSolution hB hBmeas hBcont hb hσ x₀ n).process

theorem integerPaths_compatible (m n : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    t ≤ m → t ≤ n → integerPaths hB hBmeas hBcont hb hσ x₀ m t ω =
      integerPaths hB hBmeas hBcont hb hσ x₀ n t ω := by
  rcases le_total m n with hmn | hnm
  · have he := FiniteHorizonUniqueness.agrees_on_smaller_horizon hB hBcont
      (show (m : ℝ≥0) ≤ n by exact_mod_cast hmn)
      (finiteSolution hB hBmeas hBcont hb hσ x₀ m)
      (finiteSolution hB hBmeas hBcont hb hσ x₀ n) hb hσ
    filter_upwards [he] with ω hω t htm _
    exact hω t htm
  · have he := FiniteHorizonUniqueness.agrees_on_smaller_horizon hB hBcont
      (show (n : ℝ≥0) ≤ m by exact_mod_cast hnm)
      (finiteSolution hB hBmeas hBcont hb hσ x₀ n)
      (finiteSolution hB hBmeas hBcont hb hσ x₀ m) hb hσ
    filter_upwards [he] with ω hω t _ htn
    exact (hω t htn).symm

/-- The actual patched and repaired all-time process. -/
def process : ℝ≥0 → Ω → ℝ :=
  AllTimePathGluing.process (μ := μ) (integerPaths hB hBmeas hBcont hb hσ x₀) x₀

theorem process_continuous (ω : Ω) :
    Continuous fun t => process hB hBmeas hBcont hb hσ x₀ t ω :=
  AllTimePathGluing.process_continuous _ x₀
    (fun n => (finiteSolution hB hBmeas hBcont hb hσ x₀ n).continuous) ω

theorem process_adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas)
    (process hB hBmeas hBcont hb hσ x₀) :=
  AllTimePathGluing.process_adapted hBmeas _ x₀
    (fun n => (finiteSolution hB hBmeas hBcont hb hσ x₀ n).adapted)
    (integerPaths_compatible hB hBmeas hBcont hb hσ x₀)

theorem process_zero (ω : Ω) : process hB hBmeas hBcont hb hσ x₀ 0 ω = x₀ :=
  AllTimePathGluing.process_zero _ x₀
    (fun n => (finiteSolution hB hBmeas hBcont hb hσ x₀ n).initial) ω

/-- The common process agrees with any actual solution on its finite horizon. -/
theorem process_agrees_solution (T : ℝ≥0) (S : Solution (μ := μ) T hBmeas b σ x₀) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → process hB hBmeas hBcont hb hσ x₀ t ω = S.process t ω := by
  let n := AllTimePathGluing.horizonIndex T
  have hTn : T ≤ (n : ℝ≥0) := (AllTimePathGluing.lt_horizonIndex T).le
  have hg := AllTimePathGluing.process_agrees _ x₀
    (integerPaths_compatible hB hBmeas hBcont hb hσ x₀)
  have hs := FiniteHorizonUniqueness.agrees_on_smaller_horizon hB hBcont hTn S
    (finiteSolution hB hBmeas hBcont hb hσ x₀ n) hb hσ
  filter_upwards [hg, hs] with ω hg hs t ht
  exact (hg n t (ht.trans hTn)).trans (hs t ht).symm

/-- The integrand on a finite prefix is an actual integrand of its constructed solution. -/
def diffusion (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (finiteSolution hB hBmeas hBcont hb hσ x₀ T).diffusion

def momentBound (T : ℝ≥0) : ℝ :=
  (finiteSolution hB hBmeas hBcont hb hσ x₀ T).momentBound

theorem process_agrees_product (T : ℝ≥0) :
    Function.uncurry (process hB hBmeas hBcont hb hσ x₀) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (finiteSolution hB hBmeas hBcont hb hσ x₀ T).process := by
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2)
  filter_upwards [ht, Measure.quasiMeasurePreserving_snd.ae
    (process_agrees_solution hB hBmeas hBcont hb hσ x₀ T
      (finiteSolution hB hBmeas hBcont hb hσ x₀ T))] with z ht he
  exact he z.1 ht

/-- Genuine L² integrability on every finite prefix, not on the infinite time axis. -/
theorem process_memLp (T : ℝ≥0) :
    MemLp (Function.uncurry (process hB hBmeas hBcont hb hσ x₀)) 2
      ((timeMeasure_T T).prod μ) :=
  (SolutionDifferenceEnergy.process_memLp (finiteSolution hB hBmeas hBcont hb hσ x₀ T) T).ae_eq
    (process_agrees_product hB hBmeas hBcont hb hσ x₀ T).symm

theorem moments (T t : ℝ≥0) (ht : t ≤ T) :
    MemLp (process hB hBmeas hBcont hb hσ x₀ t) 2 μ ∧
      (∫ ω, (process hB hBmeas hBcont hb hσ x₀ t ω) ^ 2 ∂μ) ≤
        momentBound hB hBmeas hBcont hb hσ x₀ T := by
  have he : process hB hBmeas hBcont hb hσ x₀ t =ᵐ[μ]
      (finiteSolution hB hBmeas hBcont hb hσ x₀ T).process t := by
    filter_upwards [process_agrees_solution hB hBmeas hBcont hb hσ x₀ T
      (finiteSolution hB hBmeas hBcont hb hσ x₀ T)] with ω hω
    exact hω t ht
  refine ⟨((finiteSolution hB hBmeas hBcont hb hσ x₀ T).moments t).1.ae_eq he.symm, ?_⟩
  calc
    _ = ∫ ω, ((finiteSolution hB hBmeas hBcont hb hσ x₀ T).process t ω) ^ 2 ∂μ :=
      integral_congr_ae (he.fun_comp fun x => x ^ 2)
    _ ≤ _ := ((finiteSolution hB hBmeas hBcont hb hσ x₀ T).moments t).2

theorem coefficient (T : ℝ≥0) :
    ⇑(diffusion hB hBmeas hBcont hb hσ x₀ T) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => σ (process hB hBmeas hBcont hb hσ x₀ z.1 z.2) := by
  filter_upwards [(finiteSolution hB hBmeas hBcont hb hσ x₀ T).coefficient,
    process_agrees_product hB hBmeas hBcont hb hσ x₀ T] with z hc hp
  exact hc.trans (congrArg σ hp.symm)

theorem equation (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    process hB hBmeas hBcont hb hσ x₀ t ω = x₀ +
      (∫ s, b (process hB hBmeas hBcont hb hσ x₀ s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas (diffusion hB hBmeas hBcont hb hσ x₀ T) t ω := by
  filter_upwards [(finiteSolution hB hBmeas hBcont hb hσ x₀ T).equation,
    process_agrees_solution hB hBmeas hBcont hb hσ x₀ T
      (finiteSolution hB hBmeas hBcont hb hσ x₀ T)] with ω he hp t ht
  rw [hp t ht, he t ht]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [hp s (hs.2.trans ht)]

/-- All fields are supplied by the preceding construction and transfer proofs. -/
def solution : GlobalSolution (μ := μ) hBmeas b σ x₀ where
  process := process hB hBmeas hBcont hb hσ x₀
  continuous := process_continuous hB hBmeas hBcont hb hσ x₀
  adapted := process_adapted hB hBmeas hBcont hb hσ x₀
  initial := process_zero hB hBmeas hBcont hb hσ x₀
  diffusion := diffusion hB hBmeas hBcont hb hσ x₀
  momentBound := momentBound hB hBmeas hBcont hb hσ x₀
  moments := moments hB hBmeas hBcont hb hσ x₀
  coefficient := coefficient hB hBmeas hBcont hb hσ x₀
  equation := equation hB hBmeas hBcont hb hσ x₀

include hB hBcont hb hσ in
/-- Actual all-time existence for globally Lipschitz scalar coefficients. -/
theorem exists_solution : Nonempty (GlobalSolution (μ := μ) hBmeas b σ x₀) :=
  ⟨solution hB hBmeas hBcont hb hσ x₀⟩

include hB hBcont in
/-- Actual all-time existence for clipped CIR coefficients. No unclipped
positivity or compatibility of different clipping levels is asserted. -/
theorem exists_clipped_solution {F l u : ℝ} (hF : 0 < F) (hl : 0 < l) (hlu : l ≤ u) :
    Nonempty (GlobalSolution (μ := μ) hBmeas
      (CIRLocalCoefficients.clippedDrift l u)
      (CIRLocalCoefficients.clippedDiffusion F l u) x₀) :=
  exists_solution hB hBmeas hBcont
    (CIRLocalCoefficients.clippedDrift_lipschitz l u)
    (CIRLocalCoefficients.clippedDiffusion_lipschitz hF hl hlu) x₀

end ItoPort.AllTimeClippedSolution
