import MathFin.Foundations.ItoIntegralL2
import Mathlib.Probability.Distributions.Gaussian.Real
import ItoPort.DriftQuadraticVariation

/-!
# Weighted quadratic variation errors on deterministic partitions

The centered squared increments and their weighted orthogonality are derived
from the actual Brownian law and independence from the past. In particular,
the Gaussian fourth moment and the error energy are conclusions, not inputs.
-/

noncomputable section

namespace ItoPort.WeightedQuadraticVariation

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIsometryAdapted
open scoped NNReal ENNReal BigOperators Topology

/-- The fourth derivative at zero of the centered Gaussian MGF. -/
theorem gaussian_mgf_fourth_derivative (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  let E : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  have he (x : ℝ) : HasDerivAt E (v * x * E x) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul v).div_const 2).exp using 1 <;>
      dsimp [E]; ring
  have h₁ (x : ℝ) : HasDerivAt (fun t => v * t * E t)
      ((v + v ^ 2 * x ^ 2) * E x) x := by
    convert ((hasDerivAt_id x).const_mul v).mul (he x) using 1
    · rfl
    · simp only [id_eq]
      ring
  have h₂ (x : ℝ) : HasDerivAt (fun t => (v + v ^ 2 * t ^ 2) * E t)
      ((3 * v ^ 2 * x + v ^ 3 * x ^ 3) * E x) x := by
    convert ((hasDerivAt_const x v).add
      (((hasDerivAt_id x).pow 2).const_mul (v ^ 2))).mul (he x) using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq]
      ring
  have h₃ (x : ℝ) : HasDerivAt (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * E t)
      ((3 * v ^ 2 + 6 * v ^ 3 * x ^ 2 + v ^ 4 * x ^ 4) * E x) x := by
    convert (((hasDerivAt_id x).const_mul (3 * v ^ 2)).add
      (((hasDerivAt_id x).pow 3).const_mul (v ^ 3))).mul (he x) using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq]
      ring
  have heq : deriv E = fun t => v * t * E t := funext fun x => (he x).deriv
  have h₁eq : deriv (fun t => v * t * E t) =
      fun t => (v + v ^ 2 * t ^ 2) * E t := funext fun x => (h₁ x).deriv
  have h₂eq : deriv (fun t => (v + v ^ 2 * t ^ 2) * E t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * E t := funext fun x => (h₂ x).deriv
  change iteratedDeriv 4 E 0 = _
  rw [iteratedDeriv_succ', heq, iteratedDeriv_succ', h₁eq,
    iteratedDeriv_succ', h₂eq,
    iteratedDeriv_one, (h₃ 0).deriv]
  simp [E]

/-- The exact fourth moment of a centered Gaussian, including zero variance. -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero
    (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  change iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 v)) 0 =
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) at h
  rw [mgf_fun_id_gaussianReal] at h
  simpa only [zero_mul, zero_add, gaussian_mgf_fourth_derivative] using h.symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A Brownian increment has its exact Gaussian fourth moment. -/
theorem increment_fourth_moment (hB : IsPreBrownianReal B μ) (s t : ℝ≥0) :
    (∫ ω, (B t ω - B s ω) ^ 4 ∂μ) = 3 * ((t : ℝ) - s) ^ 2 := by
  have h := (hB.hasLaw_sub t s).integral_comp
    (f := fun x : ℝ => x ^ 4) (by fun_prop)
  simpa [Function.comp_def, integral_pow_four_gaussianReal, Real.dist_eq] using h

omit [IsProbabilityMeasure μ] in
/-- Squared Brownian increments are genuinely in L², by Gaussian L⁴. -/
theorem increment_square_memLp_two (hB : IsPreBrownianReal B μ) (s t : ℝ≥0) :
    MemLp (fun ω => (B t ω - B s ω) ^ 2) 2 μ := by
  have h4 : MemLp (fun ω => B t ω - B s ω) 4 μ :=
    (hB.hasLaw_sub t s).hasGaussianLaw.memLp (by norm_num)
  apply (memLp_two_iff_integrable_sq (h4.aestronglyMeasurable.pow 2)).mpr
  convert h4.integrable_norm_pow (by norm_num) using 1
  funext ω
  rw [show ‖B t ω - B s ω‖ ^ 4 = (‖B t ω - B s ω‖ ^ 2) ^ 2 by ring]
  simp only [Real.norm_eq_abs, sq_abs, Pi.pow_apply]

/-- The fluctuation of squared Brownian increments about the elapsed time. -/
def centeredSquare (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  (B t ω - B s ω) ^ 2 - ((t : ℝ) - s)

theorem centeredSquare_measurable (hBmeas : ∀ t, Measurable (B t)) (s t : ℝ≥0) :
    Measurable (centeredSquare B s t) :=
  (((hBmeas t).sub (hBmeas s)).pow_const 2).sub_const _

theorem centeredSquare_memLp_two (hB : IsPreBrownianReal B μ) (s t : ℝ≥0) :
    MemLp (centeredSquare B s t) 2 μ :=
  (increment_square_memLp_two hB s t).sub (memLp_const _)

/-- Its mean is actually zero on each forward interval. -/
theorem centeredSquare_mean (hB : IsPreBrownianReal B μ)
    {s t : ℝ≥0} (hst : s ≤ t) : (∫ ω, centeredSquare B s t ω ∂μ) = 0 := by
  unfold centeredSquare
  rw [integral_sub ((increment_square_memLp_two hB s t).integrable (by norm_num))
    (integrable_const _), integral_increment_sq hB hst]
  simp

/-- The centered square has exact second moment `2 * elapsed_time²`. -/
theorem centeredSquare_second_moment (hB : IsPreBrownianReal B μ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, centeredSquare B s t ω ^ 2 ∂μ) = 2 * ((t : ℝ) - s) ^ 2 := by
  have h2 := (increment_square_memLp_two hB s t).integrable (by norm_num)
  have h4 : Integrable (fun ω => (B t ω - B s ω) ^ 4) μ := by
    simpa only [← pow_mul] using (increment_square_memLp_two hB s t).integrable_sq
  have he : (fun ω => centeredSquare B s t ω ^ 2) =
      fun ω => (B t ω - B s ω) ^ 4 -
        (2 * ((t : ℝ) - s)) * (B t ω - B s ω) ^ 2 + ((t : ℝ) - s) ^ 2 := by
    funext ω
    unfold centeredSquare
    ring
  have hi : Integrable (fun ω => (B t ω - B s ω) ^ 4 -
      (2 * ((t : ℝ) - s)) * (B t ω - B s ω) ^ 2) μ :=
    h4.sub (h2.const_mul (2 * ((t : ℝ) - s)))
  rw [he, integral_add hi (integrable_const (((t : ℝ) - s) ^ 2)),
    integral_sub h4 (h2.const_mul (2 * ((t : ℝ) - s))), integral_const_mul,
    increment_fourth_moment hB s t, integral_increment_sq hB hst]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

omit [IsProbabilityMeasure μ] in
/-- The actual centered squared increment is independent of the past. -/
theorem adapted_indepFun_centeredSquare (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : AdaptedAt B s H) : IndepFun H (centeredSquare B s t) μ := by
  have h := (adapted_indepFun_increment hB hBmeas hst hH).comp
    (φ := id) (ψ := fun x : ℝ => x ^ 2 - ((t : ℝ) - s)) measurable_id (by fun_prop)
  exact h

/-- Centering survives multiplication by an actual past-measurable weight. -/
theorem adapted_weighted_mean (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : AdaptedAt B s H) :
    (∫ ω, H ω * centeredSquare B s t ω ∂μ) = 0 := by
  rw [(adapted_indepFun_centeredSquare hB hBmeas hst hH).integral_fun_mul_eq_mul_integral
    (hH.measurable hBmeas).aestronglyMeasurable
    (centeredSquare_measurable hBmeas s t).aestronglyMeasurable,
    centeredSquare_mean hB hst, mul_zero]

/-- Genuine L² membership of a weighted fluctuation follows from independence
and the two actual second moments. -/
theorem adapted_weighted_memLp_two (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : AdaptedAt B s H) (hH2 : MemLp H 2 μ) :
    MemLp (fun ω => H ω * centeredSquare B s t ω) 2 μ := by
  have hi := adapted_indepFun_centeredSquare hB hBmeas hst hH
  have hisq := hi.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
    (by fun_prop) (by fun_prop)
  have hm := (hH.measurable hBmeas).mul (centeredSquare_measurable hBmeas s t)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi := hisq.integrable_mul hH2.integrable_sq
    (centeredSquare_memLp_two hB s t).integrable_sq
  change Integrable (fun ω => H ω ^ 2 * centeredSquare B s t ω ^ 2) μ at hi
  change Integrable (fun ω => (H ω * centeredSquare B s t ω) ^ 2) μ
  simpa only [mul_pow] using hi

/-- The precise diagonal energy retains the actual random weight's moment. -/
theorem adapted_weighted_second_moment (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : AdaptedAt B s H) :
    (∫ ω, (H ω * centeredSquare B s t ω) ^ 2 ∂μ) =
      (∫ ω, (H ω) ^ 2 ∂μ) * (2 * ((t : ℝ) - s) ^ 2) := by
  have hi := (adapted_indepFun_centeredSquare hB hBmeas hst hH).comp
    (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop)
  have hk := hi.integral_fun_mul_eq_mul_integral
    ((hH.measurable hBmeas).pow_const 2).aestronglyMeasurable
    ((centeredSquare_measurable hBmeas s t).pow_const 2).aestronglyMeasurable
  change (∫ ω, H ω ^ 2 * centeredSquare B s t ω ^ 2 ∂μ) =
    (∫ ω, H ω ^ 2 ∂μ) * (∫ ω, centeredSquare B s t ω ^ 2 ∂μ) at hk
  simpa only [← mul_pow, centeredSquare_second_moment hB hst] using hk

/-- An earlier fluctuation is measurable at every time after its right endpoint. -/
theorem centeredSquare_adaptedAt {r s t : ℝ≥0} (hrt : r ≤ t) (hst : s ≤ t) :
    AdaptedAt B t (centeredSquare B r s) := by
  have hΔ := (adaptedAt_eval (B := B) hst).sub (adaptedAt_eval hrt)
  have hc : AdaptedAt B t (fun _ : Ω => (s : ℝ) - r) :=
    ⟨fun _ => (s : ℝ) - r, measurable_const, rfl⟩
  change AdaptedAt B t (fun ω => (B s ω - B r ω) ^ 2 - ((s : ℝ) - r))
  simpa only [pow_two] using (hΔ.mul hΔ).sub hc

/-- Distinct adapted weighted fluctuations on separated intervals are
orthogonal, although their random weights need not be independent. -/
theorem weighted_cross_eq_zero (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {r s t u : ℝ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    {H G : Ω → ℝ} (hH : AdaptedAt B r H) (hG : AdaptedAt B t G) :
    (∫ ω, (H ω * centeredSquare B r s ω) * (G ω * centeredSquare B t u ω) ∂μ) = 0 := by
  have hpast := ((hH.mono (hrs.trans hst)).mul
    (centeredSquare_adaptedAt (hrs.trans hst) hst)).mul hG
  have hm := adapted_weighted_mean hB hBmeas htu hpast
  convert hm using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by ring

/-- The actual weighted squared-increment error on a finite deterministic grid. -/
def errorSum {n : ℕ} (B : ℝ≥0 → Ω → ℝ) (time : Fin (n + 1) → ℝ≥0)
    (H : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, H i ω * centeredSquare B (time i.castSucc) (time i.succ) ω

section Partition

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  {n : ℕ} (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time)
  (H : Fin n → Ω → ℝ) (hH : ∀ i, AdaptedAt B (time i.castSucc) (H i))
  (hH2 : ∀ i, MemLp (H i) 2 μ)

include hB hBmeas htime hH hH2

theorem errorSum_memLp_two : MemLp (errorSum B time H) 2 μ :=
  memLp_finsetSum _ fun i _ => adapted_weighted_memLp_two hB hBmeas
    (htime (Fin.castSucc_le_succ i)) (hH i) (hH2 i)

theorem errorSum_mean : (∫ ω, errorSum B time H ω ∂μ) = 0 := by
  unfold errorSum
  rw [integral_finsetSum _ (fun i _ => (adapted_weighted_memLp_two hB hBmeas
    (htime (Fin.castSucc_le_succ i)) (hH i) (hH2 i)).integrable (by norm_num))]
  simp only [adapted_weighted_mean hB hBmeas
    (htime (Fin.castSucc_le_succ _)) (hH _), Finset.sum_const_zero]

/-- The exact error energy is the sum of actual diagonal energies; all cross
terms vanish by forward-increment independence from the accumulated past. -/
theorem errorSum_second_moment :
    (∫ ω, errorSum B time H ω ^ 2 ∂μ) =
      2 * ∑ i, (∫ ω, H i ω ^ 2 ∂μ) * ((time i.succ : ℝ) - time i.castSucc) ^ 2 := by
  let Z : Fin n → Ω → ℝ := fun i ω =>
    H i ω * centeredSquare B (time i.castSucc) (time i.succ) ω
  have hZ (i : Fin n) : MemLp (Z i) 2 μ :=
    adapted_weighted_memLp_two hB hBmeas (htime (Fin.castSucc_le_succ i)) (hH i) (hH2 i)
  have hmean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 :=
    adapted_weighted_mean hB hBmeas (htime (Fin.castSucc_le_succ i)) (hH i)
  have hcross {i j : Fin n} (hij : i < j) : (∫ ω, Z i ω * Z j ω ∂μ) = 0 := by
    have hsep : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact weighted_cross_eq_zero hB hBmeas (htime (Fin.castSucc_le_succ i))
      (htime hsep) (htime (Fin.castSucc_le_succ j)) (hH i) (hH j)
  have hcov (i j : Fin n) : covariance (Z i) (Z j) μ =
      if i = j then (∫ ω, H i ω ^ 2 ∂μ) *
        (2 * ((time i.succ : ℝ) - time i.castSucc) ^ 2) else 0 := by
    rw [covariance_eq_sub (hZ i) (hZ j), hmean i, hmean j, mul_zero, sub_zero]
    change (∫ ω, Z i ω * Z j ω ∂μ) = _
    split_ifs with hij
    · subst j
      simpa only [Z, ← pow_two] using adapted_weighted_second_moment hB hBmeas
        (htime (Fin.castSucc_le_succ i)) (hH i)
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hcross h
      · simpa only [mul_comm] using hcross h
  rw [← variance_of_integral_eq_zero (errorSum_memLp_two hB hBmeas time htime H hH hH2).aemeasurable
    (errorSum_mean hB hBmeas time htime H hH hH2)]
  change variance (fun ω => ∑ i, Z i ω) μ = _
  rw [variance_fun_sum hZ]
  simp_rw [hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The weighted error as an actual L² random variable. -/
def errorLp : Lp ℝ 2 μ :=
  (errorSum_memLp_two hB hBmeas time htime H hH hH2).toLp (errorSum B time H)

theorem errorLp_norm_sq :
    ‖errorLp hB hBmeas time htime H hH hH2‖ ^ 2 =
      ∫ ω, errorSum B time H ω ^ 2 ∂μ := by
  rw [lp_two_norm_sq]
  apply integral_congr_ae
  filter_upwards [(errorSum_memLp_two hB hBmeas time htime H hH hH2).coeFn_toLp]
    with ω hω
  change ((errorSum_memLp_two hB hBmeas time htime H hH hH2).toLp
    (errorSum B time H)) ω = errorSum B time H ω at hω
  change (((errorSum_memLp_two hB hBmeas time htime H hH hH2).toLp
    (errorSum B time H)) ω) ^ 2 = _
  rw [hω]

end Partition

/-- Uniformly bounded predictable weights give the explicit partition error
bound, with genuine L² membership of the resulting random sum. -/
theorem errorSum_moments_of_bound (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time)
    (H : Fin n → Ω → ℝ) (hH : ∀ i, AdaptedAt B (time i.castSucc) (H i))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) :
    MemLp (errorSum B time H) 2 μ ∧
      (∫ ω, errorSum B time H ω ^ 2 ∂μ) ≤
        2 * K ^ 2 * ∑ i : Fin n, ((time i.succ : ℝ) - time i.castSucc) ^ 2 := by
  have hH2 (i : Fin n) : MemLp (H i) 2 μ :=
    MemLp.of_bound (hH i |>.measurable hBmeas).aestronglyMeasurable K
      (by simpa only [Real.norm_eq_abs] using hbound i)
  refine ⟨errorSum_memLp_two hB hBmeas time htime H hH hH2, ?_⟩
  rw [errorSum_second_moment hB hBmeas time htime H hH hH2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    (∫ ω, H i ω ^ 2 ∂μ) ≤ ∫ _ : Ω, K ^ 2 ∂μ := by
      apply integral_mono_ae (hH2 i).integrable_sq (integrable_const _)
      filter_upwards [hbound i] with ω hω
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr hω
    _ = _ := by simp

/-- The actual fluctuation energy tends to zero at the mesh rate. -/
theorem errorSum_second_moment_le_mesh (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time)
    {T : ℝ≥0} (hT : time (Fin.last n) ≤ T)
    (H : Fin n → Ω → ℝ) (hH : ∀ i, AdaptedAt B (time i.castSucc) (H i))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) :
    (∫ ω, errorSum B time H ω ^ 2 ∂μ) ≤
      2 * K ^ 2 * (DriftQuadraticVariation.mesh time : ℝ) * T := by
  calc
    _ ≤ 2 * K ^ 2 * ∑ i : Fin n, ((time i.succ : ℝ) - time i.castSucc) ^ 2 :=
      (errorSum_moments_of_bound hB hBmeas time htime H hH hK hbound).2
    _ ≤ 2 * K ^ 2 * ((DriftQuadraticVariation.mesh time : ℝ) * T) :=
      mul_le_mul_of_nonneg_left (DriftQuadraticVariation.sum_timeIncrement_sq_le
        time htime hT) (mul_nonneg (by norm_num) (sq_nonneg K))
    _ = _ := by ring

/-- Mean-square convergence of the actual weighted quadratic-variation error
on any refining family of finite deterministic partitions. -/
theorem errorSum_second_moment_tendsto_zero
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (time : (k : ι) → Fin (n k + 1) → ℝ≥0)
    (htime : ∀ k, Monotone (time k)) {T : ℝ≥0}
    (hT : ∀ k, time k (Fin.last (n k)) ≤ T)
    (H : (k : ι) → Fin (n k) → Ω → ℝ)
    (hH : ∀ k i, AdaptedAt B (time k i.castSucc) (H k i))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ k i, ∀ᵐ ω ∂μ, |H k i ω| ≤ K)
    (hmesh : Tendsto (fun k => (DriftQuadraticVariation.mesh (time k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => ∫ ω, errorSum B (time k) (H k) ω ^ 2 ∂μ) l (𝓝 0) := by
  apply squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _)
    (fun k => errorSum_second_moment_le_mesh hB hBmeas (time k) (htime k)
      (hT k) (H k) (hH k) hK (hbound k))
  simpa only [mul_zero, zero_mul] using (hmesh.const_mul (2 * K ^ 2)).mul_const (T : ℝ)

/-- The same convergence holds in the actual L² space, not merely for
expressions involving totalized real integrals. -/
theorem errorLp_tendsto_zero
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (time : (k : ι) → Fin (n k + 1) → ℝ≥0)
    (htime : ∀ k, Monotone (time k)) {T : ℝ≥0}
    (hT : ∀ k, time k (Fin.last (n k)) ≤ T)
    (H : (k : ι) → Fin (n k) → Ω → ℝ)
    (hH : ∀ k i, AdaptedAt B (time k i.castSucc) (H k i))
    (hH2 : ∀ k i, MemLp (H k i) 2 μ)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ k i, ∀ᵐ ω ∂μ, |H k i ω| ≤ K)
    (hmesh : Tendsto (fun k => (DriftQuadraticVariation.mesh (time k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => errorLp hB hBmeas (time k) (htime k) (H k) (hH k) (hH2 k))
      l (𝓝 0) := by
  have he := errorSum_second_moment_tendsto_zero hB hBmeas n time htime hT H hH hK hbound hmesh
  have hs : Tendsto (fun k => Real.sqrt (∫ ω, errorSum B (time k) (H k) ω ^ 2 ∂μ))
      l (𝓝 0) := by simpa only [Real.sqrt_zero] using he.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.2
  convert hs using 1
  funext k
  rw [← errorLp_norm_sq hB hBmeas (time k) (htime k) (H k) (hH k) (hH2 k),
    Real.sqrt_sq (norm_nonneg _)]

end ItoPort.WeightedQuadraticVariation
