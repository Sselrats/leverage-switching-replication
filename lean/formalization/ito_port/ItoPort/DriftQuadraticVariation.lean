import ItoPort.TaylorPartition
import MathFin.Foundations.ItoIntegralCLM
import Mathlib.Analysis.Real.Sqrt

/-!
# Zero quadratic variation of an actual bounded drift integral

The drift is the actual Lebesgue integral on the nonnegative-real time axis
used by the Itô construction. Bounded measurable drift paths are integrable;
additivity of the integral identifies every grid increment with the integral
over its time cell. The quadratic variation estimates are then consequences
of the finite cell lengths, rather than assumptions about the increments.
-/

noncomputable section

namespace ItoPort.DriftQuadraticVariation

open MeasureTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open TaylorPartition
open scoped BigOperators NNReal ENNReal Topology

/-- The actual finite-time drift integral. -/
def drift (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s, b s ∂timeMeasure_T t

/-- The real length of a time cell. Nonnegativity follows from monotonicity. -/
def timeIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i : Fin n) : ℝ :=
  (t i.succ : ℝ) - t i.castSucc

/-- The actual maximum time increment, including empty grids. -/
def mesh {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : ℝ≥0 :=
  maxIncrement (fun i => (t i : ℝ))

/-- Bounded a.e. measurable paths are genuinely integrable on a finite horizon. -/
theorem integrable_of_bounded {T : ℝ≥0} {b : ℝ≥0 → ℝ} {K : ℝ}
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K) :
    Integrable b (timeMeasure_T T) := by
  apply (integrable_const K).mono' hb
  simpa only [Real.norm_eq_abs] using hbound

/-- Additivity on adjacent time intervals identifies the actual drift increment. -/
theorem drift_sub_eq_integral {T a c : ℝ≥0} {b : ℝ≥0 → ℝ}
    (hac : a ≤ c) (hcT : c ≤ T) (hb : Integrable b (timeMeasure_T T)) :
    drift b c - drift b a = ∫ s in Ioc a c, b s ∂timeMeasure := by
  have ha : IntegrableOn b (Ioc 0 a) timeMeasure :=
    hb.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right (hac.trans hcT)) le_rfl)
  have hacint : IntegrableOn b (Ioc a c) timeMeasure :=
    hb.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hcT) le_rfl)
  have h := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a))
    measurableSet_Ioc ha hacint
  rw [Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hac] at h
  dsimp [drift, timeMeasure_T]
  linarith

/-- The Lipschitz estimate for an actual bounded drift integral. The only
regularity assumption on the integrand is a.e. strong measurability. -/
theorem abs_drift_sub_le {T a c : ℝ≥0} {b : ℝ≥0 → ℝ} {K : ℝ}
    (hac : a ≤ c) (hcT : c ≤ T)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K) :
    |drift b c - drift b a| ≤ K * ((c : ℝ) - a) := by
  rw [drift_sub_eq_integral hac hcT (integrable_of_bounded hb hbound)]
  have hcell : ∀ᵐ s ∂timeMeasure.restrict (Ioc a c), ‖b s‖ ≤ K := by
    simpa only [Real.norm_eq_abs] using hbound.filter_mono
      (ae_mono (Measure.restrict_mono
        (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hcT) le_rfl))
  have hfinite : timeMeasure (Ioc a c) < ∞ := by
    rw [timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hlen : 0 ≤ (c : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hac)
  simpa only [Real.norm_eq_abs, Measure.real_def, timeMeasure_Ioc,
    ENNReal.toReal_ofReal hlen] using
    norm_setIntegral_le_of_norm_le_const_ae hfinite hcell

theorem timeIncrement_nonneg {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (i : Fin n) : 0 ≤ timeIncrement t i := by
  exact sub_nonneg.mpr (by exact_mod_cast ht i.castSucc_le_succ)

theorem timeIncrement_le_mesh {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i : Fin n) :
    timeIncrement t i ≤ (mesh t : ℝ) :=
  (le_abs_self _).trans (abs_increment_le_maxIncrement (fun j => (t j : ℝ)) i)

/-- Time-cell lengths telescope exactly. No strict grid ordering is required. -/
theorem sum_timeIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    (∑ i : Fin n, timeIncrement t i) =
      (t (Fin.last n) : ℝ) - t 0 := by
  dsimp [timeIncrement]
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) => (t i : ℝ))
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (t i : ℝ))
  linarith

/-- Sum of squared cell lengths is bounded by mesh times total horizon. -/
theorem sum_timeIncrement_sq_le {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) {T : ℝ≥0} (hT : t (Fin.last n) ≤ T) :
    (∑ i : Fin n, timeIncrement t i ^ 2) ≤ (mesh t : ℝ) * T := by
  calc
    _ ≤ ∑ i : Fin n, (mesh t : ℝ) * timeIncrement t i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [pow_two] using mul_le_mul_of_nonneg_right
        (timeIncrement_le_mesh t i) (timeIncrement_nonneg ht i)
    _ = (mesh t : ℝ) * ((t (Fin.last n) : ℝ) - t 0) := by
      rw [← Finset.mul_sum, sum_timeIncrement]
    _ ≤ (mesh t : ℝ) * T := by
      apply mul_le_mul_of_nonneg_left _ (mesh t).coe_nonneg
      have hh : (t (Fin.last n) : ℝ) ≤ T := by exact_mod_cast hT
      linarith [(t 0).coe_nonneg]

/-- Every state increment here is derived from the actual integral. -/
theorem abs_drift_increment_le {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) {T : ℝ≥0} (hT : t (Fin.last n) ≤ T)
    {b : ℝ≥0 → ℝ} {K : ℝ}
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K) (i : Fin n) :
    |increment (fun j => drift b (t j)) i| ≤ K * timeIncrement t i :=
  abs_drift_sub_le (ht i.castSucc_le_succ)
    ((ht (Fin.le_last i.succ)).trans hT) hb hbound

/-- The actual drift quadratic variation is at most `K² * mesh * T`. -/
theorem drift_quadraticVariation_le {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) {T : ℝ≥0} (hT : t (Fin.last n) ≤ T)
    {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K) :
    (∑ i : Fin n, increment (fun j => drift b (t j)) i ^ 2) ≤
      K ^ 2 * (mesh t : ℝ) * T := by
  calc
    _ ≤ ∑ i : Fin n, K ^ 2 * timeIncrement t i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_drift_increment_le t ht hT hb hbound i
      have hpos := mul_nonneg hK (timeIncrement_nonneg ht i)
      simpa only [sq_abs, mul_pow] using
        (sq_le_sq₀ (abs_nonneg _) hpos).2 h
    _ = K ^ 2 * ∑ i : Fin n, timeIncrement t i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * ((mesh t : ℝ) * T) :=
      mul_le_mul_of_nonneg_left (sum_timeIncrement_sq_le t ht hT) (sq_nonneg K)
    _ = _ := by ring

/-- Along any refining family with mesh tending to zero, the actual drift
quadratic variation tends to zero. -/
theorem drift_quadraticVariation_tendsto_zero
    {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (t : (k : ι) → Fin (n k + 1) → ℝ≥0)
    (ht : ∀ k, Monotone (t k)) {T : ℝ≥0}
    (hT : ∀ k, t k (Fin.last (n k)) ≤ T)
    {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K)
    (hmesh : Tendsto (fun k => (mesh (t k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => ∑ i : Fin (n k),
      increment (fun j => drift b (t k j)) i ^ 2) l (𝓝 0) := by
  apply squeeze_zero
    (fun k => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (fun k => drift_quadraticVariation_le (t k) (ht k) (hT k) hK hb hbound)
  simpa only [mul_zero, zero_mul] using (hmesh.const_mul (K ^ 2)).mul_const (T : ℝ)

/-- Finite weighted Cauchy--Schwarz in a form suitable for drift/noise cross
terms. This deterministic lemma makes no independence assumption. -/
theorem weighted_cross_sum_sq_le {n : ℕ} (H d z : Fin n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hH : ∀ i, |H i| ≤ L) :
    (∑ i : Fin n, H i * d i * z i) ^ 2 ≤
      L ^ 2 * (∑ i : Fin n, d i ^ 2) * ∑ i : Fin n, z i ^ 2 := by
  have hweighted : (∑ i : Fin n, (H i * d i) ^ 2) ≤
      L ^ 2 * ∑ i : Fin n, d i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hh : H i ^ 2 ≤ L ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hL).2 (hH i)
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hh (sq_nonneg (d i))
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => H i * d i) z).trans
    (mul_le_mul_of_nonneg_right hweighted (Finset.sum_nonneg fun i _ => sq_nonneg (z i)))

/-- The cross-term estimate uses the actual drift integral and arbitrary
noise increments with a bounded realized sum of squares. -/
theorem weighted_drift_cross_sum_sq_le {n : ℕ}
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    {T : ℝ≥0} (hT : t (Fin.last n) ≤ T)
    {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K)
    (H z : Fin n → ℝ) {L C : ℝ} (hL : 0 ≤ L)
    (hH : ∀ i, |H i| ≤ L) (hz : (∑ i : Fin n, z i ^ 2) ≤ C) :
    (∑ i : Fin n, H i * increment (fun j => drift b (t j)) i * z i) ^ 2 ≤
      L ^ 2 * (K ^ 2 * (mesh t : ℝ) * T) * C := by
  calc
    _ ≤ L ^ 2 * (∑ i : Fin n, increment (fun j => drift b (t j)) i ^ 2) *
        ∑ i : Fin n, z i ^ 2 :=
      weighted_cross_sum_sq_le H _ z hL hH
    _ ≤ L ^ 2 * (K ^ 2 * (mesh t : ℝ) * T) * ∑ i : Fin n, z i ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (drift_quadraticVariation_le t ht hT hK hb hbound)
          (sq_nonneg L)) (Finset.sum_nonneg fun i _ => sq_nonneg (z i))
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

/-- Bounded-weight drift/noise cross sums vanish along meshes tending to
zero when the noise has eventually bounded realized quadratic variation. -/
theorem weighted_drift_cross_sum_tendsto_zero
    {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (t : (k : ι) → Fin (n k + 1) → ℝ≥0)
    (ht : ∀ k, Monotone (t k)) {T : ℝ≥0}
    (hT : ∀ k, t k (Fin.last (n k)) ≤ T)
    {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K)
    (H z : (k : ι) → Fin (n k) → ℝ) {L C : ℝ}
    (hL : 0 ≤ L) (hH : ∀ k i, |H k i| ≤ L)
    (hz : ∀ᶠ k in l, (∑ i : Fin (n k), z k i ^ 2) ≤ C)
    (hmesh : Tendsto (fun k => (mesh (t k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => ∑ i : Fin (n k),
      H k i * increment (fun j => drift b (t k j)) i * z k i) l (𝓝 0) := by
  have hlimit : Tendsto
      (fun k => Real.sqrt (L ^ 2 * (K ^ 2 * (mesh (t k) : ℝ) * T) * C)) l (𝓝 0) := by
    have h := (((hmesh.const_mul (K ^ 2)).mul_const (T : ℝ)).const_mul (L ^ 2)).mul_const C
    simpa only [mul_zero, zero_mul, Real.sqrt_zero] using h.sqrt
  have habs : Tendsto
      (fun k => |∑ i : Fin (n k),
        H k i * increment (fun j => drift b (t k j)) i * z k i|) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) _ hlimit
    filter_upwards [hz] with k hk
    exact Real.abs_le_sqrt (weighted_drift_cross_sum_sq_le (t k) (ht k) (hT k)
      hK hb hbound (H k) (z k) hL (hH k) hk)
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using habs)

end ItoPort.DriftQuadraticVariation
