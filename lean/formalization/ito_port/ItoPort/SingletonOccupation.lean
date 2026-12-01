import ItoPort.SmoothAbsBarrier
import ItoPort.CIRPredictable
import ItoPort.CIRLocalCoefficients
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singleton occupation from a smooth absolute-value Itô identity

The smooth barrier gives an `O(ε)` bound for the expected masked occupation
of a singleton. Sending `ε` to zero proves product-a.e. avoidance and
sample-path zero occupation. Every integral used in this argument is proved
integrable from bounded measurable coefficients.

The generic stochastic implication below explicitly assumes the family of
smooth-barrier Itô identities. The identities themselves, and their later
use for the actual CIR solution, are separate obligations. The final
coefficient lemma verifies the CIR nondegeneracy constant on a positive
compact interval, retaining the stopping mask even at a boundary singleton.
-/

noncomputable section

namespace ItoPort.SingletonOccupation

open MeasureTheory Set Filter
open scoped Topology NNReal
open SmoothAbsBarrier

variable {A Ω Time : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [MeasurableSpace Time]
variable {ν : Measure A} {μ : Measure Ω} {τ : Measure Time}

theorem epsilon_le_value (c x : ℝ) {ε : ℝ} (_hε : 0 ≤ ε) :
    ε ≤ value c ε x := by
  have hv : 0 ≤ value c ε x := Real.sqrt_nonneg _
  nlinarith [value_sq c ε x, sq_nonneg (x - c)]

theorem curvature_le_inv (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    curvature c ε x ≤ ε⁻¹ := by
  have hv := value_pos c x hε
  have hve := epsilon_le_value c x hε.le
  have hp : ε ^ 3 ≤ (value c ε x) ^ 3 := pow_le_pow_left₀ hε.le hve 3
  calc
    curvature c ε x ≤ ε ^ 2 / ε ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hε 3) hp
    _ = ε⁻¹ := by field_simp

theorem slope_measurable (c ε : ℝ) : Measurable (slope c ε) :=
  (measurable_id.sub_const c).div
    (((measurable_id.sub_const c).pow_const 2).add_const (ε ^ 2)).sqrt

theorem curvature_measurable (c ε : ℝ) : Measurable (curvature c ε) :=
  measurable_const.div
    (((((measurable_id.sub_const c).pow_const 2).add_const (ε ^ 2)).sqrt).pow_const 3)

def occupation (c : ℝ) (X mask : A → ℝ) (z : A) : ℝ :=
  mask z * if X z = c then 1 else 0

def generator (c ε : ℝ) (X drift variance : A → ℝ) (z : A) : ℝ :=
  slope c ε (X z) * drift z + (1 / 2 : ℝ) * (curvature c ε (X z) * variance z)

omit [MeasurableSpace A] in
theorem occupation_nonneg {c : ℝ} {X mask : A → ℝ} {z : A}
    (hm : 0 ≤ mask z) : 0 ≤ occupation c X mask z := by
  unfold occupation
  split_ifs <;> positivity

theorem occupation_measurable (c : ℝ) {X mask : A → ℝ}
    (hX : Measurable X) (hm : Measurable mask) :
    Measurable (occupation c X mask) :=
  hm.mul (Measurable.ite (measurableSet_eq_fun hX measurable_const)
    measurable_const measurable_const)

theorem occupation_integrable [IsFiniteMeasure ν] (c : ℝ) {X mask : A → ℝ}
    (hX : Measurable X) (hm : Measurable mask)
    (hmb : ∀ᵐ z ∂ν, mask z ∈ Icc (0 : ℝ) 1) :
    Integrable (occupation c X mask) ν := by
  apply (integrable_const (1 : ℝ)).mono' (occupation_measurable c hX hm).aestronglyMeasurable
  filter_upwards [hmb] with z hz
  simp only [Real.norm_eq_abs, occupation]
  split_ifs
  · simpa only [mul_one, abs_of_nonneg hz.1] using hz.2
  · norm_num

theorem drift_integrable [IsFiniteMeasure ν] (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X drift : A → ℝ} {B : ℝ} (hX : Measurable X) (hd : Measurable drift)
    (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B) :
    Integrable (fun z => slope c ε (X z) * drift z) ν := by
  apply (integrable_const B).mono'
    (((slope_measurable c ε).comp hX).mul hd).aestronglyMeasurable
  filter_upwards [hdb] with z hz
  simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_right (slope_abs_le_one c (X z) hε)
    (abs_nonneg (drift z))).trans (by simpa using hz)

theorem curvature_integrable [IsFiniteMeasure ν] (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X variance : A → ℝ} {Q : ℝ} (hX : Measurable X) (hq : Measurable variance)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q) :
    Integrable (fun z => curvature c ε (X z) * variance z) ν := by
  apply (integrable_const (ε⁻¹ * Q)).mono'
    (((curvature_measurable c ε).comp hX).mul hq).aestronglyMeasurable
  filter_upwards [hqb] with z hz
  simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply]
  rw [abs_of_nonneg (mul_nonneg (curvature_nonneg _ _ _) hz.1)]
  exact mul_le_mul (curvature_le_inv c (X z) hε) hz.2 hz.1 (inv_nonneg.mpr hε.le)

theorem generator_integrable [IsFiniteMeasure ν] (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X drift variance : A → ℝ} {B Q : ℝ}
    (hX : Measurable X) (hd : Measurable drift) (hq : Measurable variance)
    (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q) :
    Integrable (generator c ε X drift variance) ν :=
  (drift_integrable c hε hX hd hdb).add
    ((curvature_integrable c hε hX hq hqb).const_mul (1 / 2))

theorem terminal_integrable [IsFiniteMeasure μ] (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : Ω → ℝ} {R : ℝ} (hY : Measurable Y) (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R) :
    Integrable (fun ω => value c ε (Y ω)) μ := by
  apply (integrable_const (R + ε)).mono'
    ((value_contDiff c hε (n := 0)).continuous.measurable.comp hY).aestronglyMeasurable
  filter_upwards [hYb] with ω hω
  simp only [Real.norm_eq_abs, Function.comp_apply]
  rw [abs_of_pos (value_pos c (Y ω) hε)]
  exact (value_le_abs_add c (Y ω) hε.le).trans (add_le_add_left hω ε)

/-- The quadratic-variation term controls masked occupation pointwise.
The mask must remain here after stopping, including when `c` is a boundary. -/
theorem occupation_le_curvature {c ε x mask variance v : ℝ}
    (hε : 0 < ε) (hq : 0 ≤ variance) (hnd : v * mask ≤ variance) :
    v * (mask * if x = c then (1 : ℝ) else 0) ≤
      ε * (curvature c ε x * variance) := by
  split_ifs with hx
  · rw [hx, curvature_at_center c hε, mul_one]
    convert hnd using 1
    field_simp
  · simpa only [mul_zero] using mul_nonneg hε.le (mul_nonneg (curvature_nonneg c ε x) hq)

theorem integral_occupation_le_curvature [IsFiniteMeasure ν] (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) {X mask variance : A → ℝ} {Q v : ℝ}
    (hX : Measurable X) (hm : Measurable mask) (hq : Measurable variance)
    (hmb : ∀ᵐ z ∂ν, mask z ∈ Icc (0 : ℝ) 1)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hnd : ∀ᵐ z ∂ν, v * mask z ≤ variance z) :
    v * (∫ z, occupation c X mask z ∂ν) ≤
      ε * (∫ z, curvature c ε (X z) * variance z ∂ν) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((occupation_integrable c hX hm hmb).const_mul v)
    ((curvature_integrable c hε hX hq hqb).const_mul ε)
  filter_upwards [hqb, hnd] with z hz hn
  exact occupation_le_curvature hε hz.1 hn

variable [IsFiniteMeasure ν] [IsProbabilityMeasure μ]

/-- Integrating the explicit smooth-barrier identity bounds its curvature
term. This is a consequence of the identity, not an assumed estimate. -/
theorem curvature_expectation_le (c x₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R : ℝ}
    (hX : Measurable X) (hd : Measurable drift) (hq : Measurable variance)
    (hY : Measurable Y) (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R)
    (hIto : (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    (∫ z, curvature c ε (X z) * variance z ∂ν) ≤
      2 * (R + ε + B * ν.real univ) := by
  have hdi := drift_integrable c hε hX hd hdb
  have hqi := curvature_integrable c hε hX hq hqb
  have hupper : (∫ ω, value c ε (Y ω) ∂μ) ≤ R + ε := by
    calc
      _ ≤ ∫ _, R + ε ∂μ := integral_mono_ae (terminal_integrable c hε hY hYb)
        (integrable_const _) (by
          filter_upwards [hYb] with ω hω
          exact (value_le_abs_add c (Y ω) hε.le).trans (add_le_add_left hω ε))
      _ = R + ε := by simp
  have hlower : -(B * ν.real univ) ≤ ∫ z, slope c ε (X z) * drift z ∂ν := by
    calc
      _ = ∫ _, -B ∂ν := by simp [integral_const, smul_eq_mul]; ring
      _ ≤ _ := integral_mono_ae (integrable_const _) hdi (by
        filter_upwards [hdb] with z hz
        have hbound : |slope c ε (X z) * drift z| ≤ B := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (slope_abs_le_one c (X z) hε)
            (abs_nonneg (drift z))).trans (by simpa using hz)
        exact (abs_le.mp hbound).1)
  have hnonneg : 0 ≤ value c ε x₀ := (value_pos c x₀ hε).le
  simp only [generator] at hIto
  rw [integral_add hdi (hqi.const_mul (1 / 2)), integral_const_mul] at hIto
  linarith

/-- Explicit `O(ε)` estimate for the expected masked singleton occupation. -/
theorem occupation_expectation_le (c x₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X mask drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R v : ℝ}
    (hX : Measurable X) (hm : Measurable mask)
    (hd : Measurable drift) (hq : Measurable variance) (hY : Measurable Y)
    (hmb : ∀ᵐ z ∂ν, mask z ∈ Icc (0 : ℝ) 1)
    (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R)
    (hnd : ∀ᵐ z ∂ν, v * mask z ≤ variance z)
    (hIto : (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    v * (∫ z, occupation c X mask z ∂ν) ≤
      ε * (2 * (R + ε + B * ν.real univ)) :=
  (integral_occupation_le_curvature c hε hX hm hq hmb hqb hnd).trans
    (mul_le_mul_of_nonneg_left
      (curvature_expectation_le c x₀ hε hX hd hq hY hdb hqb hYb hIto) hε.le)

/-- A family of genuine smooth Itô expectation identities forces zero
singleton occupation, without a transition-density assumption. -/
theorem integral_occupation_eq_zero_of_barrier_identities (c x₀ : ℝ)
    {X mask drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R v : ℝ} (hv : 0 < v)
    (hX : Measurable X) (hm : Measurable mask)
    (hd : Measurable drift) (hq : Measurable variance) (hY : Measurable Y)
    (hmb : ∀ᵐ z ∂ν, mask z ∈ Icc (0 : ℝ) 1)
    (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R)
    (hnd : ∀ᵐ z ∂ν, v * mask z ≤ variance z)
    (hIto : ∀ ε : ℝ, 0 < ε → (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    (∫ z, occupation c X mask z ∂ν) = 0 := by
  have hl : Tendsto (fun ε : ℝ => ε * (2 * (R + ε + B * ν.real univ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => ε * (2 * (R + ε + B * ν.real univ))) := by
      fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hle : v * (∫ z, occupation c X mask z ∂ν) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact occupation_expectation_le c x₀ hε hX hm hd hq hY hmb hdb hqb hYb hnd (hIto ε hε)
  have hn : 0 ≤ ∫ z, occupation c X mask z ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hmb] with z hz
    exact occupation_nonneg hz.1
  nlinarith

theorem ae_avoid_singleton_of_barrier_identities (c x₀ : ℝ)
    {X mask drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R v : ℝ} (hv : 0 < v)
    (hX : Measurable X) (hm : Measurable mask)
    (hd : Measurable drift) (hq : Measurable variance) (hY : Measurable Y)
    (hmb : ∀ᵐ z ∂ν, mask z ∈ Icc (0 : ℝ) 1)
    (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R)
    (hnd : ∀ᵐ z ∂ν, v * mask z ≤ variance z)
    (hIto : ∀ ε : ℝ, 0 < ε → (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    ∀ᵐ z ∂ν, 0 < mask z → X z ≠ c := by
  have hzero := integral_occupation_eq_zero_of_barrier_identities c x₀ hv
    hX hm hd hq hY hmb hdb hqb hYb hnd hIto
  have hn : 0 ≤ᵐ[ν] occupation c X mask := by
    filter_upwards [hmb] with z hz
    exact occupation_nonneg hz.1
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn
    (occupation_integrable c hX hm hmb)).mp hzero
  filter_upwards [hae] with z hz hmpos he
  simp only [occupation, he, ite_true, mul_one, Pi.zero_apply] at hz
  exact hmpos.ne' hz

variable [IsFiniteMeasure τ]

/-- Fubini and centering convert a pathwise smooth-barrier Itô formula into
the precise expected identity consumed above. -/
theorem expected_identity_of_pathwise (c x₀ : ℝ) {ε : ℝ}
    {X drift variance : Time × Ω → ℝ} {Y M : Ω → ℝ}
    (hg : Integrable (generator c ε X drift variance) (τ.prod μ))
    (hM : Integrable M μ) (hMzero : ∫ ω, M ω ∂μ = 0)
    (hIto : ∀ᵐ ω ∂μ, value c ε (Y ω) = value c ε x₀ +
      (∫ t, generator c ε X drift variance (t, ω) ∂τ) + M ω) :
    (∫ ω, value c ε (Y ω) ∂μ) = value c ε x₀ +
      ∫ z, generator c ε X drift variance z ∂τ.prod μ := by
  have hi := hg.integral_prod_right
  have hc : Integrable (fun ω => value c ε x₀ +
      ∫ t, generator c ε X drift variance (t, ω) ∂τ) μ :=
    (integrable_const (value c ε x₀)).add hi
  rw [integral_congr_ae hIto,
    integral_add hc hM,
    integral_add (integrable_const (value c ε x₀)) hi, hMzero, add_zero]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← integral_prod_symm _ hg]

/-- Product-a.e. masked avoidance gives the actual time measure of every
sample path's masked singleton set. -/
theorem ae_path_occupation_null {X mask : Time × Ω → ℝ} {c : ℝ}
    (h : ∀ᵐ z ∂τ.prod μ, 0 < mask z → X z ≠ c) :
    ∀ᵐ ω ∂μ, τ {t | 0 < mask (t, ω) ∧ X (t, ω) = c} = 0 := by
  have hs : ∀ᵐ z ∂μ.prod τ, 0 < mask (z.2, z.1) → X (z.2, z.1) ≠ c := by
    apply ae_of_ae_map (μ := μ.prod τ)
      (p := fun z : Time × Ω => 0 < mask z → X z ≠ c) measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using h
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with ω hω
  have hn : ∀ᵐ t ∂τ, ¬(0 < mask (t, ω) ∧ X (t, ω) = c) := by
    filter_upwards [hω] with t ht
    exact fun hpair => ht hpair.1 hpair.2
  simpa only [ae_iff, not_not] using hn

/-- The usable conditional stochastic statement: for every positive
smoothing parameter supply the pathwise C² formula and its genuinely
integrable centered noise. All expectation estimates are then derived. -/
theorem ae_path_occupation_null_of_ito (c x₀ : ℝ)
    {X mask drift variance : Time × Ω → ℝ} {Y : Ω → ℝ} {B Q R v : ℝ} (hv : 0 < v)
    (hX : Measurable X) (hm : Measurable mask)
    (hd : Measurable drift) (hq : Measurable variance) (hY : Measurable Y)
    (hmb : ∀ᵐ z ∂τ.prod μ, mask z ∈ Icc (0 : ℝ) 1)
    (hdb : ∀ᵐ z ∂τ.prod μ, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂τ.prod μ, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R)
    (hnd : ∀ᵐ z ∂τ.prod μ, v * mask z ≤ variance z)
    (hIto : ∀ ε : ℝ, 0 < ε → ∃ M : Ω → ℝ,
      Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 ∧
      ∀ᵐ ω ∂μ, value c ε (Y ω) = value c ε x₀ +
        (∫ t, generator c ε X drift variance (t, ω) ∂τ) + M ω) :
    ∀ᵐ ω ∂μ, τ {t | 0 < mask (t, ω) ∧ X (t, ω) = c} = 0 := by
  apply ae_path_occupation_null
  apply ae_avoid_singleton_of_barrier_identities c x₀ hv hX hm hd hq hY hmb hdb hqb hYb hnd
  intro ε hε
  obtain ⟨M, hM, hMzero, he⟩ := hIto ε hε
  exact expected_identity_of_pathwise c x₀
    (generator_integrable c hε hX hd hq hdb hqb) hM hMzero he

omit [IsFiniteMeasure ν] in
/-- A countable, in particular finite, contact set is avoided on one common
product-a.e. event. No independence between the state and a selected label
is required for using the resulting exceptional-set statement. -/
theorem ae_avoid_countable {X mask : A → ℝ} {s : Set ℝ} (hs : s.Countable)
    (h : ∀ c ∈ s, ∀ᵐ z ∂ν, 0 < mask z → X z ≠ c) :
    ∀ᵐ z ∂ν, 0 < mask z → X z ∉ s := by
  let : Countable s := hs.to_subtype
  have ha : ∀ᵐ z ∂ν, ∀ c : s, 0 < mask z → X z ≠ c :=
    ae_all_iff.mpr fun c => h c c.property
  filter_upwards [ha] with z hz hm hx
  exact hz ⟨X z, hx⟩ hm rfl

theorem ae_path_countable_occupation_null {X mask : Time × Ω → ℝ} {s : Set ℝ}
    (hs : s.Countable)
    (h : ∀ c ∈ s, ∀ᵐ z ∂τ.prod μ, 0 < mask z → X z ≠ c) :
    ∀ᵐ ω ∂μ, τ {t | 0 < mask (t, ω) ∧ X (t, ω) ∈ s} = 0 := by
  have ha := ae_avoid_countable hs h
  have hswap : ∀ᵐ z ∂μ.prod τ, 0 < mask (z.2, z.1) → X (z.2, z.1) ∉ s := by
    apply ae_of_ae_map (μ := μ.prod τ)
      (p := fun z : Time × Ω => 0 < mask z → X z ∉ s) measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using ha
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
  have hn : ∀ᵐ t ∂τ, ¬(0 < mask (t, ω) ∧ X (t, ω) ∈ s) := by
    filter_upwards [hω] with t ht
    exact fun hpair => ht hpair.1 hpair.2
  simpa only [ae_iff, not_not] using hn

/-- Actual CIR masked diffusion supplies positive variance `2a/F` while
the stopping mask is active. No lower variance bound is imposed after stop. -/
theorem cir_masked_variance_bounds {F a b x mask : ℝ}
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (hm : mask = 0 ∨ mask = 1) :
    (mask * CIRLocalCoefficients.diffusion F x) ^ 2 ∈ Icc (0 : ℝ) (2 * b / F) ∧
    (2 * a / F) * mask ≤ (mask * CIRLocalCoefficients.diffusion F x) ^ 2 := by
  have hx0 : 0 < x := ha.trans_le hx.1
  have hsq : (CIRLocalCoefficients.diffusion F x) ^ 2 = 2 * x / F :=
    Real.sq_sqrt (by positivity)
  have hb0 : 0 < b := hx0.trans_le hx.2
  rcases hm with rfl | rfl
  · simp only [zero_mul, zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, Set.mem_Icc]
    exact ⟨⟨le_rfl, by positivity⟩, le_rfl⟩
  · simp only [one_mul, mul_one, hsq, Set.mem_Icc]
    exact ⟨⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) hF.le⟩,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (by norm_num)) hF.le⟩

omit [MeasurableSpace Ω] in
theorem stoppingMask_zero_or_one (S : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    CIRPredictable.stoppingMask S t ω = 0 ∨ CIRPredictable.stoppingMask S t ω = 1 := by
  unfold CIRPredictable.stoppingMask
  split_ifs <;> simp

end ItoPort.SingletonOccupation
