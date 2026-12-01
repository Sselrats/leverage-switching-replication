import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive rational approximation and conditional selection

These generic lemmas support the actual CIR Markov proof. A concrete positive
rational grid approximates every positive state. Conditional expectations of
a countably selected family are derived on the actual measurable selection
atoms, and bounded limits pass through genuine L¹ conditional expectation.
No CIR or Markov conclusion is assumed or asserted in this intermediate file.
-/
noncomputable section
namespace ItoPort.CIRMarkovApproximation
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

abbrev State := {x : ℝ // 0 < x}

def index (n : ℕ) (x : State) : ℕ := Nat.floor (((n : ℝ) + 1) * x.val)

def point (n k : ℕ) : State := ⟨((k : ℝ) + 1) / ((n : ℝ) + 1), by positivity⟩

def approx (n : ℕ) (x : State) : State := point n (index n x)

theorem index_measurable (n : ℕ) : Measurable (index n) :=
  (measurable_const.mul measurable_subtype_coe).nat_floor

theorem approx_measurable (n : ℕ) : Measurable (approx n) :=
  (measurable_of_countable (point n)).comp (index_measurable n)

theorem approx_error (n : ℕ) (x : State) :
    0 ≤ (approx n x).val - x.val ∧
      (approx n x).val - x.val ≤ 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hlo := Nat.lt_floor_add_one (((n : ℝ) + 1) * x.val)
  have hhi := Nat.floor_le (mul_nonneg hn.le x.property.le)
  dsimp only [approx, point, index]
  change 0 ≤ ((Nat.floor (((n : ℝ) + 1) * x.val) : ℝ) + 1) /
      ((n : ℝ) + 1) - x.val ∧ _
  constructor
  · have h := (le_div_iff₀ hn).mpr (by nlinarith [hlo] :
      x.val * ((n : ℝ) + 1) ≤ (Nat.floor (((n : ℝ) + 1) * x.val) : ℝ) + 1)
    linarith
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hn).2
    field_simp
    nlinarith [hhi]

theorem approx_tendsto (x : State) : Tendsto (fun n => approx n x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have he : Tendsto (fun n => (approx n x).val - x.val) atTop (𝓝 0) :=
    squeeze_zero (fun n => (approx_error n x).1) (fun n => (approx_error n x).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_add_cancel, zero_add] using he.add_const x.val

section Conditional
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {m : MeasurableSpace Ω} (hm : m ≤ mΩ)

omit [IsFiniteMeasure μ] in
/-- A countable measurable selection has the selected conditional mean.
This follows from indicator locality on each selection atom. -/
theorem condExp_select {I : Ω → ℕ} (hI : Measurable[m] I)
    {f : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hfi : ∀ k, Integrable (f k) μ)
    (hsel : Integrable (fun ω => f (I ω) ω) μ)
    (hc : ∀ k, μ[f k | m] =ᵐ[μ] fun _ => c k) :
    μ[fun ω => f (I ω) ω | m] =ᵐ[μ] fun ω => c (I ω) := by
  have ha (k : ℕ) :
      ∀ᵐ ω ∂μ, I ω = k → μ[fun ω => f (I ω) ω | m] ω = c k := by
    have hset : MeasurableSet[m] {ω | I ω = k} := hI (measurableSet_singleton k)
    have he : ({ω | I ω = k}).indicator (fun ω => f (I ω) ω) =
        ({ω | I ω = k}).indicator (f k) := by
      funext ω
      by_cases h : I ω = k
      · simp only [Set.indicator, mem_ofPred_eq, h, ↓reduceIte]
      · simp only [Set.indicator, mem_ofPred_eq, h, ↓reduceIte]
    have hce := condExp_congr_ae (μ := μ) (m := m) (EventuallyEq.of_eq he)
    filter_upwards [condExp_indicator hsel hset, condExp_indicator (hfi k) hset,
      hce, hc k] with ω hs hf hh hk hω
    have hs' : μ[({ω | I ω = k}).indicator (fun ω => f (I ω) ω) | m] ω =
        μ[fun ω => f (I ω) ω | m] ω := by simpa only [Set.indicator, mem_ofPred_eq, hω, ↓reduceIte] using hs
    have hf' : μ[({ω | I ω = k}).indicator (f k) | m] ω = μ[f k | m] ω := by
      simpa only [Set.indicator, mem_ofPred_eq, hω, ↓reduceIte] using hf
    exact hs'.symm.trans (hh.trans (hf'.trans hk))
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  exact hω (I ω) rfl

include hm in
/-- Bounded approximation passes through the actual L¹ conditional
expectation. Pointwise convergence of the displayed conditional means then
identifies the limit, without postulating a conditional-expectation identity. -/
theorem condExp_eq_of_bounded_limits {f : ℕ → Ω → ℝ} {g : ℕ → Ω → ℝ}
    {Y Z : Ω → ℝ} {K : ℝ}
    (hf : ∀ n, AEStronglyMeasurable[mΩ] (f n) μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ K)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (Y ω)))
    (hce : ∀ n, μ[f n | m] =ᵐ[μ] g n)
    (hglim : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (Z ω))) :
    μ[Y | m] =ᵐ[μ] Z := by
  let : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hL := tendsto_condExpL1_of_dominated_convergence hm (fun _ => K) hf
    (integrable_const K) hbound hlim
  have he (n : ℕ) : ⇑(condExpL1 hm μ (f n)) =ᵐ[μ] g n :=
    (condExp_ae_eq_condExpL1 hm _).symm.trans (hce n)
  have ha : ∀ᵐ ω ∂μ, Tendsto (fun n => condExpL1 hm μ (f n) ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_all_iff.mpr he, hglim] with ω he hl
    exact hl.congr (fun n => (he n).symm)
  have hu := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hL)
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (condExpL1 hm μ (f n))) ha)
  exact (condExp_ae_eq_condExpL1 hm _).trans hu
end Conditional

end ItoPort.CIRMarkovApproximation
