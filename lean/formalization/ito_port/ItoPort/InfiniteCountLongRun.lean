import ItoPort.ExtendedPayoff
import ItoPort.SwitchingCount
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Infinite expected switch count and the long-run expected payoff

A measurable finite-valued count may have infinite expectation. If the count
is nondecreasing in the horizon almost surely, infinite expectation at one
finite horizon persists at every later horizon. With integrable accumulated
running rewards and strictly positive switching cost, `ExtendedPayoff` then
gives minus infinity for the actual one-sided extended expectation of net
reward. Its normalized long-run liminf is minus infinity as well.

The expectation is explicitly extended-real: the totalized real Bochner
integral must not be used to represent this branch. Running-reward
integrability and the count assumptions remain explicit. The final theorems
use `SwitchingCount.count`, which counts the actual sequence indices `n ≥ 1`
whose switching times are at most the horizon. Almost-sure nonaccumulation
supplies monotonicity on the common good event; no property is silently
asserted on exceptional paths. No CIR solution, reward formula, or stochastic
verification theorem is asserted.
-/

noncomputable section

namespace ItoPort.InfiniteCountLongRun

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Actual lower expectation of a finite-valued horizon-dependent count. -/
def expectedCount (μ : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (T : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (N T ω : ℝ≥0∞) ∂μ

/-- Almost-sure pathwise monotonicity is sufficient; exceptional paths need not
have monotone counts. -/
theorem expectedCount_mono {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω)) :
    Monotone (expectedCount μ N) := by
  intro S T hST
  apply lintegral_mono_ae
  filter_upwards [hmono] with ω hω
  exact_mod_cast hω hST

/-- An infinite expected count at one finite horizon persists later. -/
theorem expectedCount_eq_top_of_le {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω)) {S T : ℝ≥0}
    (hST : S ≤ T) (hS : expectedCount μ N S = ∞) :
    expectedCount μ N T = ∞ := by
  apply top_le_iff.mp
  rw [← hS]
  exact expectedCount_mono hmono hST

/-- The actual one-sided extended expectation of running reward minus switching
cost, with its measurability and positive-part-integrability domain certified. -/
def expectedGain (μ : Measure Ω) (c : ℝ) (hc : 0 ≤ c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) (T : ℝ≥0) : EReal :=
  ExtendedPayoff.expectation μ (ExtendedPayoff.payoff c (R T) (N T))
    (ExtendedPayoff.payoff_aestronglyMeasurable (hR T) (hN T) c)
    (ExtendedPayoff.positivePart_integrable (hR T) (hN T) hc)

/-- Expected net reward per unit time. The value assigned at zero is irrelevant
to all subsequent at-top conclusions. -/
def averageGain (μ : Measure Ω) (c : ℝ) (hc : 0 ≤ c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) (T : ℝ≥0) : EReal :=
  expectedGain μ c hc N hN R hR T / ((T : ℝ) : EReal)

/-- The negative-infinite payoff is deduced from the actual formula, rather
than supplied as an input. -/
theorem expectedGain_eq_bot_of_infinite_count {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {T : ℝ≥0}
    (hT : expectedCount μ N T = ∞) :
    expectedGain μ c hc.le N hN R hR T = ⊥ :=
  ExtendedPayoff.expectation_payoff_eq_bot (hR T) (hN T) hc hT

/-- Every horizon beyond the first infinite expected count has minus-infinite
one-sided expected net reward. -/
theorem expectedGain_eq_bot_of_le {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S T : ℝ≥0}
    (hST : S ≤ T) (hS : expectedCount μ N S = ∞) :
    expectedGain μ c hc.le N hN R hR T = ⊥ :=
  expectedGain_eq_bot_of_infinite_count hc N hN R hR
    (expectedCount_eq_top_of_le hmono hST hS)

/-- The actual payoff is eventually minus infinity. -/
theorem expectedGain_eventually_eq_bot {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : expectedCount μ N S = ∞) :
    (fun T => expectedGain μ c hc.le N hN R hR T) =ᶠ[atTop] fun _ => ⊥ := by
  filter_upwards [eventually_ge_atTop S] with T hST
  exact expectedGain_eq_bot_of_le hc N hN hmono R hR hST hS

/-- Normalization by each positive finite horizon preserves minus infinity. -/
theorem averageGain_eventually_eq_bot {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : expectedCount μ N S = ∞) :
    (fun T => averageGain μ c hc.le N hN R hR T) =ᶠ[atTop] fun _ => ⊥ := by
  filter_upwards [expectedGain_eventually_eq_bot hc N hN hmono R hR hS,
    eventually_gt_atTop (0 : ℝ≥0)] with T hgain hT
  rw [averageGain, hgain]
  exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hT) (EReal.coe_ne_top _)

/-- In fact the actual normalized expected gain converges to minus infinity. -/
theorem averageGain_tendsto_bot {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : expectedCount μ N S = ∞) :
    Tendsto (averageGain μ c hc.le N hN R hR) atTop (𝓝 ⊥) :=
  tendsto_const_nhds.congr' (averageGain_eventually_eq_bot hc N hN hmono R hR hS).symm

/-- The infinite-expected-count branch has long-run expected objective minus
infinity, using extended expectation before taking the time liminf. -/
theorem liminf_averageGain_eq_bot {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : expectedCount μ N S = ∞) :
    liminf (averageGain μ c hc.le N hN R hR) atTop = ⊥ :=
  (averageGain_tendsto_bot hc N hN hmono R hR hS).liminf_eq

/-- The same conclusion with the real horizon used by the paper. Counts and
running rewards are evaluated at its nonnegative part; this agrees with the
original horizon for every positive real time. -/
theorem liminf_real_averageGain_eq_bot {c : ℝ} (hc : 0 < c)
    (N : ℝ≥0 → Ω → ℕ) (hN : ∀ T, Measurable (N T))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun T => N T ω))
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : expectedCount μ N S = ∞) :
    liminf (fun T : ℝ =>
      expectedGain μ c hc.le N hN R hR T.toNNReal / (T : EReal)) atTop = ⊥ := by
  have he : (fun T : ℝ =>
      expectedGain μ c hc.le N hN R hR T.toNNReal / (T : EReal))
      =ᶠ[atTop] fun _ => ⊥ := by
    filter_upwards [tendsto_real_toNNReal_atTop.eventually
      (expectedGain_eventually_eq_bot hc N hN hmono R hR hS),
      eventually_gt_atTop (0 : ℝ)] with T hgain hT
    rw [hgain]
    exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hT) (EReal.coe_ne_top T)
  exact (tendsto_const_nhds.congr' he.symm).liminf_eq

section ActualSwitchingTimes

variable (τ : ℕ → Ω → WithTop ℝ≥0)
  (hτ : ∀ n, 1 ≤ n → Measurable (τ n))

/-- The expected net reward uses the actual switch count from the time sequence;
index zero is excluded exactly as in `SwitchingCount.count`. -/
def switchingExpectedGain (μ : Measure Ω) (c : ℝ) (hc : 0 ≤ c)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) (T : ℝ≥0) : EReal :=
  expectedGain μ c hc (SwitchingCount.count τ)
    (fun T => SwitchingCount.measurable_count (τ := τ) (T := T) hτ) R hR T

/-- The actual normalized expected gain of the given switching-time sequence. -/
def switchingAverageGain (μ : Measure Ω) (c : ℝ) (hc : 0 ≤ c)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) (T : ℝ≥0) : EReal :=
  switchingExpectedGain τ hτ μ c hc R hR T / ((T : ℝ) : EReal)

/-- Almost-sure nonaccumulation supplies the common-event monotonicity required
for infinite expected count to persist at all later horizons. -/
theorem switching_expectedCount_eq_top_of_le
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) {S T : ℝ≥0}
    (hST : S ≤ T)
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    (∫⁻ ω, (SwitchingCount.count τ T ω : ℝ≥0∞) ∂μ) = ∞ := by
  apply expectedCount_eq_top_of_le
    (hnoacc.mono fun ω hω => SwitchingCount.count_monotone (τ := τ) (ω := ω) hω) hST
  exact hS

/-- The actual switch sequence has minus-infinite expected payoff at every
horizon beyond one with infinite expected count. -/
theorem switchingExpectedGain_eq_bot_of_le {c : ℝ} (hc : 0 < c)
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S T : ℝ≥0}
    (hST : S ≤ T)
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    switchingExpectedGain τ hτ μ c hc.le R hR T = ⊥ := by
  apply expectedGain_eq_bot_of_infinite_count hc
  exact switching_expectedCount_eq_top_of_le τ hnoacc hST hS

/-- Eventual minus infinity for the actual normalized expected payoff. -/
theorem switchingAverageGain_eventually_eq_bot {c : ℝ} (hc : 0 < c)
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    (switchingAverageGain τ hτ μ c hc.le R hR) =ᶠ[atTop] fun _ => ⊥ := by
  exact averageGain_eventually_eq_bot hc (SwitchingCount.count τ)
    (fun T => SwitchingCount.measurable_count (τ := τ) (T := T) hτ)
    (hnoacc.mono fun ω hω => SwitchingCount.count_monotone (τ := τ) (ω := ω) hω)
    R hR hS

/-- An actual sequence with an infinite expected switch count has normalized
extended expected gain tending to minus infinity. -/
theorem switchingAverageGain_tendsto_bot {c : ℝ} (hc : 0 < c)
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    Tendsto (switchingAverageGain τ hτ μ c hc.le R hR) atTop (𝓝 ⊥) :=
  tendsto_const_nhds.congr'
    (switchingAverageGain_eventually_eq_bot τ hτ hc hnoacc R hR hS).symm

/-- Long-run liminf for the actual count, with no minus-infinite payoff premise. -/
theorem liminf_switchingAverageGain_eq_bot {c : ℝ} (hc : 0 < c)
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    liminf (switchingAverageGain τ hτ μ c hc.le R hR) atTop = ⊥ :=
  (switchingAverageGain_tendsto_bot τ hτ hc hnoacc R hR hS).liminf_eq

/-- The real-horizon version matches the paper's order of extended expectation,
division by time, and then liminf. -/
theorem liminf_real_switchingAverageGain_eq_bot {c : ℝ} (hc : 0 < c)
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    liminf (fun T : ℝ =>
      switchingExpectedGain τ hτ μ c hc.le R hR T.toNNReal / (T : EReal)) atTop = ⊥ := by
  exact liminf_real_averageGain_eq_bot hc (SwitchingCount.count τ)
    (fun T => SwitchingCount.measurable_count (τ := τ) (T := T) hτ)
    (hnoacc.mono fun ω hω => SwitchingCount.count_monotone (τ := τ) (ω := ω) hω)
    R hR hS

/-- The manuscript's per-horizon almost-sure finiteness is enough: the common
nonaccumulation event is obtained from the actual count construction. -/
theorem liminf_real_switchingAverageGain_eq_bot_of_ae_finite_indices
    {c : ℝ} (hc : 0 < c)
    (hfinite : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, (SwitchingCount.indices τ T ω).Finite)
    (R : ℝ≥0 → Ω → ℝ) (hR : ∀ T, Integrable (R T) μ) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    liminf (fun T : ℝ =>
      switchingExpectedGain τ hτ μ c hc.le R hR T.toNNReal / (T : EReal)) atTop = ⊥ :=
  liminf_real_switchingAverageGain_eq_bot τ hτ hc
    (SwitchingCount.ae_noAccumulation_of_ae_finite_indices τ hfinite) R hR hS

end ActualSwitchingTimes

end ItoPort.InfiniteCountLongRun
