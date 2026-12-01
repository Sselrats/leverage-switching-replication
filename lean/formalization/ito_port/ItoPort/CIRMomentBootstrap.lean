import ItoPort.CIRLocalization
import ItoPort.CIRIntegrandL2
import ItoPort.CIRPredictable

/-!
# First moments from localization and Fatou

Uniform first-moment bounds on the actual compactly stopped states imply
integrability and the same bound for the unstopped state. The proof uses
Fatou before taking the real integral; it does not assume integrability of
the limit or use the exact CIR mean formula to justify that formula.

The localization and stopped first-moment estimates remain inputs. The
state equation and stopped Itô identity are separate proof obligations.
-/

noncomputable section

namespace ItoPort.CIRMomentBootstrap

open MeasureTheory Filter Set CIRLocalization CIRExitTimes
open scoped Topology NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Fatou gives genuine integrability of the limit, as well as its moment bound. -/
theorem integrable_and_mean_le_of_nonneg_limit {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} {C : ℝ}
    (hYi : ∀ n, Integrable (Y n) μ)
    (hYn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Y n ω)
    (hYm : ∀ n, (∫ ω, Y n ω ∂μ) ≤ C)
    (hXn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hYn 0)).trans (hYm 0)
  have hfatou : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≤
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω) ∂μ) atTop := by
    have he : (∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω)) atTop ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hconv] with ω hω
      exact (ENNReal.tendsto_ofReal hω).liminf_eq
    rw [← he]
    exact lintegral_liminf_le' (fun n => (hYi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hb : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal C := by
    apply hfatou.trans
    have hm : ∀ n, (∫⁻ ω, ENNReal.ofReal (Y n ω) ∂μ) ≤ ENNReal.ofReal C := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hYi n) (hYn n)]
      exact ENNReal.ofReal_le_ofReal (hYm n)
    simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hm)
  have hi : Integrable X μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _
      (fun n => (hYi n).aestronglyMeasurable) hconv, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hXn]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hXn] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb

theorem lower_antitone (x : ℝ) : Antitone (lower x) := by
  intro m n hmn
  apply Real.exp_le_exp.mpr
  have hn : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  linarith

theorem upper_monotone (x : ℝ) : Monotone (upper x) := by
  intro m n hmn
  dsimp [upper]
  have hn : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  linarith

theorem exitTime_monotone (x : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun n => exitTime (lower x n) (upper x n) X ω) := by
  intro m n hmn
  exact exitTime_mono (lower_antitone x hmn) (upper_monotone x hmn) ω

/-- Unbounded nested localization times make the stopped state eventually
equal to the original state at every fixed horizon. -/
theorem stoppedState_eventually_eq {x : ℝ} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hloc : ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) <
      exitTime (lower x n) (upper x n) X ω) (T : ℝ≥0) :
    ∀ᶠ n in atTop, stoppedState (lower x n) (upper x n) X T ω = X T ω := by
  obtain ⟨n, hn⟩ := hloc T
  filter_upwards [eventually_ge_atTop n] with m hm
  have hle := hn.le.trans (exitTime_monotone x X ω hm)
  simp only [stoppedState, stoppedProcess, min_eq_left hle, WithTop.untopA,
    WithTop.untopD_coe]

variable [IsProbabilityMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

theorem stoppedState_integrable {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (stoppedState a b X T) μ := by
  have hs := (stoppedState_stronglyAdapted a b hX hcont T).mono (𝓕.le T)
  apply (integrable_const b).mono' hs.aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  have hi := stoppedState_mem_Icc hcont (hinit ω) T
  rw [Real.norm_eq_abs, abs_of_pos (ha.trans_le hi.1)]
  exact hi.2

/-- This is the noncircular passage from compact stopped moments to a true
unstopped first moment. In a CIR application one first proves `C = x + T`. -/
theorem integrable_and_mean_le_of_stopped {x C : ℝ} (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x)
    (hloc : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) <
      exitTime (lower x n) (upper x n) X ω) (T : ℝ≥0)
    (hbound : ∀ n, (∫ ω, stoppedState (lower x n) (upper x n) X T ω ∂μ) ≤ C) :
    Integrable (X T) μ ∧ (∫ ω, X T ω ∂μ) ≤ C := by
  have hi : ∀ n ω, X 0 ω ∈ Icc (lower x n) (upper x n) := by
    intro n ω
    rw [hinit ω]
    exact ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  apply integrable_and_mean_le_of_nonneg_limit
    (Y := fun n => stoppedState (lower x n) (upper x n) X T)
  · intro n
    exact stoppedState_integrable (lower_pos x n) hX hcont (hi n) T
  · intro n
    exact Eventually.of_forall fun ω => (stoppedState_pos (lower_pos x n) hcont (hi n ω) T).le
  · exact hbound
  · filter_upwards [hloc] with ω hω
    obtain ⟨n, hn⟩ := hω T
    exact ((lower_pos x n).trans (inside_before_exit hn).1).le
  · filter_upwards [hloc] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [stoppedState_eventually_eq hω T] with n hn
    exact hn.symm

/-- Coarse stopped estimates suffice for the spacetime integrability later
used in Fubini and in the true CIR noise's L² estimate. -/
theorem source_integrable_of_stopped_bounds {x : ℝ} (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x)
    (hloc : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) <
      exitTime (lower x n) (upper x n) X ω) (T : ℝ≥0)
    (hbound : ∀ t ∈ Ioc 0 T, ∀ n,
      (∫ ω, stoppedState (lower x n) (upper x n) X t ω ∂μ) ≤ x + t) :
    Integrable (Function.uncurry X) (CIRIntegrandL2.source μ T) := by
  have hj := (CIRPredictable.stronglyMeasurable_uncurry
    (CIRPredictable.state_stronglyPredictable hX hcont)).measurable
  apply CIRIntegrandL2.integrable_source_of_integral_bound_ae hj (C := x + T)
  · intro t _
    filter_upwards [hloc] with ω hω
    obtain ⟨n, hn⟩ := hω t
    exact ((lower_pos x n).trans (inside_before_exit hn).1).le
  · intro t ht
    exact (integrable_and_mean_le_of_stopped hx hX hcont hinit hloc t (hbound t ht)).1
  · intro t ht
    apply (integrable_and_mean_le_of_stopped hx hX hcont hinit hloc t (hbound t ht)).2.trans
    have htt : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht.2
    linarith

end ItoPort.CIRMomentBootstrap
