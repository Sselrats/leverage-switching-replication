import BrownianMotion.StochasticIntegral.ApproxSeq

/-!
# Finite dyadic approximation of bounded stopping times

The existing `nnrealApproxSeq` rounds a stopping time upwards on a countable dyadic
grid. Capping at a deterministic horizon gives an antitone stopping-time sequence
whose range lies in an explicitly constructed finite grid inside `[0,T]`.
Convergence and all bounds are pointwise. No right-continuity, completeness,
probability measure, or positive-horizon assumption is required.
-/

noncomputable section

namespace ItoPort.StoppingApproximation

open MeasureTheory Filter Set Topology
open scoped NNReal

variable {Ω : Type*}

/-- A finite cap of a possibly infinite random time, suitable for the finite grids below. -/
def cap (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (τ ω) (T : WithTop ℝ≥0)).untopA

theorem coe_cap (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (cap T τ ω : WithTop ℝ≥0) = min (τ ω) (T : WithTop ℝ≥0) := by
  have hne : min (τ ω) (T : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  rw [cap, WithTop.untopA_eq_untop hne, WithTop.coe_untop]

theorem cap_le (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : cap T τ ω ≤ T := by
  apply WithTop.coe_le_coe.mp
  rw [coe_cap]
  exact min_le_right _ _

theorem cap_isStoppingTime {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (fun ω => (cap T τ ω : WithTop ℝ≥0)) := by
  simpa only [coe_cap] using hτ.min_const T

theorem cap_of_top (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) {ω : Ω} (hτ : τ ω = ⊤) :
    cap T τ ω = T := by
  apply WithTop.coe_injective
  rw [coe_cap, hτ, min_eq_right le_top]

theorem cap_of_coe (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) {ω : Ω} {s : ℝ≥0}
    (hτ : τ ω = (s : WithTop ℝ≥0)) : cap T τ ω = min s T := by
  apply WithTop.coe_injective
  rw [coe_cap, hτ, WithTop.coe_min]

@[simp] theorem cap_zero (τ : Ω → WithTop ℝ≥0) (ω : Ω) : cap 0 τ ω = 0 :=
  le_antisymm (cap_le 0 τ ω) bot_le

/-- The real-valued part of the existing extended-nonnegative dyadic approximation. -/
def roundUp (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

theorem coe_roundUp (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    (roundUp n (τ ω) : WithTop ℝ≥0) =
      nnrealApproxSeq (fun ω => (τ ω : WithTop ℝ≥0)) n ω := by
  simp only [roundUp, nnrealApproxSeq, WithTop.map_coe]

theorem le_roundUp (n : ℕ) (t : ℝ≥0) : t ≤ roundUp n t := by
  have h := nnrealApproxSeq_le (fun _ : Unit => (t : WithTop ℝ≥0)) n ()
  simpa only [nnrealApproxSeq, WithTop.map_coe, WithTop.coe_le_coe, roundUp] using h

theorem roundUp_antitone (t : ℝ≥0) : Antitone (fun n => roundUp n t) := by
  intro m n hmn
  have h := nnrealApproxSeq_antitone (fun _ : Unit => (t : WithTop ℝ≥0)) hmn ()
  simpa only [nnrealApproxSeq, WithTop.map_coe, WithTop.coe_le_coe, roundUp] using h

theorem roundUp_tendsto (t : ℝ≥0) :
    Tendsto (fun n => roundUp n t) atTop (𝓝 t) := by
  apply WithTop.isEmbedding_coe.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, roundUp, nnrealApproxSeq, WithTop.map_coe] using
    nnrealApproxSeq_tendsto (fun _ : Unit => (t : WithTop ℝ≥0)) ()

/-- Capped upper approximation; this definition also applies when `T=0`. -/
def approx (T : ℝ≥0) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  min (roundUp n (τ ω)) T

/-- A concrete finite set of capped dyadic values. -/
def grid (T : ℝ≥0) (n : ℕ) : Finset ℝ≥0 := by
  classical
  exact (Finset.range (⌈T * (2 : ℝ≥0) ^ n⌉₊ + 1)).image
    (fun k : ℕ => min ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) T)

theorem grid_mem_Icc (T : ℝ≥0) (n : ℕ) {t : ℝ≥0} (ht : t ∈ grid T n) :
    t ∈ Icc 0 T := by
  classical
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨bot_le, min_le_right _ _⟩

theorem approx_mem_grid (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (n : ℕ) (ω : Ω) : approx T τ n ω ∈ grid T n := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨⌈τ ω * (2 : ℝ≥0) ^ n⌉₊, ?_, rfl⟩
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (hτT ω) (by positivity)))

/-- Finiteness is derived from the bounded dyadic numerator, not assumed. -/
theorem finite_range (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (n : ℕ) :
    (range (approx T τ n)).Finite := by
  apply (grid T n).finite_toSet.subset
  rintro _ ⟨ω, rfl⟩
  exact approx_mem_grid T τ hτT n ω

theorem le_approx (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (n : ℕ) (ω : Ω) : τ ω ≤ approx T τ n ω :=
  le_min (le_roundUp n (τ ω)) (hτT ω)

theorem approx_le (T : ℝ≥0) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    approx T τ n ω ≤ T := min_le_right _ _

theorem approx_antitone (T : ℝ≥0) (τ : Ω → ℝ≥0) : Antitone (approx T τ) := by
  intro m n hmn ω
  exact min_le_min_right T (roundUp_antitone (τ ω) hmn)

theorem approx_tendsto (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (ω : Ω) :
    Tendsto (fun n => approx T τ n ω) atTop (𝓝 (τ ω)) := by
  simpa only [approx, min_eq_left (hτT ω)] using
    (roundUp_tendsto (τ ω)).min (tendsto_const_nhds (x := T))

@[simp] theorem approx_zero_horizon (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    approx 0 τ n ω = 0 := min_eq_right bot_le

/-- On an arbitrary filtration, the capped upper approximants remain stopping times. -/
theorem approx_isStoppingTime {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime 𝓕 (fun ω => (approx T τ n ω : WithTop ℝ≥0)) := by
  have h := (nnrealApproxSeq_isStoppingTime 𝓕 hτ n).min_const T
  simpa only [approx, roundUp, nnrealApproxSeq, WithTop.map_coe, WithTop.coe_min] using h

/-- Continuity only on the original closed horizon suffices for stopped evaluation. -/
theorem stoppedEvaluation_tendsto_of_continuousOn {E : Type*} [TopologicalSpace E]
    (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (X : ℝ≥0 → Ω → E) (hX : ∀ ω, ContinuousOn (fun t => X t ω) (Icc 0 T)) (ω : Ω) :
    Tendsto (fun n => X (approx T τ n ω) ω) atTop (𝓝 (X (τ ω) ω)) := by
  have ht : Tendsto (fun n => approx T τ n ω) atTop (𝓝[Icc 0 T] (τ ω)) :=
    tendsto_nhdsWithin_iff.mpr ⟨approx_tendsto T τ hτT ω,
      Eventually.of_forall fun n => ⟨bot_le, approx_le T τ n ω⟩⟩
  exact (show Tendsto (fun t => X t ω) (𝓝[Icc 0 T] (τ ω)) (𝓝 (X (τ ω) ω)) from
    hX ω (τ ω) ⟨bot_le, hτT ω⟩).comp ht

/-- Continuous paths evaluated at the finite-valued approximants converge pointwise. -/
theorem stoppedEvaluation_tendsto {E : Type*} [TopologicalSpace E]
    (T : ℝ≥0) (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (X : ℝ≥0 → Ω → E) (hX : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    Tendsto (fun n => X (approx T τ n ω) ω) atTop (𝓝 (X (τ ω) ω)) :=
  stoppedEvaluation_tendsto_of_continuousOn T τ hτT X (fun ω => (hX ω).continuousOn) ω

/-- The complete finite-grid approximation package requires no measure assumptions. -/
theorem exists_finite_approximation {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) :
    ∃ τn : ℕ → Ω → ℝ≥0, ∃ K : ℕ → Finset ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 (fun ω => (τn n ω : WithTop ℝ≥0))) ∧
      (∀ n ω, τn n ω ∈ K n) ∧
      (∀ n t, t ∈ K n → t ∈ Icc 0 T) ∧
      (∀ n ω, τ ω ≤ τn n ω ∧ τn n ω ≤ T) ∧
      Antitone τn ∧
      ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω)) :=
  ⟨approx T τ, grid T, approx_isStoppingTime 𝓕 T hτ,
    approx_mem_grid T τ hτT, fun n _ ht => grid_mem_Icc T n ht,
    fun n ω => ⟨le_approx T τ hτT n ω, approx_le T τ n ω⟩,
    approx_antitone T τ, approx_tendsto T τ hτT⟩

end ItoPort.StoppingApproximation
