import Switching.OccupationRestriction

/-!
# Optimal faces of the actual balanced measure problem

The zero-occupation assertion is proved for optimization over the full
feasible class. Actual extension/restriction identifies the reduced-menu
face, so equality of attained measure values is equivalent to meeting
that face. Attainment of the supplied values remains explicit: no general
strong duality or stochastic policy realization is claimed here.
-/

noncomputable section
namespace Switching.OptimalOccupationFaces
open MeasureTheory Set
open OccupationRestriction

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

def values (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) : Set ℝ :=
  {g | ∃ (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ),
    BalancedOccupation.Feasible F m n ∧ OccupationGap.objective m n R cost = g}

def IsOptimal (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (R : Label → ℝ → ℝ) (cost : ℝ) : Prop :=
  BalancedOccupation.Feasible F m n ∧
    ∀ (m' : Label → Measure ℝ) (n' : OccupationGap.Edge Label → Measure ℝ),
      BalancedOccupation.Feasible F m' n' →
        OccupationGap.objective m' n' R cost ≤ OccupationGap.objective m n R cost

theorem optimizer_incident_zero {F cost : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} {R : Label → ℝ → ℝ}
    (hopt : IsOptimal F m n R cost) (hcost : 0 < cost) (k : Label) (hm : m k = 0) :
    ∀ e, e.val.1 = k ∨ e.val.2 = k → n e = 0 := by
  have : ∀ e, IsFiniteMeasure (n e) := hopt.1.switching_finite
  apply ZeroOccupationFlows.optimizer_incident_zero F m n k hm
    hopt.1.switching_positive hopt.1.balance R hcost
  intro n' hfinite hpos hbalance
  exact hopt.2 m n' ⟨hopt.1.occupation_finite, hfinite, hopt.1.mass_one,
    hopt.1.occupation_positive, hpos, hbalance⟩

theorem optimal_of_attains_greatest {F cost g : ℝ} {R : Label → ℝ → ℝ}
    (hg : IsGreatest (values F R cost) g) {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : BalancedOccupation.Feasible F m n)
    (hJ : OccupationGap.objective m n R cost = g) : IsOptimal F m n R cost := by
  refine ⟨hf, ?_⟩
  intro m' n' hf'
  rw [hJ]
  exact hg.2 ⟨m', n', hf', rfl⟩

variable {Small : Type*} [Fintype Small] [DecidableEq Small]

omit [Fintype Small] [DecidableEq Small] in
theorem optimizer_supported_of_occupation {F cost : ℝ} (ι : Small ↪ Label)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    {R : Label → ℝ → ℝ} (hopt : IsOptimal F m n R cost) (hcost : 0 < cost)
    (hm : ∀ i, i ∉ range ι → m i = 0) : Supported ι m n := by
  refine ⟨hm, ?_⟩
  intro e he
  rcases he with hs | ht
  · exact optimizer_incident_zero hopt hcost e.val.1 (hm _ hs) e (Or.inl rfl)
  · exact optimizer_incident_zero hopt hcost e.val.2 (hm _ ht) e (Or.inr rfl)

/-- This comparison uses actual zero extension and preserves the integral
objective, rather than an abstract subset identification. -/
theorem reduced_value_le_full {F cost full reduced : ℝ} (ι : Small ↪ Label)
    (R : Label → ℝ → ℝ)
    (hfull : IsGreatest (values F R cost) full)
    (hred : IsGreatest (values F (fun i => R (ι i)) cost) reduced) : reduced ≤ full := by
  obtain ⟨m, n, hf, hJ⟩ := hred.1
  apply hfull.2
  exact ⟨extendOccupation ι m, extendSwitching ι n, feasible_extend ι hf,
    (objective_extend ι m n R cost).trans hJ⟩

/-- Equality of attained measure values is exactly the presence of an
optimal full vector on the actual reduced-menu face. -/
theorem value_eq_iff_supported_optimizer {F cost full reduced : ℝ} (ι : Small ↪ Label)
    (R : Label → ℝ → ℝ)
    (hfull : IsGreatest (values F R cost) full)
    (hred : IsGreatest (values F (fun i => R (ι i)) cost) reduced) :
    reduced = full ↔ ∃ (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ),
      BalancedOccupation.Feasible F m n ∧ Supported ι m n ∧
        OccupationGap.objective m n R cost = full := by
  constructor
  · intro heq
    obtain ⟨m, n, hf, hJ⟩ := hred.1
    exact ⟨extendOccupation ι m, extendSwitching ι n, feasible_extend ι hf,
      supported_extend ι m n, (objective_extend ι m n R cost).trans (hJ.trans heq)⟩
  · rintro ⟨m, n, hf, hs, hJ⟩
    apply le_antisymm (reduced_value_le_full ι R hfull hred)
    apply hred.2
    exact ⟨restrictOccupation ι m, restrictSwitching ι n, feasible_restrict ι hf hs,
      (objective_restrict ι hs R cost).trans hJ⟩

/-- At positive cost the occupation-only face criterion suffices, because
optimality itself forces all forbidden incident flows to vanish. -/
theorem value_eq_iff_occupation_supported_optimizer {F cost full reduced : ℝ}
    (ι : Small ↪ Label) (R : Label → ℝ → ℝ) (hcost : 0 < cost)
    (hfull : IsGreatest (values F R cost) full)
    (hred : IsGreatest (values F (fun i => R (ι i)) cost) reduced) :
    reduced = full ↔ ∃ (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ),
      BalancedOccupation.Feasible F m n ∧ (∀ i, i ∉ range ι → m i = 0) ∧
        OccupationGap.objective m n R cost = full := by
  rw [value_eq_iff_supported_optimizer ι R hfull hred]
  constructor
  · rintro ⟨m, n, hf, hs, hJ⟩
    exact ⟨m, n, hf, hs.1, hJ⟩
  · rintro ⟨m, n, hf, hm, hJ⟩
    exact ⟨m, n, hf, optimizer_supported_of_occupation ι
      (optimal_of_attains_greatest hfull hf hJ) hcost hm, hJ⟩

end Switching.OptimalOccupationFaces
end
