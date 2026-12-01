import Switching.ResidualComparison

/-!
# Measurable state-dependent holding masks

A finite mask may vary with the state, as in the C1 certificate. Its actual
residual maximum is integrable whenever each label residual is integrable
and the mask's finite fibers are measurable. No residual bound is required
at a label-state pair where the candidate has zero occupation.
-/

noncomputable section
namespace Switching.HoldingMask
open MeasureTheory Set Filter
open scoped BigOperators

variable {Label State : Type*} [Fintype Label] [DecidableEq Label]
  [MeasurableSpace State]

/-- A harmless totalization used only to sum over all possible masks.
The theorems concerning actual holding masks require them nonempty. -/
def maxOrZero (S : Finset Label) (f : Label → State → ℝ) : State → ℝ :=
  if hS : S.Nonempty then S.sup' hS f else fun _ => 0

def maximum (mask : State → Finset Label) (f : Label → State → ℝ) (x : State) : ℝ :=
  maxOrZero (mask x) f x

omit [Fintype Label] [DecidableEq Label] [MeasurableSpace State] in
theorem maximum_eq (mask : State → Finset Label) (f : Label → State → ℝ)
    (x : State) (hx : (mask x).Nonempty) :
    maximum mask f x = (mask x).sup' hx (fun i => f i x) := by
  simp only [maximum, maxOrZero, dite_eq_left hx, Finset.sup'_apply]

omit [Fintype Label] [DecidableEq Label] [MeasurableSpace State] in
theorem le_maximum (mask : State → Finset Label) (f : Label → State → ℝ)
    (x : State) (i : Label) (hi : i ∈ mask x) : f i x ≤ maximum mask f x := by
  rw [maximum_eq mask f x ⟨i, hi⟩]
  exact Finset.le_sup' (fun j => f j x) hi

omit [Fintype Label] [DecidableEq Label] in
theorem maxOrZero_integrable (μ : Measure State) (S : Finset Label)
    (f : Label → State → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (maxOrZero S f) μ := by
  unfold maxOrZero
  split_ifs with hS
  · exact ResidualComparison.integrable_sup' μ S hS f (fun i _ => hf i)
  · exact integrable_zero _ _ _

omit [DecidableEq Label] [MeasurableSpace State] in
/-- Exact finite decomposition over the mask's measurable fibers. -/
theorem maximum_eq_sum (mask : State → Finset Label) (f : Label → State → ℝ) :
    maximum mask f = ∑ S : Finset Label, Set.indicator {x | mask x = S} (maxOrZero S f) := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (mask x)]
  · simp only [Set.indicator_of_mem (show x ∈ {y | mask y = mask x} from rfl), maximum]
  · intro S _ hS
    exact Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq] using Ne.symm hS) _
  · simp

omit [DecidableEq Label] in
theorem maximum_integrable (μ : Measure State) (mask : State → Finset Label)
    (f : Label → State → ℝ)
    (hmeas : ∀ S, MeasurableSet {x | mask x = S})
    (hf : ∀ i, Integrable (f i) μ) : Integrable (maximum mask f) μ := by
  rw [maximum_eq_sum]
  exact integrable_finsetSum' _ fun S _ => (maxOrZero_integrable μ S f hf).indicator (hmeas S)

/-- The finite-fiber requirement follows from measurable membership of
each label, which is often simpler to check for explicit band masks. -/
theorem fibers_measurable (mask : State → Finset Label)
    (hmeas : ∀ i, MeasurableSet {x | i ∈ mask x}) (S : Finset Label) :
    MeasurableSet {x | mask x = S} := by
  have heq : {x | mask x = S} =
      ⋂ i : Label, if i ∈ S then {x | i ∈ mask x} else {x | i ∈ mask x}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [hi, h]
    · intro h
      apply Finset.ext
      intro i
      have hi := h i
      by_cases his : i ∈ S <;> simpa [his] using hi
  rw [heq]
  exact MeasurableSet.iInter fun i => by
    split_ifs
    · exact hmeas i
    · exact (hmeas i).compl

variable {F : ℝ} {N : ℕ}

/-- The actual normalized measure value satisfies the C1 residual bound
for state-dependent finite holding masks and compact C2 nominal biases. -/
theorem compact_value_sub_gain_le (hF : 1 < F) (q : BalancedPremium.Policy F N)
    (leverage fee : Fin (N + 1) → ℝ) (cost premium g : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (mask : ℝ → Finset (Fin (N + 1)))
    (_hne : ∀ x, (mask x).Nonempty)
    (hmeas : ∀ i, MeasurableSet {x | i ∈ mask x})
    (hsupport : ∀ i, ∀ᵐ x ∂BalancedPremium.occupation q i, i ∈ mask x)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ x, 0 < x →
      (φ e.val.2) x - (φ e.val.1) x ≤ cost) :
    let e := ResidualComparison.compactResidual leverage fee premium g F φ
    let lower := Finset.univ.inf' Finset.univ_nonempty e
    0 ≤ BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ∧
    BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ≤
      (∫ x, maximum mask e x - lower x ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost := by
  dsimp only
  apply ResidualComparison.compact_value_sub_gain_le hF q leverage fee cost premium g φ _ _
    (ResidualComparison.integrable_inf' _ _ _ _ (fun i _ =>
      ResidualComparison.compactResidual_integrable hF leverage fee premium g φ i))
    (maximum_integrable _ mask _ (fibers_measurable mask hmeas)
      (ResidualComparison.compactResidual_integrable hF leverage fee premium g φ))
    _ _ hstrip
  · intro i
    exact Eventually.of_forall fun x => by
      rw [Finset.inf'_apply]
      exact Finset.inf'_le (fun j =>
        ResidualComparison.compactResidual leverage fee premium g F φ j x) (Finset.mem_univ i)
  · intro i
    exact (hsupport i).mono fun x hx => le_maximum mask _ x i hx

end Switching.HoldingMask
end
