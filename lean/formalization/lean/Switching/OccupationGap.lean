import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measure-level occupation gap and complementary slackness

This file formalizes the deterministic integral calculation in v5.5
Proposition `prop:occupation` (a) and the complementary-slackness
part of (b), with an abstract face criterion relevant to (c).

Occupation and switching measures are finite. Running rewards and the
supplied generator values are integrable. Crucially, only the bias
*differences* are required to be integrable against switching measures;
individual bias integrability or a first moment of switching locations is
never assumed. A helper derives difference integrability from boundedness.

The summed balance identity is an explicit input. Deriving it from the
compact-test balance equations by cutoffs, identifying the stationary
marginal, identifying the supplied generator values with CIR generators,
attainment/strong duality, and removal of flows through unused labels are
not proved here. The final face criterion is an abstract attained-subset
optimization statement, not a construction of reduced-menu flows.
-/

namespace Switching.OccupationGap

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- A directed off-diagonal edge; self-switches are excluded by its type. -/
abbrev Edge (Label : Type*) := {p : Label × Label // p.1 ≠ p.2}

def biasDifference {Label State : Type*} (h : Label → State → ℝ)
    (e : Edge Label) (x : State) : ℝ := h e.val.2 x - h e.val.1 x

def runningResidual {Label State : Type*} (R A : Label → State → ℝ)
    (g : ℝ) (i : Label) (x : State) : ℝ := g - R i x - A i x

/-- Written as `cost - (h_target - h_source)` to retain the integrable
difference throughout the proof. -/
def switchingSlack {Label State : Type*} (h : Label → State → ℝ)
    (cost : ℝ) (e : Edge Label) (x : State) : ℝ := cost - biasDifference h e x

variable {Label State : Type*} [Fintype Label] [DecidableEq Label] [MeasurableSpace State]

def objective (m : Label → Measure State) (n : Edge Label → Measure State)
    (R : Label → State → ℝ) (cost : ℝ) : ℝ :=
  (∑ i, ∫ x, R i x ∂m i) - cost * ∑ e, (n e).real univ

def runningGap (m : Label → Measure State) (R A : Label → State → ℝ) (g : ℝ) : ℝ :=
  ∑ i, ∫ x, runningResidual R A g i x ∂m i

def switchingGap (n : Edge Label → Measure State) (h : Label → State → ℝ)
    (cost : ℝ) : ℝ := ∑ e, ∫ x, switchingSlack h cost e x ∂n e

omit [Fintype Label] [DecidableEq Label] [MeasurableSpace State] in
/-- An arbitrary common baseline cancels even if it is not integrable
against any switching measure. -/
theorem biasDifference_add_common (h : Label → State → ℝ) (baseline : State → ℝ)
    (e : Edge Label) (x : State) :
    biasDifference (fun i y => h i y + baseline y) e x = biasDifference h e x := by
  unfold biasDifference
  ring

omit [Fintype Label] [DecidableEq Label] in
/-- Finite switching mass and a bounded measurable difference suffice.
There is no integrability requirement on `h_source` or `h_target` separately. -/
theorem difference_integrable_of_bounded (n : Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (n e)] (h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (biasDifference h e) (n e))
    (hbound : ∀ e, ∀ᵐ x ∂n e, |biasDifference h e x| ≤ bound) :
    ∀ e, Integrable (biasDifference h e) (n e) := by
  intro e
  apply (integrable_const bound).mono' (hmeas e)
  simpa only [Real.norm_eq_abs] using hbound e

omit [Fintype Label] [DecidableEq Label] in
theorem runningResidual_integrable (m : Label → Measure State)
    [∀ i, IsFiniteMeasure (m i)] (R A : Label → State → ℝ)
    (hR : ∀ i, Integrable (R i) (m i)) (hA : ∀ i, Integrable (A i) (m i))
    (g : ℝ) (i : Label) : Integrable (runningResidual R A g i) (m i) :=
  ((integrable_const g).sub (hR i)).sub (hA i)

omit [Fintype Label] [DecidableEq Label] in
theorem switchingSlack_integrable (n : Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (n e)] (h : Label → State → ℝ)
    (hdiff : ∀ e, Integrable (biasDifference h e) (n e)) (cost : ℝ) (e : Edge Label) :
    Integrable (switchingSlack h cost e) (n e) :=
  (integrable_const cost).sub (hdiff e)

/-- The gap identity is derived by actual Bochner-integral linearity.
The summed balance equation, rather than unbounded individual bias tests,
is the explicit external input. -/
theorem gap_identity (m : Label → Measure State) (n : Edge Label → Measure State)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (R A h : Label → State → ℝ) (g cost : ℝ)
    (hR : ∀ i, Integrable (R i) (m i)) (hA : ∀ i, Integrable (A i) (m i))
    (hdiff : ∀ e, Integrable (biasDifference h e) (n e))
    (hmass : ∑ i, (m i).real univ = 1)
    (hbalance : (∑ i, ∫ x, A i x ∂m i) +
      (∑ e, ∫ x, biasDifference h e x ∂n e) = 0) :
    g - objective m n R cost = runningGap m R A g + switchingGap n h cost := by
  have hr : ∀ i, (∫ x, runningResidual R A g i x ∂m i) =
      (m i).real univ * g - (∫ x, R i x ∂m i) - ∫ x, A i x ∂m i := by
    intro i
    unfold runningResidual
    have hfirst : Integrable (fun x => g - R i x) (m i) := (integrable_const g).sub (hR i)
    rw [integral_sub hfirst (hA i),
      integral_sub (integrable_const g) (hR i), integral_const]
    rfl
  have hs : ∀ e, (∫ x, switchingSlack h cost e x ∂n e) =
      (n e).real univ * cost - ∫ x, biasDifference h e x ∂n e := by
    intro e
    unfold switchingSlack
    rw [integral_sub (integrable_const cost) (hdiff e), integral_const]
    rfl
  unfold objective runningGap switchingGap
  simp_rw [hr, hs]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
  linarith only [hbalance]

/-- A finite sum of integrals of nonnegative functions is nonnegative. -/
theorem sum_integrals_nonneg {Index : Type*} [Fintype Index]
    (μ : Index → Measure State) (f : Index → State → ℝ)
    (hf : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ f i x) : 0 ≤ ∑ i, ∫ x, f i x ∂μ i :=
  Finset.sum_nonneg (fun i _ => integral_nonneg_of_ae (hf i))

/-- Componentwise complementary slackness uses actual almost-everywhere
vanishing, not an assumed characterization of zero residual integrals. -/
theorem sum_integrals_eq_zero_iff_ae {Index : Type*} [Fintype Index]
    (μ : Index → Measure State) (f : Index → State → ℝ)
    (hint : ∀ i, Integrable (f i) (μ i))
    (hnonneg : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ f i x) :
    (∑ i, ∫ x, f i x ∂μ i) = 0 ↔ ∀ i, f i =ᵐ[μ i] 0 := by
  constructor
  · intro hsum i
    have hnonneg_i : 0 ≤ ∫ x, f i x ∂μ i := integral_nonneg_of_ae (hnonneg i)
    have hle : (∫ x, f i x ∂μ i) ≤ ∑ j, ∫ x, f j x ∂μ j :=
      Finset.single_le_sum (fun j _ => integral_nonneg_of_ae (hnonneg j)) (Finset.mem_univ i)
    have heq : (∫ x, f i x ∂μ i) = 0 := by linarith
    exact (integral_eq_zero_iff_of_nonneg_ae (hnonneg i) (hint i)).1 heq
  · intro hf
    exact Finset.sum_eq_zero (fun i _ => integral_eq_zero_of_ae (hf i))

/-- Weak duality for the measure objective, conditional on summed balance. -/
theorem objective_le_certificate (m : Label → Measure State) (n : Edge Label → Measure State)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (R A h : Label → State → ℝ) (g cost : ℝ)
    (hR : ∀ i, Integrable (R i) (m i)) (hA : ∀ i, Integrable (A i) (m i))
    (hdiff : ∀ e, Integrable (biasDifference h e) (n e))
    (hmass : ∑ i, (m i).real univ = 1)
    (hbalance : (∑ i, ∫ x, A i x ∂m i) +
      (∑ e, ∫ x, biasDifference h e x ∂n e) = 0)
    (hrunning : ∀ i, ∀ᵐ x ∂m i, 0 ≤ runningResidual R A g i x)
    (hswitching : ∀ e, ∀ᵐ x ∂n e, 0 ≤ switchingSlack h cost e x) :
    objective m n R cost ≤ g := by
  have hgap := gap_identity m n R A h g cost hR hA hdiff hmass hbalance
  have hr := sum_integrals_nonneg m (runningResidual R A g) hrunning
  have hs := sum_integrals_nonneg n (switchingSlack h cost) hswitching
  change 0 ≤ runningGap m R A g at hr
  change 0 ≤ switchingGap n h cost at hs
  linarith

/-- Equality holds precisely when every running residual and every switching
slack vanishes almost everywhere for its respective measure. -/
theorem objective_eq_iff_complementary_slackness
    (m : Label → Measure State) (n : Edge Label → Measure State)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (R A h : Label → State → ℝ) (g cost : ℝ)
    (hR : ∀ i, Integrable (R i) (m i)) (hA : ∀ i, Integrable (A i) (m i))
    (hdiff : ∀ e, Integrable (biasDifference h e) (n e))
    (hmass : ∑ i, (m i).real univ = 1)
    (hbalance : (∑ i, ∫ x, A i x ∂m i) +
      (∑ e, ∫ x, biasDifference h e x ∂n e) = 0)
    (hrunning : ∀ i, ∀ᵐ x ∂m i, 0 ≤ runningResidual R A g i x)
    (hswitching : ∀ e, ∀ᵐ x ∂n e, 0 ≤ switchingSlack h cost e x) :
    objective m n R cost = g ↔
      (∀ i, runningResidual R A g i =ᵐ[m i] 0) ∧
      (∀ e, switchingSlack h cost e =ᵐ[n e] 0) := by
  have hgap := gap_identity m n R A h g cost hR hA hdiff hmass hbalance
  have hr := sum_integrals_nonneg m (runningResidual R A g) hrunning
  have hs := sum_integrals_nonneg n (switchingSlack h cost) hswitching
  change 0 ≤ runningGap m R A g at hr
  change 0 ≤ switchingGap n h cost at hs
  have hrun_iff := sum_integrals_eq_zero_iff_ae m (runningResidual R A g)
    (runningResidual_integrable m R A hR hA g) hrunning
  have hswitch_iff := sum_integrals_eq_zero_iff_ae n (switchingSlack h cost)
    (switchingSlack_integrable n h hdiff cost) hswitching
  change runningGap m R A g = 0 ↔ _ at hrun_iff
  change switchingGap n h cost = 0 ↔ _ at hswitch_iff
  constructor
  · intro heq
    have hrun0 : runningGap m R A g = 0 := by linarith
    have hswitch0 : switchingGap n h cost = 0 := by linarith
    exact ⟨hrun_iff.1 hrun0, hswitch_iff.1 hswitch0⟩
  · rintro ⟨hrai, hsai⟩
    have hrun0 := hrun_iff.2 hrai
    have hswitch0 := hswitch_iff.2 hsai
    linarith

/-- The optimal face of an abstract feasible set at a specified value. -/
def optimalFace {Vector : Type*} (feasible : Set Vector) (J : Vector → ℝ) (value : ℝ) : Set Vector :=
  {p | p ∈ feasible ∧ J p = value}

/-- The elementary face criterion after reduced attainment and subset
identification have been supplied. Extension/restriction of CIR measures and
strong duality are not smuggled into this statement. -/
theorem value_eq_iff_optimalFace_meets_subset {Vector : Type*}
    (full reduced : Set Vector) (J : Vector → ℝ) (fullValue reducedValue : ℝ)
    (hsubset : reduced ⊆ full)
    (hfullUpper : ∀ p ∈ full, J p ≤ fullValue)
    (hreducedUpper : ∀ p ∈ reduced, J p ≤ reducedValue)
    (hreducedAttained : ∃ p ∈ reduced, J p = reducedValue) :
    reducedValue = fullValue ↔ (optimalFace full J fullValue ∩ reduced).Nonempty := by
  constructor
  · intro heq
    rcases hreducedAttained with ⟨p, hp, hJ⟩
    exact ⟨p, ⟨hsubset hp, hJ.trans heq⟩, hp⟩
  · rintro ⟨p, ⟨hpfull, hJ⟩, hpreduced⟩
    rcases hreducedAttained with ⟨q, hq, hJq⟩
    have hup := hfullUpper q (hsubset hq)
    have hlow := hreducedUpper p hpreduced
    linarith

end

end Switching.OccupationGap
