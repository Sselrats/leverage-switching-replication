import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radon–Nikodym construction of a flow bypass

Two finite families of measures with the same finite sum admit an explicit
coupling, formed by multiplying their actual Radon–Nikodym densities relative
to that sum. Its row and column marginals are the original measures. Removing
diagonal returns leaves total mass at most the common marginal mass, whereas
the original two incident families have twice that mass.

Equality of the incoming and outgoing sums is an explicit premise. Deriving
it from zero occupation and compact-test balance, and updating an entire
feasible control vector, are not asserted here.
-/

noncomputable section

namespace Switching.FlowBypass

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]

theorem component_le_sum (a : Measure X) (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) (i : I) : μ i ≤ a := by
  rw [← hμ]
  apply Measure.le_iff.2
  intro s _
  rw [Measure.finsetSum_apply]
  exact Finset.single_le_sum (fun j _ => (show 0 ≤ μ j s from bot_le)) (Finset.mem_univ i)

theorem component_finite (a : Measure X) [IsFiniteMeasure a] (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) (i : I) : IsFiniteMeasure (μ i) :=
  isFiniteMeasure_of_le a (component_le_sum a μ hμ i)

theorem component_absolutelyContinuous (a : Measure X) (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) (i : I) : μ i ≪ a :=
  Measure.absolutelyContinuous_of_le (component_le_sum a μ hμ i)

/-- The incoming or outgoing component is reconstructed from its actual RN derivative. -/
theorem component_withDensity (a : Measure X) [IsFiniteMeasure a] (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) (i : I) : a.withDensity ((μ i).rnDeriv a) = μ i := by
  have : IsFiniteMeasure (μ i) := component_finite a μ hμ i
  exact Measure.withDensity_rnDeriv_eq _ _ (component_absolutelyContinuous a μ hμ i)

theorem withDensity_finsetSum (a : Measure X) {K : Type*} (s : Finset K)
    (f : K → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    a.withDensity (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, a.withDensity (f i) := by
  ext t ht
  simp only [withDensity_apply _ ht, Measure.finsetSum_apply]
  exact lintegral_finsetSum s hf

/-- The finite density sum equals one almost everywhere under the common measure. -/
theorem sum_rnDeriv_eq_one (a : Measure X) [IsFiniteMeasure a] (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) :
    (fun x => ∑ i, (μ i).rnDeriv a x) =ᵐ[a] (fun _ => 1) := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (Finset.measurable_sum _ (fun i _ => Measure.measurable_rnDeriv (μ i) a)).aemeasurable
    measurable_const.aemeasurable).mp
  rw [withDensity_finsetSum _ _ _ (fun i _ => Measure.measurable_rnDeriv (μ i) a)]
  simp_rw [component_withDensity a μ hμ]
  change (∑ i, μ i) = a.withDensity 1
  rw [withDensity_one]
  exact hμ

/-- No RN density input is assumed: both factors are the actual RN derivatives. -/
def coupling (a : Measure X) (μ : I → Measure X) (ν : J → Measure X)
    (i : I) (j : J) : Measure X :=
  a.withDensity (fun x => (μ i).rnDeriv a x * (ν j).rnDeriv a x)

theorem coupling_row (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) :
    ∑ j, coupling a μ ν i j = μ i := by
  unfold coupling
  rw [← withDensity_finsetSum a Finset.univ (fun j x => (μ i).rnDeriv a x * (ν j).rnDeriv a x)
    (fun j _ => (Measure.measurable_rnDeriv (μ i) a).mul (Measure.measurable_rnDeriv (ν j) a))]
  calc
    _ = a.withDensity ((μ i).rnDeriv a) := by
      apply withDensity_congr_ae
      filter_upwards [sum_rnDeriv_eq_one a ν hν] with x hx
      rw [← Finset.mul_sum, hx, mul_one]
    _ = μ i := component_withDensity a μ hμ i

theorem coupling_column (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (j : J) :
    ∑ i, coupling a μ ν i j = ν j := by
  unfold coupling
  rw [← withDensity_finsetSum a Finset.univ (fun i x => (μ i).rnDeriv a x * (ν j).rnDeriv a x)
    (fun i _ => (Measure.measurable_rnDeriv (μ i) a).mul (Measure.measurable_rnDeriv (ν j) a))]
  calc
    _ = a.withDensity ((ν j).rnDeriv a) := by
      apply withDensity_congr_ae
      filter_upwards [sum_rnDeriv_eq_one a μ hμ] with x hx
      rw [← Finset.sum_mul, hx, one_mul]
    _ = ν j := component_withDensity a ν hν j

/-- Equality holds as measures, and therefore on every measurable state set. -/
theorem coupling_total (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    ∑ i, ∑ j, coupling a μ ν i j = a := by
  simp_rw [coupling_row a μ ν hμ hν]
  exact hμ

theorem coupling_le (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) (j : J) :
    coupling a μ ν i j ≤ a :=
  (component_le_sum (μ i) (coupling a μ ν i) (coupling_row a μ ν hμ hν i) j).trans
    (component_le_sum a μ hμ i)

theorem coupling_finite (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) (j : J) :
    IsFiniteMeasure (coupling a μ ν i j) :=
  isFiniteMeasure_of_le a (coupling_le a μ ν hμ hν i j)

/-- The diagonal entries are returns to the same label and are discarded. -/
def offDiagonal (a : Measure X) (μ ν : I → Measure X) (i j : I) : Measure X := by
  classical
  exact if i = j then 0 else coupling a μ ν i j

def bypass (a : Measure X) (μ ν : I → Measure X) : Measure X :=
  ∑ i, ∑ j, offDiagonal a μ ν i j

omit [Fintype I] in
theorem offDiagonal_self (a : Measure X) (μ ν : I → Measure X) (i : I) :
    offDiagonal a μ ν i i = 0 := by simp [offDiagonal]

omit [Fintype I] in
theorem offDiagonal_le (a : Measure X) (μ ν : I → Measure X) (i j : I) :
    offDiagonal a μ ν i j ≤ coupling a μ ν i j := by
  classical
  unfold offDiagonal
  split_ifs
  · exact bot_le
  · exact le_rfl

/-- Omitting returns can only reduce the coupling's total measure. -/
theorem bypass_le (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    bypass a μ ν ≤ a := by
  calc
    _ ≤ ∑ i, ∑ j, coupling a μ ν i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => offDiagonal_le a μ ν i j
    _ = a := coupling_total a μ ν hμ hν

theorem bypass_finite (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    IsFiniteMeasure (bypass a μ ν) := isFiniteMeasure_of_le a (bypass_le a μ ν hμ hν)

theorem offDiagonal_row_add_diagonal (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) :
    (∑ j, offDiagonal a μ ν i j) + coupling a μ ν i i = μ i := by
  classical
  calc
    _ = ∑ j, (offDiagonal a μ ν i j + if i = j then coupling a μ ν i i else 0) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ j, coupling a μ ν i j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [offDiagonal]
      · simp [offDiagonal, hij]
    _ = μ i := coupling_row a μ ν hμ hν i

theorem offDiagonal_column_add_diagonal (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) :
    (∑ j, offDiagonal a μ ν j i) + coupling a μ ν i i = ν i := by
  classical
  calc
    _ = ∑ j, (offDiagonal a μ ν j i + if j = i then coupling a μ ν i i else 0) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ j, coupling a μ ν j i := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [offDiagonal]
      · simp [offDiagonal, hji]
    _ = ν i := coupling_column a μ ν hμ hν i

/-- Discarding diagonal returns preserves the difference of the two marginals.
An additive measure identity avoids subtraction of nonnegative measures. -/
theorem bypass_balance (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) (i : I) :
    (∑ j, offDiagonal a μ ν i j) + ν i =
      (∑ j, offDiagonal a μ ν j i) + μ i := by
  have : IsFiniteMeasure (coupling a μ ν i i) := coupling_finite a μ ν hμ hν i i
  apply (Measure.add_left_inj (coupling a μ ν i i) _ _).mp
  rw [← offDiagonal_row_add_diagonal a μ ν hμ hν i,
    ← offDiagonal_column_add_diagonal a μ ν hμ hν i]
  ac_rfl

theorem family_real_mass (a : Measure X) [IsFiniteMeasure a] (μ : I → Measure X)
    (hμ : ∑ i, μ i = a) (s : Set X) : ∑ i, (μ i).real s = a.real s := by
  have : ∀ i, IsFiniteMeasure (μ i) := component_finite a μ hμ
  simp only [measureReal_def]
  rw [← hμ, Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top (μ i) s)]

theorem coupling_mass_eq (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    ∑ i, ∑ j, (coupling a μ ν i j).real univ = a.real univ := by
  have : ∀ i, IsFiniteMeasure (μ i) := component_finite a μ hμ
  simp_rw [family_real_mass (μ _) _ (coupling_row a μ ν hμ hν _) univ]
  exact family_real_mass a μ hμ univ

theorem incident_mass_eq (a : Measure X) [IsFiniteMeasure a]
    (μ : I → Measure X) (ν : J → Measure X)
    (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    (∑ i, (μ i).real univ) + (∑ j, (ν j).real univ) = 2 * a.real univ := by
  rw [family_real_mass a μ hμ, family_real_mass a ν hν]
  ring

theorem bypass_mass_le (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    (bypass a μ ν).real univ ≤ a.real univ :=
  ENNReal.toReal_mono (measure_ne_top a univ)
    (Measure.le_iff.mp (bypass_le a μ ν hμ hν) univ MeasurableSet.univ)

/-- The total bypass mass is the sum of the individual surviving edge masses. -/
theorem bypass_mass_eq_sum (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a) :
    (bypass a μ ν).real univ = ∑ i, ∑ j, (offDiagonal a μ ν i j).real univ := by
  have : IsFiniteMeasure (bypass a μ ν) := bypass_finite a μ ν hμ hν
  have : ∀ i, IsFiniteMeasure (∑ j, offDiagonal a μ ν i j) :=
    component_finite (bypass a μ ν) _ rfl
  symm
  calc
    _ = ∑ i, (∑ j, offDiagonal a μ ν i j).real univ :=
      Finset.sum_congr rfl fun i _ => family_real_mass _ _ rfl univ
    _ = (bypass a μ ν).real univ := family_real_mass _ _ rfl univ

/-- Positive flat cost strictly decreases if the common incident measure is nonzero. -/
theorem strict_cost_improvement (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a)
    {cost : ℝ} (hcost : 0 < cost) (ha : a ≠ 0) :
    cost * (bypass a μ ν).real univ <
      cost * ((∑ i, (μ i).real univ) + (∑ j, (ν j).real univ)) := by
  have : NeZero a := ⟨ha⟩
  have hpos : 0 < a.real univ := measureReal_univ_pos
  rw [incident_mass_eq a μ ν hμ hν]
  apply mul_lt_mul_of_pos_left _ hcost
  have hle := bypass_mass_le a μ ν hμ hν
  linarith

/-- The gain comparison requires the running-reward term to remain unchanged. -/
theorem strict_objective_improvement (a : Measure X) [IsFiniteMeasure a]
    (μ ν : I → Measure X) (hμ : ∑ i, μ i = a) (hν : ∑ j, ν j = a)
    {cost : ℝ} (hcost : 0 < cost) (ha : a ≠ 0) (reward : ℝ) :
    reward - cost * ((∑ i, (μ i).real univ) + (∑ j, (ν j).real univ)) <
      reward - cost * (bypass a μ ν).real univ := by
  linarith [strict_cost_improvement a μ ν hμ hν hcost ha]

end Switching.FlowBypass

end
