import Switching.PhysicalBalance
import Switching.BalancedPremium

/-!
# Physical units for the compact-balanced measure value

Physical occupation measures are the state pushforwards `v = theta * x`;
physical switching measures also have the time factor `kappa`. Consequently,
the physical reward integral minus switching cost is `theta` times the
normalized objective, with premium `b / theta`, fees `fee / theta`, and
switching cost `kappa * cost / theta`.

The supremum below ranges over the actual physical compact-balanced measure
class. Its equality with the normalized measure value uses both directions
of the measure correspondence. No stochastic realization, admissible control
class, or long-run stochastic gain identification is asserted here.
-/

noncomputable section
namespace Switching.PhysicalValue

open MeasureTheory Set
open scoped BigOperators

variable {Label : Type*}

theorem reward_scale (theta : ℝ) (hθ : theta ≠ 0)
    (leverage fee : Label → ℝ) (b : ℝ) (i : Label) (x : ℝ) :
    OccupationPremium.reward leverage fee id b i (theta * x) =
      theta * OccupationPremium.reward leverage (fun i => fee i / theta) id (b / theta) i x := by
  unfold OccupationPremium.reward
  simp only [id_eq]
  field_simp

theorem integral_reward_toPhysical (theta : ℝ) (hθ : 0 < theta)
    (m : Label → Measure ℝ) (leverage fee : Label → ℝ) (b : ℝ) (i : Label) :
    (∫ v, OccupationPremium.reward leverage fee id b i v
      ∂PhysicalBalance.toPhysicalOccupation theta m i) =
      theta * ∫ x, OccupationPremium.reward leverage (fun i => fee i / theta) id
        (b / theta) i x ∂m i := by
  rw [PhysicalBalance.integral_toPhysicalOccupation theta hθ]
  simp_rw [reward_scale theta hθ.ne' leverage fee b i]
  exact integral_const_mul theta _

theorem switching_mass_toPhysical (theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 ≤ kappa)
    (n : OccupationGap.Edge Label → Measure ℝ) (e : OccupationGap.Edge Label) :
    (PhysicalBalance.toPhysicalSwitching theta kappa n e).real univ =
      kappa * (n e).real univ := by
  simpa using PhysicalBalance.integral_toPhysicalSwitching theta kappa hθ hκ n e (fun _ => 1)

variable [Fintype Label] [DecidableEq Label]

/-- Exact integral scaling needs no reward integrability premise: multiplication
by the nonzero state factor commutes with the Bochner integral itself. -/
theorem objective_toPhysical (theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 ≤ kappa)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (leverage fee : Label → ℝ) (cost b : ℝ) :
    OccupationGap.objective (PhysicalBalance.toPhysicalOccupation theta m)
      (PhysicalBalance.toPhysicalSwitching theta kappa n)
      (OccupationPremium.reward leverage fee id b) cost =
      theta * OccupationGap.objective m n
        (OccupationPremium.reward leverage (fun i => fee i / theta) id (b / theta))
        (kappa * cost / theta) := by
  unfold OccupationGap.objective
  simp_rw [integral_reward_toPhysical theta hθ, switching_mass_toPhysical theta kappa hθ hκ]
  simp only [← Finset.mul_sum]
  field_simp

/-- Every physical vector has the same objective as its actual inverse
transform after multiplication by `theta`. -/
theorem objective_toNormalized (theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (leverage fee : Label → ℝ) (cost b : ℝ) :
    OccupationGap.objective m n (OccupationPremium.reward leverage fee id b) cost =
      theta * OccupationGap.objective (PhysicalBalance.toNormalizedOccupation theta m)
        (PhysicalBalance.toNormalizedSwitching theta kappa n)
        (OccupationPremium.reward leverage (fun i => fee i / theta) id (b / theta))
        (kappa * cost / theta) := by
  have h := objective_toPhysical theta kappa hθ hκ.le
    (PhysicalBalance.toNormalizedOccupation theta m)
    (PhysicalBalance.toNormalizedSwitching theta kappa n) leverage fee cost b
  simpa only [PhysicalBalance.toPhysical_toNormalizedOccupation theta hθ,
    PhysicalBalance.toPhysical_toNormalizedSwitching theta kappa hθ hκ] using h

omit [Fintype Label] [DecidableEq Label] in
theorem integrable_id_scaled_law {F theta : ℝ} (hF : 1 < F) :
    Integrable (fun v : ℝ => v) ((GammaMeasure.law F).map (fun x => theta * x)) := by
  apply (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_const.mul measurable_id).aemeasurable).mpr
  exact (GammaMeasure.integrable_id_law hF).const_mul theta

omit [Fintype Label] [DecidableEq Label] in
theorem integral_id_scaled_law {F theta : ℝ} (hF : 1 < F) (hθ : 0 < theta) :
    (∫ v, v ∂(GammaMeasure.law F).map (fun x => theta * x)) = theta := by
  have hmap : (∫ v, v ∂(GammaMeasure.law F).map (fun x => theta * x)) =
      ∫ x, theta * x ∂GammaMeasure.law F :=
    (Homeomorph.mulLeft₀ theta hθ.ne').isClosedEmbedding.integral_map (fun v => v)
  rw [hmap, integral_const_mul, GammaMeasure.integral_id_law hF, mul_one]

omit [DecidableEq Label] in
theorem occupation_le_scaled_law {F theta : ℝ} (m : Label → Measure ℝ)
    (hmarginal : ∑ i, m i = (GammaMeasure.law F).map (fun x => theta * x)) (i : Label) :
    m i ≤ (GammaMeasure.law F).map (fun x => theta * x) := by
  rw [← hmarginal]
  apply Measure.le_iff.2
  intro s _
  rw [Measure.finsetSum_apply]
  exact Finset.single_le_sum (fun j _ => (show 0 ≤ m j s from bot_le)) (Finset.mem_univ i)

theorem integrable_id_of_feasible {F theta kappa : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : PhysicalBalance.Feasible F theta kappa m n)
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (i : Label) :
    Integrable (fun v : ℝ => v) (m i) :=
  (integrable_id_scaled_law hF).mono_measure
    (occupation_le_scaled_law m (hf.marginal hF hθ hκ) i)

theorem sum_firstMoment_eq_theta {F theta kappa : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : PhysicalBalance.Feasible F theta kappa m n)
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) :
    (∑ i, ∫ v, v ∂m i) = theta := by
  rw [← integral_finsetSum_measure (fun i _ => integrable_id_of_feasible hf hF hθ hκ i),
    hf.marginal hF hθ hκ, integral_id_scaled_law hF hθ]

theorem reward_integrable_of_feasible {F theta kappa : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : PhysicalBalance.Feasible F theta kappa m n)
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Label → ℝ) (b : ℝ) (i : Label) :
    Integrable (OccupationPremium.reward leverage fee id b i) (m i) := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  exact OccupationPremium.reward_integrable m leverage fee id
    (integrable_id_of_feasible hf hF hθ hκ) b i

/-- An actual physical occupation/switching vector. This subtype is not a
class of stochastic controls. -/
abbrev Vector (F theta kappa : ℝ) (N : ℕ) :=
  {v : (Fin (N + 1) → Measure ℝ) ×
      (OccupationGap.Edge (Fin (N + 1)) → Measure ℝ) //
    PhysicalBalance.Feasible F theta kappa v.1 v.2}

variable {F theta kappa : ℝ} {N : ℕ}

def occupation (p : Vector F theta kappa N) : Fin (N + 1) → Measure ℝ := p.val.1

def switching (p : Vector F theta kappa N) : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ := p.val.2

instance occupation_finite (p : Vector F theta kappa N) (i : Fin (N + 1)) :
    IsFiniteMeasure (occupation p i) := p.property.occupation_finite i

instance switching_finite (p : Vector F theta kappa N) (e : OccupationGap.Edge (Fin (N + 1))) :
    IsFiniteMeasure (switching p e) := p.property.switching_finite e

def toPhysical (theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    (p : BalancedPremium.Policy F N) : Vector F theta kappa N :=
  ⟨(PhysicalBalance.toPhysicalOccupation theta (BalancedPremium.occupation p),
    PhysicalBalance.toPhysicalSwitching theta kappa (BalancedPremium.switching p)),
    PhysicalBalance.feasible_toPhysical F theta kappa hθ hκ p.property⟩

def toNormalized (hθ : 0 < theta) (hκ : 0 < kappa)
    (p : Vector F theta kappa N) : BalancedPremium.Policy F N :=
  ⟨(PhysicalBalance.toNormalizedOccupation theta (occupation p),
    PhysicalBalance.toNormalizedSwitching theta kappa (switching p)),
    PhysicalBalance.feasible_toNormalized F theta kappa hθ hκ p.property⟩

@[simp] theorem toNormalized_toPhysical (hθ : 0 < theta) (hκ : 0 < kappa)
    (p : BalancedPremium.Policy F N) :
    toNormalized hθ hκ (toPhysical theta kappa hθ hκ p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · exact PhysicalBalance.toNormalized_toPhysicalOccupation theta hθ p.val.1
  · exact PhysicalBalance.toNormalized_toPhysicalSwitching theta kappa hθ hκ p.val.2

@[simp] theorem toPhysical_toNormalized (hθ : 0 < theta) (hκ : 0 < kappa)
    (p : Vector F theta kappa N) :
    toPhysical theta kappa hθ hκ (toNormalized hθ hκ p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · exact PhysicalBalance.toPhysical_toNormalizedOccupation theta hθ p.val.1
  · exact PhysicalBalance.toPhysical_toNormalizedSwitching theta kappa hθ hκ p.val.2

def vectorEquiv (hθ : 0 < theta) (hκ : 0 < kappa) :
    BalancedPremium.Policy F N ≃ Vector F theta kappa N where
  toFun := toPhysical theta kappa hθ hκ
  invFun := toNormalized hθ hκ
  left_inv := toNormalized_toPhysical hθ hκ
  right_inv := toPhysical_toNormalized hθ hκ

def gain (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ) (p : Vector F theta kappa N)
    (b : ℝ) : ℝ :=
  OccupationGap.objective (occupation p) (switching p)
    (OccupationPremium.reward leverage fee id b) cost

def value (F theta kappa : ℝ) (N : ℕ) (leverage fee : Fin (N + 1) → ℝ) (cost b : ℝ) : ℝ :=
  sSup (Set.range fun p : Vector F theta kappa N => gain leverage fee cost p b)

theorem vector_nonempty (N : ℕ) (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) :
    Nonempty (Vector F theta kappa N) :=
  ⟨toPhysical theta kappa hθ hκ (BalancedPremium.anchor N hF)⟩

theorem gain_toPhysical (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Fin (N + 1) → ℝ) (cost b : ℝ) (p : BalancedPremium.Policy F N) :
    gain leverage fee cost (toPhysical theta kappa hθ hκ p) b =
      theta * BalancedPremium.gain leverage (fun i => fee i / theta) (kappa * cost / theta)
        p (b / theta) :=
  objective_toPhysical theta kappa hθ hκ.le
    (BalancedPremium.occupation p) (BalancedPremium.switching p) leverage fee cost b

theorem gain_toNormalized (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Fin (N + 1) → ℝ) (cost b : ℝ) (p : Vector F theta kappa N) :
    gain leverage fee cost p b =
      theta * BalancedPremium.gain leverage (fun i => fee i / theta) (kappa * cost / theta)
        (toNormalized hθ hκ p) (b / theta) :=
  objective_toNormalized theta kappa hθ hκ (occupation p) (switching p) leverage fee cost b

/-- Equality of the actual attainable objective sets, with no optimizer or
supremum-attainment hypothesis. -/
theorem gain_range_eq_scaled (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Fin (N + 1) → ℝ) (cost b : ℝ) :
    Set.range (fun p : Vector F theta kappa N => gain leverage fee cost p b) =
      (fun g => theta * g) '' Set.range (fun p : BalancedPremium.Policy F N =>
        BalancedPremium.gain leverage (fun i => fee i / theta) (kappa * cost / theta) p (b / theta)) := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨toNormalized hθ hκ p, rfl⟩, (gain_toNormalized hθ hκ leverage fee cost b p).symm⟩
  · rintro ⟨g, ⟨p, rfl⟩, rfl⟩
    exact ⟨toPhysical theta kappa hθ hκ p, gain_toPhysical hθ hκ leverage fee cost b p⟩

theorem gain_range_bddAbove (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Fin (N + 1) → ℝ) {cost : ℝ} (hcost : 0 ≤ cost) (b : ℝ) :
    BddAbove (Set.range fun p : Vector F theta kappa N => gain leverage fee cost p b) := by
  refine ⟨theta * BalancedPremium.value F N leverage (fun i => fee i / theta)
    (kappa * cost / theta) (b / theta), ?_⟩
  rintro _ ⟨p, rfl⟩
  change gain leverage fee cost p b ≤ _
  rw [gain_toNormalized hθ hκ leverage fee cost b p]
  apply mul_le_mul_of_nonneg_left _ hθ.le
  exact BalancedPremium.gain_le_value hF leverage (fun i => fee i / theta)
    (div_nonneg (mul_nonneg hκ.le hcost) hθ.le) (toNormalized hθ hκ p) (b / theta)

/-- Physical and normalized values are finite real suprema over corresponding
actual balanced measure classes. The normalized switching cost is
`kappa * cost / theta`, not merely `cost / theta`. -/
theorem value_eq_normalized (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa)
    (leverage fee : Fin (N + 1) → ℝ) {cost : ℝ} (hcost : 0 ≤ cost) (b : ℝ) :
    value F theta kappa N leverage fee cost b =
      theta * BalancedPremium.value F N leverage (fun i => fee i / theta)
        (kappa * cost / theta) (b / theta) := by
  have : Nonempty (BalancedPremium.Policy F N) := BalancedPremium.policy_nonempty N hF
  have hne := Set.range_nonempty (fun p : BalancedPremium.Policy F N =>
    BalancedPremium.gain leverage (fun i => fee i / theta) (kappa * cost / theta) p (b / theta))
  have hbound := BalancedPremium.gain_range_bddAbove hF leverage (fun i => fee i / theta)
    (div_nonneg (mul_nonneg hκ.le hcost) hθ.le) (b / theta)
  unfold value
  rw [gain_range_eq_scaled hθ hκ]
  exact ((isLUB_csSup hne hbound).mul_left hθ.le).csSup_eq (hne.image _)

end Switching.PhysicalValue
end
