import Switching.GreenOccupationIdentities
import Switching.BalancedOccupation
import Mathlib.Order.Fin.Basic

/-!
# Actual occupation and switching vectors for an ordered finite path

The labels are `Fin (k+1)`. At the positive entry state the vector jumps
from label zero to label `k`; at each ordered crossing it drops by one
label. The occupation measures are the actual upward Green measures for
the successive state intervals and the downward Green measure at label
zero. All measures are normalized by the actual reciprocal-flux duration.

This is a deterministic construction in the compact-balanced measure-flow
class, without a stochastic-process realization or expected-cycle claim.
-/

noncomputable section
namespace Switching.PathCycleOccupation

open MeasureTheory Set Filter GreenOccupationKernel
open scoped BigOperators ENNReal

variable {k : ℕ}

/-- Decreasing crossing states, followed by the entry state. -/
def boundary (entry : ℝ) (crossing : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases entry crossing

@[simp] theorem boundary_castSucc (entry : ℝ) (crossing : Fin k → ℝ) (i : Fin k) :
    boundary entry crossing i.castSucc = crossing i := by simp [boundary]

@[simp] theorem boundary_last (entry : ℝ) (crossing : Fin k → ℝ) :
    boundary entry crossing (Fin.last k) = entry := by simp [boundary]

theorem boundary_zero (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ) :
    boundary entry crossing 0 = crossing ⟨0, hk⟩ := by
  have hzero : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := Fin.ext rfl
  rw [hzero, boundary_castSucc]

/-- Outgoing switch state: entry at label zero, crossing `i` at label `i+1`. -/
def switchPoint (entry : ℝ) (crossing : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cases entry crossing

@[simp] theorem switchPoint_zero (entry : ℝ) (crossing : Fin k → ℝ) :
    switchPoint entry crossing 0 = entry := rfl

@[simp] theorem switchPoint_succ (entry : ℝ) (crossing : Fin k → ℝ) (i : Fin k) :
    switchPoint entry crossing i.succ = crossing i := rfl

/-- The closing jump targets the last label; all other edges go down one label. -/
def destination : Fin (k + 1) → Fin (k + 1) := Fin.cases (Fin.last k) Fin.castSucc

@[simp] theorem destination_zero : destination (0 : Fin (k + 1)) = Fin.last k := rfl
@[simp] theorem destination_succ (i : Fin k) : destination i.succ = i.castSucc := rfl

theorem destination_ne (hk : 0 < k) (i : Fin (k + 1)) : i ≠ destination i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h
    have hh := congrArg Fin.val h
    simp only [destination_zero, Fin.val_zero, Fin.val_last] at hh
    omega
  · intro h
    have hh := congrArg Fin.val h
    simp only [destination_succ, Fin.val_succ, Fin.val_castSucc] at hh
    omega

def cycleEdge (hk : 0 < k) (i : Fin (k + 1)) : OccupationGap.Edge (Fin (k + 1)) :=
  ⟨(i, destination i), destination_ne hk i⟩

@[simp] theorem cycleEdge_source (hk : 0 < k) (i : Fin (k + 1)) :
    (cycleEdge hk i).val.1 = i := rfl

@[simp] theorem cycleEdge_target (hk : 0 < k) (i : Fin (k + 1)) :
    (cycleEdge hk i).val.2 = destination i := rfl

theorem switchPoint_eq_boundary_destination (entry : ℝ) (crossing : Fin k → ℝ)
    (i : Fin (k + 1)) : switchPoint entry crossing i = boundary entry crossing (destination i) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem boundary_antitone (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    Antitone (boundary entry crossing) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  by_cases hi : i.val + 1 < k
  · let j : Fin k := ⟨i.val + 1, hi⟩
    have he : i.succ = j.castSucc := Fin.ext rfl
    rw [he, boundary_castSucc, boundary_castSucc]
    exact (hcross i j rfl).le
  · have he : i.succ = Fin.last k := Fin.ext (by simp; omega)
    rw [he, boundary_last, boundary_castSucc]
    exact (hentry i).le

theorem entry_le_boundary (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i) (i : Fin (k + 1)) : entry ≤ boundary entry crossing i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa only [boundary_castSucc] using (hentry j).le

theorem boundary_pos {entry : ℝ} (crossing : Fin k → ℝ) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i) (i : Fin (k + 1)) :
    0 < boundary entry crossing i := he.trans_le (entry_le_boundary entry crossing hentry i)

/-- The upward leg with source label `i+1`. -/
def leg (F entry : ℝ) (crossing : Fin k → ℝ) (i : Fin k) : Measure ℝ :=
  upwardMeasure F (boundary entry crossing i.succ) (crossing i)

def rawOccupation (F entry : ℝ) (crossing : Fin k → ℝ) : Fin (k + 1) → Measure ℝ :=
  Fin.cases (downwardMeasure F entry (boundary entry crossing 0)) (leg F entry crossing)

def rawSwitching (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (e : OccupationGap.Edge (Fin (k + 1))) : Measure ℝ :=
  ∑ i, if cycleEdge hk i = e then Measure.dirac (switchPoint entry crossing i) else 0

def duration (F entry : ℝ) (crossing : Fin k → ℝ) : ℝ :=
  CycleNumerator.duration F entry (boundary entry crossing 0)

theorem duration_eq (hk : 0 < k) (F entry : ℝ) (crossing : Fin k → ℝ) :
    duration F entry crossing = CycleNumerator.duration F entry (crossing ⟨0, hk⟩) := by
  rw [duration, boundary_zero hk]

def occupation (F entry : ℝ) (crossing : Fin k → ℝ) (i : Fin (k + 1)) : Measure ℝ :=
  (ENNReal.ofReal (duration F entry crossing))⁻¹ • rawOccupation F entry crossing i

def switching (hk : 0 < k) (F entry : ℝ) (crossing : Fin k → ℝ)
    (e : OccupationGap.Edge (Fin (k + 1))) : Measure ℝ :=
  (ENNReal.ofReal (duration F entry crossing))⁻¹ • rawSwitching hk entry crossing e

@[simp] theorem rawOccupation_zero (F entry : ℝ) (crossing : Fin k → ℝ) :
    rawOccupation F entry crossing 0 = downwardMeasure F entry (boundary entry crossing 0) := rfl

@[simp] theorem rawOccupation_succ (F entry : ℝ) (crossing : Fin k → ℝ) (i : Fin k) :
    rawOccupation F entry crossing i.succ = leg F entry crossing i := rfl

theorem duration_pos (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    0 < duration F entry crossing := by
  have hzero : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := Fin.ext rfl
  unfold duration
  rw [hzero, boundary_castSucc]
  exact CycleNumerator.duration_pos hF he (hentry _)

theorem leg_finite {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) (i : Fin k) :
    IsFiniteMeasure (leg F entry crossing i) := by
  apply upwardMeasure_finite hF (boundary_pos crossing he hentry i.succ)
  simpa only [boundary_castSucc] using
    boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ i)

theorem rawOccupation_finite {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (i : Fin (k + 1)) : IsFiniteMeasure (rawOccupation F entry crossing i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact downwardMeasure_finite hF he (entry_le_boundary entry crossing hentry 0)
  · exact leg_finite crossing hF he hentry hcross j

instance rawSwitching_finite (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (e : OccupationGap.Edge (Fin (k + 1))) : IsFiniteMeasure (rawSwitching hk entry crossing e) := by
  unfold rawSwitching
  have : ∀ i : Fin (k + 1), IsFiniteMeasure
      (if cycleEdge hk i = e then Measure.dirac (switchPoint entry crossing i) else 0) := by
    intro i
    split_ifs <;> infer_instance
  infer_instance

/-- Finite-measure telescoping without subtracting nonnegative measures. -/
theorem sum_of_adjacent (f : Fin (k + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (f i)]
    (g : Fin k → Measure ℝ) (h : ∀ i, g i + f i.succ = f i.castSucc)
    (hlast : f (Fin.last k) = 0) : (∑ i, g i) = f 0 := by
  have hh : (∑ i, g i) + (∑ i : Fin k, f i.succ) = ∑ i : Fin k, f i.castSucc := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h i
  have hs : (∑ i : Fin k, f i.castSucc) = f 0 + ∑ i : Fin k, f i.succ := by
    calc
      _ = ∑ i, f i := by rw [Fin.sum_univ_castSucc, hlast, add_zero]
      _ = _ := Fin.sum_univ_succ f
  rw [hs] at hh
  exact (Measure.add_left_inj _ _ _).mp hh

theorem sum_leg {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (∑ i, leg F entry crossing i) = upwardMeasure F entry (boundary entry crossing 0) := by
  have hf : ∀ i : Fin (k + 1),
      IsFiniteMeasure (upwardMeasure F entry (boundary entry crossing i)) :=
    fun i => upwardMeasure_finite hF he (entry_le_boundary entry crossing hentry i)
  apply sum_of_adjacent (fun i => upwardMeasure F entry (boundary entry crossing i))
  · intro i
    rw [add_comm]
    simpa only [leg, boundary_castSucc] using
      upward_add_adjacent hF he (entry_le_boundary entry crossing hentry i.succ)
        (boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ i))
  · simp [upwardMeasure, upwardWeight]

theorem rawOccupation_sum {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (∑ i, rawOccupation F entry crossing i) =
      ENNReal.ofReal (duration F entry crossing) • GammaMeasure.law F := by
  rw [Fin.sum_univ_succ]
  simp only [rawOccupation_zero, rawOccupation_succ]
  rw [sum_leg crossing hF he hentry hcross, add_comm]
  exact upward_add_downward hF he (entry_le_boundary entry crossing hentry 0)

theorem occupation_sum (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (∑ i, occupation F entry crossing i) = GammaMeasure.law F := by
  unfold occupation
  rw [← Finset.smul_sum, rawOccupation_sum crossing hF he hentry hcross, smul_smul,
    ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (duration_pos hk crossing hF he hentry)).ne')
      ENNReal.ofReal_ne_top, one_smul]

theorem rawSwitching_integral (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (e : OccupationGap.Edge (Fin (k + 1))) (r : ℝ → ℝ) :
    (∫ x, r x ∂rawSwitching hk entry crossing e) =
      ∑ i, if cycleEdge hk i = e then r (switchPoint entry crossing i) else 0 := by
  unfold rawSwitching
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · intro i _
    split_ifs
    · exact integrable_dirac (by simp)
    · simp

/-- Every listed atom is counted once, including the closing jump. -/
theorem rawSwitching_test_sum (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (H : OccupationGap.Edge (Fin (k + 1)) → ℝ) (r : ℝ → ℝ) :
    (∑ e, H e * ∫ x, r x ∂rawSwitching hk entry crossing e) =
      ∑ i, H (cycleEdge hk i) * r (switchPoint entry crossing i) := by
  simp_rw [rawSwitching_integral, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

theorem rawSwitching_incoming (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (i : Fin (k + 1)) (r : ℝ → ℝ) :
    (∑ e, if e.val.2 = i then ∫ x, r x ∂rawSwitching hk entry crossing e else 0) =
      r (boundary entry crossing i) := by
  have hh := rawSwitching_test_sum hk entry crossing
    (fun e => if e.val.2 = i then 1 else 0) r
  change (∑ e, (if e.val.2 = i then 1 else 0) *
    ∫ x, r x ∂rawSwitching hk entry crossing e) =
      ∑ j : Fin (k + 1), (if destination j = i then 1 else 0) * r (switchPoint entry crossing j) at hh
  simp only [ite_mul, one_mul, zero_mul] at hh
  rw [hh, Fin.sum_univ_succ]
  change (if Fin.last k = i then r entry else 0) +
    (∑ j : Fin k, if j.castSucc = i then r (crossing j) else 0) = r (boundary entry crossing i)
  have hs := Fin.sum_univ_castSucc
    (fun j : Fin (k + 1) => if j = i then r (boundary entry crossing j) else 0)
  simp only [boundary_castSucc, boundary_last] at hs
  have hz : (∑ j : Fin (k + 1), if j = i then r (boundary entry crossing j) else 0) =
      r (boundary entry crossing i) := by simp
  rw [hz] at hs
  exact (add_comm _ _).trans hs.symm

theorem rawSwitching_outgoing (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (i : Fin (k + 1)) (r : ℝ → ℝ) :
    (∑ e, if e.val.1 = i then ∫ x, r x ∂rawSwitching hk entry crossing e else 0) =
      r (switchPoint entry crossing i) := by
  have hh := rawSwitching_test_sum hk entry crossing
    (fun e => if e.val.1 = i then 1 else 0) r
  change (∑ e, (if e.val.1 = i then 1 else 0) *
    ∫ x, r x ∂rawSwitching hk entry crossing e) =
      ∑ j : Fin (k + 1), (if j = i then 1 else 0) * r (switchPoint entry crossing j) at hh
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hh

theorem rawSwitching_mass (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ) :
    (∑ e, (rawSwitching hk entry crossing e).real univ) = (k : ℝ) + 1 := by
  have hh := rawSwitching_test_sum hk entry crossing (fun _ => 1) (fun _ => 1)
  simpa using hh

theorem rawSwitching_positive (hk : 0 < k) {entry : ℝ} (crossing : Fin k → ℝ)
    (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (e : OccupationGap.Edge (Fin (k + 1))) :
    ∀ᵐ x ∂rawSwitching hk entry crossing e, 0 < x := by
  unfold rawSwitching
  rw [ae_finsetSum_measure_iff]
  intro i _
  split_ifs
  · rw [ae_dirac_iff measurableSet_Ioi]
    refine Fin.cases he (fun j => ?_) i
    exact he.trans (hentry j)
  · simp

theorem switching_finite (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (e : OccupationGap.Edge (Fin (k + 1))) : IsFiniteMeasure (switching hk F entry crossing e) := by
  apply Measure.smul_finite
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (duration_pos hk crossing hF he hentry)).ne'

theorem switching_positive (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (e : OccupationGap.Edge (Fin (k + 1))) : ∀ᵐ x ∂switching hk F entry crossing e, 0 < x :=
  Measure.ae_smul_measure (rawSwitching_positive hk crossing he hentry e) _

/-- The normalized switching mass is exactly the `k+1` listed interventions
per reciprocal-flux duration. -/
theorem switching_mass (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    (∑ e, (switching hk F entry crossing e).real univ) =
      ((k : ℝ) + 1) / duration F entry crossing := by
  simp only [switching, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (duration_pos hk crossing hF he hentry).le]
  rw [← Finset.mul_sum, rawSwitching_mass]
  exact mul_comm _ _

/-- Each raw occupation has the outgoing-minus-incoming endpoint identity. -/
theorem rawOccupation_generator {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (i : Fin (k + 1)) (φ : CompactBalance.TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂rawOccupation F entry crossing i) =
      φ (switchPoint entry crossing i) - φ (boundary entry crossing i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact GreenOccupationIdentities.integral_generator_downward hF he
      (entry_le_boundary entry crossing hentry 0) φ
  · exact GreenOccupationIdentities.integral_generator_upward hF
      (boundary_pos crossing he hentry j.succ)
      (by simpa only [boundary_castSucc] using
        boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ j)) φ

theorem raw_satisfies (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    CompactBalance.Satisfies F (rawOccupation F entry crossing) (rawSwitching hk entry crossing) := by
  intro i φ
  unfold CompactBalance.labelBalance
  rw [rawOccupation_generator crossing hF he hentry hcross,
    rawSwitching_incoming, rawSwitching_outgoing]
  ring

/-- Simultaneous scalar normalization preserves each compact balance value. -/
theorem labelBalance_smul {Label : Type*} [Fintype Label] [DecidableEq Label]
    (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (c : ℝ≥0∞) (i : Label) (φ : ℝ → ℝ) :
    CompactBalance.labelBalance F (fun j => c • m j) (fun e => c • n e) i φ =
      c.toReal * CompactBalance.labelBalance F m n i φ := by
  have hi (p : Prop) [Decidable p] (x : ℝ) :
      (if p then c.toReal * x else 0) = c.toReal * (if p then x else 0) := by
    split_ifs <;> simp
  simp only [CompactBalance.labelBalance, integral_smul_measure, smul_eq_mul]
  simp_rw [hi, ← Finset.mul_sum]
  ring

theorem satisfies (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    CompactBalance.Satisfies F (occupation F entry crossing) (switching hk F entry crossing) := by
  intro i φ
  rw [show occupation F entry crossing = fun j =>
    (ENNReal.ofReal (duration F entry crossing))⁻¹ • rawOccupation F entry crossing j from rfl]
  rw [show switching hk F entry crossing = fun e =>
    (ENNReal.ofReal (duration F entry crossing))⁻¹ • rawSwitching hk entry crossing e from rfl]
  rw [labelBalance_smul, raw_satisfies hk crossing hF he hentry hcross i φ, mul_zero]

/-- The actual normalized vector is feasible in the Gamma-marginal class. -/
theorem gammaFeasible (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    StationaryAnchor.GammaFeasible F (occupation F entry crossing) (switching hk F entry crossing) :=
  ⟨occupation_sum hk crossing hF he hentry hcross, switching_finite hk crossing hF he hentry,
    switching_positive hk crossing he hentry, satisfies hk crossing hF he hentry hcross⟩

/-- Feasibility also holds in the original normalized compact-balanced class,
whose definition does not assume the Gamma marginal. -/
theorem feasible (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    BalancedOccupation.Feasible F (occupation F entry crossing) (switching hk F entry crossing) :=
  (BalancedOccupation.feasible_iff_gamma hF _ _).mpr (gammaFeasible hk crossing hF he hentry hcross)

end Switching.PathCycleOccupation
end
