import ItoPort.CIRIntegrableIndependentLegs
import ItoPort.BlockedIndependentMarks

/-!
# Actual finite periodic CIR occupation cycles

A finite positive target list and a finite list of continuous Gamma-integrable
sources define the original sequential hitting times and literal leg marks.
Their finite blocks are actual iid cycle marks, independent of the retained
entry mark. The signed and absolute occupation moments are finite sums of
proved Green means. No iid, return-time, or reward-moment premise is assumed.
-/

noncomputable section
namespace ItoPort.CIRPeriodicCycleMarks
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BigOperators
open CIRIntegrableRegenerativeMarks CIRIntegrableIndependentLegs

/-- A concrete position in the finite target/source cycle. -/
def slot {m : ℕ} (hm : 0 < m) (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt n hm⟩

@[simp] theorem slot_fin {m : ℕ} (hm : 0 < m) (i : Fin m) : slot hm i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem slot_periodic {m : ℕ} (hm : 0 < m) (n k : ℕ) :
    slot hm (m * n + k) = slot hm k := by
  apply Fin.ext
  simp [slot, Nat.add_mod]

def targets {m : ℕ} (hm : 0 < m) (level : Fin m → ℝ) (n : ℕ) : ℝ := level (slot hm n)

def sources {m : ℕ} (hm : 0 < m) (entry : ℝ → ℝ) (f : Fin m → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => entry
  | n + 1 => f (slot hm n)

theorem targets_positive {m : ℕ} (hm : 0 < m) {level : Fin m → ℝ}
    (hl : ∀ i, 0 < level i) (n : ℕ) : 0 < targets hm level n := hl _

theorem sources_continuous {m : ℕ} (hm : 0 < m) {entry : ℝ → ℝ} {f : Fin m → ℝ → ℝ}
    (he : Continuous entry) (hf : ∀ i, Continuous (f i)) :
    ∀ n, Continuous (sources hm entry f n)
  | 0 => he
  | n + 1 => hf (slot hm n)

theorem sources_integrable {F : ℝ} {m : ℕ} (hm : 0 < m)
    {entry : ℝ → ℝ} {f : Fin m → ℝ → ℝ}
    (he : Integrable entry (GammaMeasure.law F))
    (hf : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    ∀ n, Integrable (sources hm entry f n) (GammaMeasure.law F)
  | 0 => he
  | n + 1 => hf (slot hm n)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {m : ℕ} (hm : 0 < m) (level : Fin m → ℝ) (entry : ℝ → ℝ) (f : Fin m → ℝ → ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "L" => leg hBF hcont hnull F x hF hx (targets hm level) (sources hm entry f)

/-- Entry followed by actual complete cycles of exactly `m` target legs. -/
def cycles : ℕ → Ω → Mark := BlockedIndependentMarks.block m L

/-- Each cycle is literally the sum of the completed marks on the actual
sequential hitting intervals; zero and simultaneous first hits are retained. -/
theorem cycles_succ (n : ℕ) (ω : Ω) :
    cycles hBF hcont hnull F x hF hx hm level entry f (n + 1) ω =
      ∑ i : Fin m, L (m * n + i.val + 1) ω := rfl

/-- The full block duration is exactly the elapsed time between the two
actual regeneration hits, with no independent renewal clock substituted. -/
theorem cycle_length_eq (n : ℕ) (ω : Ω) :
    (cycles hBF hcont hnull F x hF hx hm level entry f (n + 1) ω).1 =
      StoppingTimeFiniteMean.realTime
        (ThresholdHittingPolicy.times (S).process (targets hm level) (m * (n + 1) + 1)) ω -
      StoppingTimeFiniteMean.realTime
        (ThresholdHittingPolicy.times (S).process (targets hm level) (m * n + 1)) ω := by
  let t (k : ℕ) := StoppingTimeFiniteMean.realTime
    (ThresholdHittingPolicy.times (S).process (targets hm level) (m * n + k + 1)) ω
  have ht : (∑ i : Fin m, (t (i.val + 1) - t i.val)) = t m - t 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => t (k + 1) - t k) m]
    exact Finset.sum_range_sub t m
  simp only [cycles, BlockedIndependentMarks.block, Prod.fst_sum, leg, mark]
  convert ht using 1

theorem cycles_measurable (he : Continuous entry) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    Measurable (cycles hBF hcont hnull F x hF hx hm level entry f n) :=
  BlockedIndependentMarks.block_measurable m
    (leg_measurable hBF hcont hnull F x hF hx (targets hm level) (sources hm entry f)
      (sources_continuous hm he hf)) n

theorem cycles_iIndepFun (hl : ∀ i, 0 < level i)
    (he : Continuous entry) (hf : ∀ i, Continuous (f i)) :
    iIndepFun (cycles hBF hcont hnull F x hF hx hm level entry f) μ :=
  BlockedIndependentMarks.block_iIndepFun m
    (leg_measurable hBF hcont hnull F x hF hx (targets hm level) (sources hm entry f)
      (sources_continuous hm he hf))
    (legs_iIndepFun hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
      (sources hm entry f) (sources_continuous hm he hf))

theorem cycles_identDistrib (hl : ∀ i, 0 < level i)
    (he : Continuous entry) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    IdentDistrib (cycles hBF hcont hnull F x hF hx hm level entry f (n + 1))
      (cycles hBF hcont hnull F x hF hx hm level entry f 1) μ μ := by
  have hp (k : ℕ) (i : Fin m) : IdentDistrib (L (m * k + i.val + 1)) (L (i.val + 1)) μ μ := by
    have h1 := leg_hasLaw hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
      (sources hm entry f) (sources_continuous hm he hf) (m * k + i.val)
    have h2 := leg_hasLaw hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
      (sources hm entry f) (sources_continuous hm he hf) i.val
    have heq : canonicalMarkLaw F (targets hm level (m * k + i.val)) hF
        (targets_positive hm hl (m * k + i.val)) (targets hm level (m * k + i.val + 1))
        (sources hm entry f (m * k + i.val + 1)) =
      canonicalMarkLaw F (targets hm level i.val) hF (targets_positive hm hl i.val)
        (targets hm level (i.val + 1)) (sources hm entry f (i.val + 1)) := by
      simp only [targets, sources, Nat.add_assoc, slot_periodic]
    exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans (heq.trans h2.map_eq.symm)⟩
  exact BlockedIndependentMarks.block_identDistrib m
    (leg_measurable hBF hcont hnull F x hF hx (targets hm level) (sources hm entry f)
      (sources_continuous hm he hf))
    (legs_iIndepFun hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
      (sources hm entry f) (sources_continuous hm he hf)) hp n

theorem cycles_integrable (hl : ∀ i, 0 < level i)
    (he : Continuous entry) (hf : ∀ i, Continuous (f i))
    (hie : Integrable entry (GammaMeasure.law F))
    (hif : ∀ i, Integrable (f i) (GammaMeasure.law F)) (n : ℕ) :
    Integrable (cycles hBF hcont hnull F x hF hx hm level entry f n) μ := by
  have hi k := leg_integrable hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
    (sources hm entry f) (sources_continuous hm he hf) (sources_integrable hm hie hif) k
  cases n with
  | zero => exact hi 0
  | succ n =>
    change Integrable (fun ω => ∑ i : Fin m, L (m * n + i.val + 1) ω) μ
    exact integrable_finsetSum Finset.univ (fun (i : Fin m) _ => hi (m * n + i.val + 1))

/-- The first full cycle has the actual per-leg Green means in all three
coordinates. The absolute-source Green sum gives a genuine variation moment. -/
theorem cycle_means (hl : ∀ i, 0 < level i)
    (he : Continuous entry) (hf : ∀ i, Continuous (f i))
    (hie : Integrable entry (GammaMeasure.law F))
    (hif : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    (∫ ω, (cycles hBF hcont hnull F x hF hx hm level entry f 1 ω).1 ∂μ) =
        ∑ i : Fin m, ActualCIRHittingMean.greenMean F (level i) (level (slot hm (i.val + 1))) ∧
      (∫ ω, (cycles hBF hcont hnull F x hF hx hm level entry f 1 ω).2.1 ∂μ) =
        ∑ i : Fin m, CIRIntegrableFirstHitMarks.greenReward F (level i)
          (level (slot hm (i.val + 1))) (f i) ∧
      (∫ ω, (cycles hBF hcont hnull F x hF hx hm level entry f 1 ω).2.2 ∂μ) =
        ∑ i : Fin m, CIRIntegrableFirstHitMarks.greenReward F (level i)
          (level (slot hm (i.val + 1))) (fun y => |f i y|) := by
  have hi k := leg_integrable hBF hcont hnull F x hF hx (targets hm level) (targets_positive hm hl)
    (sources hm entry f) (sources_continuous hm he hf) (sources_integrable hm hie hif) k
  have hg (i : Fin m) := leg_means hBF hcont hnull F x hF hx
    (targets hm level) (targets_positive hm hl) (sources hm entry f)
    (sources_continuous hm he hf) (sources_integrable hm hie hif) i.val
  simp only [cycles, BlockedIndependentMarks.block, mul_zero, zero_add,
    Prod.fst_sum, Prod.snd_sum]
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hi (i.val + 1)).fst)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [targets, sources, slot_fin] using (hg i).1
  · constructor
    · rw [integral_finsetSum _ (fun i _ => (hi (i.val + 1)).snd.fst)]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [targets, sources, slot_fin] using (hg i).2.1
    · rw [integral_finsetSum _ (fun i _ => (hi (i.val + 1)).snd.snd)]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [targets, sources, slot_fin] using (hg i).2.2

/-- Every actual block has nonnegative duration and a genuine absolute
occupation bound. This does not require a nondegenerate target cycle. -/
theorem cycles_properties (hl : ∀ i, 0 < level i)
    (he : Continuous entry) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ (cycles hBF hcont hnull F x hF hx hm level entry f n ω).1 ∧
      |(cycles hBF hcont hnull F x hF hx hm level entry f n ω).2.1| ≤
        (cycles hBF hcont hnull F x hF hx hm level entry f n ω).2.2 := by
  have hp k := leg_properties hBF hcont hnull F x hF hx
    (targets hm level) (targets_positive hm hl) (sources hm entry f)
    (sources_continuous hm he hf) k
  cases n with
  | zero => exact hp 0
  | succ n =>
    filter_upwards [ae_all_iff.mpr hp] with ω hω
    simp only [cycles, BlockedIndependentMarks.block, Prod.fst_sum, Prod.snd_sum]
    refine ⟨Finset.sum_nonneg fun i _ => (hω (m * n + i.val + 1)).1, ?_⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (hω (m * n + i.val + 1)).2)

/-- The actual return time at every cycle start is finite and attains the
same prescribed entry level; the sentinel zero is not substituted for entry. -/
theorem regeneration_state (hl : ∀ i, 0 < level i) (n : ℕ) :
    (∀ᵐ ω ∂μ, ThresholdHittingPolicy.times (S).process (targets hm level) (m * n + 1) ω ≠ ⊤) ∧
      (∀ᵐ ω ∂μ, (S).process
        (BrownianStoppingRestartAE.finiteTime
          (ThresholdHittingPolicy.times (S).process (targets hm level) (m * n + 1)) ω) ω =
        level (slot hm 0)) := by
  refine ⟨CIRRegenerativeTimes.times_finite hBF hcont hnull F x hF hx
    (targets hm level) (targets_positive hm hl) (m * n + 1), ?_⟩
  have hh := CIRRegenerativeTimes.state_at_times hBF hcont hnull F x hF hx
    (targets hm level) (targets_positive hm hl) (m * n)
  have hs : slot hm (m * n) = slot hm 0 := by
    simpa only [Nat.add_zero] using slot_periodic hm n 0
  simpa only [targets, hs] using hh

end ItoPort.CIRPeriodicCycleMarks
