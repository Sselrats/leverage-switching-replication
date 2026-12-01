import ItoPort.CIRBranchedIndependentMarks
import ItoPort.CIRBranchedCycleMarkBounds
import ItoPort.RenewalCountLimit

/-! The actual branch-cycle clock diverges. This follows from actual iid
positive integrable lengths and the proved finite renewal count, without a
nonaccumulation or clock-divergence premise. -/
noncomputable section
namespace ItoPort.CIRBranchedClock
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedRegeneration CIRBranchedIndependentMarks
open CIRBranchedCycleMarkedMoments
open scoped NNReal Topology

/-- The finite representative of the actual nth completed return. -/
def clock {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (times X gamma z beta dL dU n ω).untopD 0

theorem clock_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ) (ω : Ω)
    (hfin : ∀ n, times X gamma z beta dL dU n ω ≠ ⊤) :
    Monotone (fun n => clock X gamma z beta dL dU n ω) := by
  intro n m hnm
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (hfin n)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hfin m)
  change (times X gamma z beta dL dU n ω).untopD 0 ≤ (times X gamma z beta dL dU m ω).untopD 0
  rw [← hs, ← ht, WithTop.untopD_coe, WithTop.untopD_coe]
  exact WithTop.coe_le_coe.mp (by simpa only [← hs, ← ht] using times_mono X gamma z beta dL dU ω hnm)

/-- Cumulative mark lengths telescope to the original real clock, pointwise. -/
theorem prefix_length_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ)
    (f : Sources) (cL cU : ℕ) (cost : ℝ) (n : ℕ) (ω : Ω) :
    RenewalCount.start (fun k ω => (marks X gamma z beta dL dU f cL cU cost k ω).1) n ω =
      (clock X gamma z beta dL dU n ω : ℝ) := by
  induction n with
  | zero => simp [RenewalCount.start, clock]
  | succ n ih =>
    rw [RenewalCount.start_succ, ih]
    change (clock X gamma z beta dL dU n ω : ℝ) +
      ((clock X gamma z beta dL dU (n+1) ω : ℝ) - (clock X gamma z beta dL dU n ω : ℝ)) = _
    ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F z : ℝ) (hF : 1 < F) (hz : 0 < z)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz

/-- Actual raw cycle clocks are monotone and exceed every finite horizon on
one common probability-one event, including the entrance-boundary case. -/
theorem unbounded (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU) :
    ∀ᵐ ω ∂μ, Monotone (fun n => clock (S).process gamma z beta dL dU n ω) ∧
      ∀ T : ℝ≥0, ∃ n, T < clock (S).process gamma z beta dL dU n ω := by
  let f : Sources := fun _ _ => 0
  have hf : ∀ i, Continuous (f i) := fun _ => continuous_const
  have hi : ∀ i, Integrable (f i) (GammaMeasure.law F) := fun _ => integrable_zero _ _ _
  let M := marks (S).process gamma z beta dL dU f 0 0 0
  let L := fun n ω => (M n ω).1
  have hLm : ∀ n, Measurable (L n) := fun n =>
    (marks_measurable hBF hcont hnull F z hF hz gamma beta dL dU f hf 0 0 0 n).fst
  have hLi : iIndepFun L μ :=
    (marks_iIndepFun hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf 0 0 0).comp
      (fun _ v => v.1) (fun _ => measurable_fst)
  have hLd : ∀ n, IdentDistrib (L n) (L 0) μ μ := fun n =>
    (marks_identDistrib hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf 0 0 0 n).comp
      measurable_fst
  have hLint : Integrable (L 0) μ :=
    (marks_integrable hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf hi 0 0 0 0).fst
  have hfin : ∀ᵐ ω ∂μ, ∀ n, times (S).process gamma z beta dL dU n ω ≠ ⊤ :=
    ae_all_iff.mpr fun n => (times_finite_state hBF hcont hnull F z hF hz
      gamma beta dL dU hg hgz hzb hdL hdU n).mono fun _ h => h.1
  have hLn (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ L n ω := by
    filter_upwards [hfin] with ω hω
    change 0 ≤ (clock (S).process gamma z beta dL dU (n+1) ω : ℝ) -
      (clock (S).process gamma z beta dL dU n ω : ℝ)
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr
      (clock_mono (S).process gamma z beta dL dU ω hω (Nat.le_succ n)))
  have hmean : 0 < ∫ ω, L 0 ω ∂μ := by
    have he : L 0 = StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) := by
      funext ω
      change StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) ω - 0 = _
      exact sub_zero _
    rw [he]
    rcases hg.eq_or_lt with rfl | hg
    · exact CIRBranchedEntranceMarks.mean_duration_pos hBF hcont hnull F z beta hF hz hzb dL dU hdU
    · exact CIRBranchedCycleMarkBounds.mean_duration_pos hBF hcont hnull F gamma z beta hF hg hgz hzb dL dU hdL hdU
  have hc := (RenewalCountLimit.iid_expected_count_div_tendsto hLm hLi hLd hLint hLn hmean).1
  have hcount : ∀ᵐ ω ∂μ, ∀ N : ℕ, (RenewalCount.indices L N ω).Finite :=
    ae_all_iff.mpr fun N => (hc N (Nat.cast_nonneg N)).1
  filter_upwards [hfin, hcount] with ω hfinit hfinite
  refine ⟨clock_mono (S).process gamma z beta dL dU ω hfinit, ?_⟩
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨n, hn⟩ := (hfinite N).exists_notMem
  have hgt : (N : ℝ) < (clock (S).process gamma z beta dL dU n ω : ℝ) := by
    apply lt_of_not_ge
    intro hle
    apply hn
    change RenewalCount.start L n ω ≤ (N : ℝ)
    exact (prefix_length_eq (S).process gamma z beta dL dU f 0 0 0 n ω).trans_le hle
  exact ⟨n, NNReal.coe_lt_coe.mp (hN.trans_lt hgt)⟩

theorem clock_tendsto (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => clock (S).process gamma z beta dL dU n ω) atTop atTop :=
  (unbounded hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU).mono fun _ h =>
    h.1.tendsto_atTop_atTop (fun T => (h.2 T).imp fun _ hn => hn.le)

end ItoPort.CIRBranchedClock
