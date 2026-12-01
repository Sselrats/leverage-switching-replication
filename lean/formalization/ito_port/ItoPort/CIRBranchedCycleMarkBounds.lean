import ItoPort.CIRBranchedCycleMarkedMoments

/-! Genuine positivity and variation bounds for the charged branch-cycle
marks. In particular, positive mean duration is a conclusion of the actual
interior start and finite first exit, not a renewal premise. -/
noncomputable section
namespace ItoPort.CIRBranchedCycleMarkBounds
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedCycleRewards CIRBranchedCycleMarkedMoments
open scoped NNReal

variable {Ω : Type*}

theorem firstMark_abs_le {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (fun t => X t ω))
    (gamma z beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    (cL cU : ℕ) (cost : ℝ) (ω : Ω) (hR : returnTime X gamma z beta dL dU ω ≠ ⊤) :
    |(fromMark X gamma z beta dL dU f cL cU cost (fun _ => (0 : ℝ≥0)) ω).2.1| ≤
      (fromMark X gamma z beta dL dU f cL cU cost (fun _ => (0 : ℝ≥0)) ω).2.2 := by
  let N := branchCount (lowerEvent X gamma beta) cL cU ω
  have hN : 0 ≤ N := branchCount_nonneg _ _ _ _
  have hV := CIRBranchedCycleVariation.reward_abs_le hX gamma z beta dL dU
    (f 0) (f 1) (f 2) (f 3) (f 4) (hf 1) (hf 2) (hf 3) (hf 4) ω hR
  change |fromReward X gamma z beta dL dU f (fun _ => (0 : ℝ≥0)) ω - cost*N| ≤
    fromReward X gamma z beta dL dU (fun i y => |f i y|) (fun _ => (0 : ℝ≥0)) ω + |cost| * N
  rw [fromReward_zero, fromReward_zero]
  have ht : |reward X gamma z beta dL dU (f 0) (f 1) (f 2) (f 3) (f 4) ω - cost*N| ≤
      |reward X gamma z beta dL dU (f 0) (f 1) (f 2) (f 3) (f 4) ω| + |cost*N| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (reward X gamma z beta dL dU (f 0) (f 1) (f 2) (f 3) (f 4) ω) (-(cost*N))
  exact ht.trans (add_le_add hV (by rw [abs_mul, abs_of_nonneg hN]))

theorem firstMark_variation_nonneg {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (gamma z beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    (cL cU : ℕ) (cost : ℝ) (ω : Ω) (hR : returnTime X gamma z beta dL dU ω ≠ ⊤) :
    0 ≤ (fromMark X gamma z beta dL dU f cL cU cost (fun _ => (0 : ℝ≥0)) ω).2.2 :=
  (abs_nonneg _).trans (firstMark_abs_le hX gamma z beta dL dU f hf cL cU cost ω hR)

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < beta)
local notation "hz" => lt_trans hg hgz
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
include hzb

/-- An interior start cannot exit at time zero, and the complete cycle ends
no earlier than this genuine first exit. -/
theorem duration_pos_ae (dL dU : ℝ) (hdL : 0 < dL) (hdU : 0 < dU) :
    ∀ᵐ ω ∂μ, 0 < StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) ω := by
  filter_upwards [return_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb dL dU hdL hdU,
    exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb] with ω hR hE
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hR.1
  have hle : exitTime (S).process gamma beta ω ≤ returnTime (S).process gamma z beta dL dU ω :=
    (exit_le_waypoint (S).process gamma beta dL dU ω).trans
      (waypoint_le_return (S).process gamma z beta dL dU ω)
  have hp : r ≠ 0 := by
    intro hr0
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hE.1
    have htr : t ≤ r := WithTop.coe_le_coe.mp (by simpa only [← ht, ← hr] using hle)
    have ht0 : t = 0 := le_antisymm (by simpa only [hr0] using htr) bot_le
    have he : exitTime (S).process gamma beta ω = 0 := by
      rw [← ht, ht0, WithTop.coe_zero]
    have hs : (S).process (BrownianStoppingRestartAE.finiteTime
        (exitTime (S).process gamma beta) ω) ω = z := by
      change (S).process ((exitTime (S).process gamma beta ω).untopD 0) ω = z
      rw [he]
      exact (S).initial ω
    rcases hE.2 with h | h
    · exact (ne_of_gt hgz) (hs.symm.trans h)
    · exact (ne_of_lt hzb) (hs.symm.trans h)
  change 0 < (((returnTime (S).process gamma z beta dL dU ω).untopD 0 : ℝ≥0) : ℝ)
  rw [← hr, WithTop.untopD_coe]
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)

/-- Strictly positive actual mean duration for every positive branch waypoint. -/
theorem mean_duration_pos (dL dU : ℝ) (hdL : 0 < dL) (hdU : 0 < dU) :
    0 < ∫ ω, StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) ω ∂μ := by
  have hp := duration_pos_ae hBF hcont hnull F gamma z beta hF hg hgz hzb dL dU hdL hdU
  have hn := hp.mono fun _ h => h.le
  have hi := (CIRBranchedCycleMeans.duration_mean hBF hcont hnull F gamma z beta hF hg hgz hzb
    dL dU hdL hdU).1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨ω, hpos, hzero⟩ := (hp.and hzero).exists
  change StoppingTimeFiniteMean.realTime (returnTime (S).process gamma z beta dL dU) ω = 0 at hzero
  exact (ne_of_gt hpos) hzero

end Actual
end ItoPort.CIRBranchedCycleMarkBounds
