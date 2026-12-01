import ItoPort.DelayedRenewalReward
import ItoPort.RenewalDelayedCount

/-!
# Delayed iid marked-cycle rewards at deterministic horizons

Mark zero records the entry delay and an integrable entry variation. Marks
one onward are iid cycle triples `(length, total reward, variation)` and are
independent of the entry mark. The length, reward and variation within a
cycle may be dependent. The actual earned reward is controlled through its
completed-cycle sum and the variation of its current partial cycle.
-/

noncomputable section
namespace ItoPort.IIDDelayedRenewalReward
open MeasureTheory ProbabilityTheory Set Filter RenewalMarkedSum DelayedRenewalReward
open scoped Topology BigOperators ENNReal

abbrev Mark := ℝ × ℝ × ℝ

variable {Ω : Type*}

def entry (X : ℕ → Ω → Mark) (ω : Ω) : ℝ := (X 0 ω).1
def entryVariation (X : ℕ → Ω → Mark) (ω : Ω) : ℝ := (X 0 ω).2.2
def length (X : ℕ → Ω → Mark) (n : ℕ) (ω : Ω) : ℝ := (X (n + 1) ω).1
def reward (X : ℕ → Ω → Mark) (n : ℕ) (ω : Ω) : ℝ := (X (n + 1) ω).2.1
def variation (X : ℕ → Ω → Mark) (n : ℕ) (ω : Ω) : ℝ := (X (n + 1) ω).2.2
def start (X : ℕ → Ω → Mark) : ℕ → Ω → ℝ :=
  RenewalDelayedCount.start (entry X) (length X)

theorem start_eq_prefix (X : ℕ → Ω → Mark) (n : ℕ) (ω : Ω) :
    start X n ω = (∑ k ∈ Finset.range (n + 1), X k ω).1 := by
  induction n with
  | zero => simp [start, entry, RenewalDelayedCount.start, RenewalCount.start]
  | succ n ih =>
    have he : start X (n + 1) ω = start X n ω + length X n ω := by
      dsimp [start, RenewalDelayedCount.start]
      rw [RenewalCount.start_succ]
      ring
    rw [he, ih, Finset.sum_range_succ (fun k => X k ω) (n + 1)]
    rfl

theorem start_monotone {X : ℕ → Ω → Mark} {ω : Ω}
    (hL : ∀ n, 0 ≤ length X n ω) : Monotone (fun n => start X n ω) := by
  intro i j hij
  have hh := RenewalCount.start_monotone hL hij
  change entry X ω + RenewalCount.start (length X) i ω ≤
    entry X ω + RenewalCount.start (length X) j ω
  linarith

theorem startedSum_before_entry {X : ℕ → Ω → Mark} {T : ℝ} {ω : Ω}
    (hL : ∀ n, 0 ≤ length X n ω) (hT : T < entry X ω) :
    startedSum (start X) (reward X) T ω = 0 := by
  have he n : started (start X n) (reward X n) T ω = 0 := by
    have hn : entry X ω ≤ start X n ω := by
      have hh : 0 ≤ RenewalCount.start (length X) n ω := Finset.sum_nonneg fun k _ => hL k
      change entry X ω ≤ entry X ω + RenewalCount.start (length X) n ω
      linarith
    simp only [started, ite_eq_right (not_le_of_gt (hT.trans_le hn))]
  simp only [startedSum, he, tsum_zero]

theorem startedSum_at_partial_cycle {X : ℕ → Ω → Mark} {T : ℝ} {ω : Ω} {n : ℕ}
    (hL : ∀ j, 0 ≤ length X j ω) (hn : start X n ω ≤ T) (hn1 : T < start X (n + 1) ω) :
    startedSum (start X) (reward X) T ω =
      (∑ j ∈ Finset.range n, reward X j ω) + reward X n ω := by
  have hmono := start_monotone hL
  have hs j : start X j ω ≤ T ↔ j < n + 1 := by
    constructor
    · intro hj
      by_contra hnot
      exact (not_le_of_gt (hn1.trans_le (hmono (Nat.le_of_not_gt hnot)))).elim hj
    · intro hj
      exact (hmono (Nat.le_of_lt_succ hj)).trans hn
  have he : startedSum (start X) (reward X) T ω = ∑ j ∈ Finset.range (n + 1), reward X j ω := by
    rw [startedSum, tsum_eq_sum (s := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [started, ite_eq_left ((hs j).mpr (Finset.mem_range.mp hj))]
    · intro j hj
      simp only [started, ite_eq_right (fun h => hj (Finset.mem_range.mpr ((hs j).mp h)))]
  rw [he, Finset.sum_range_succ]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Literal variation control of the actual cumulative reward. Before
entry there is only entry reward. Afterwards, subtracting the rewards of
the completed cycles leaves entry reward and one partial cycle. -/
structure PartialRewardBound (X : ℕ → Ω → Mark) (R : ℝ → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ T, 0 ≤ T → AEStronglyMeasurable (R T) μ
  segment : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ,
    (T < entry X ω ∧ |R T ω| ≤ entryVariation X ω) ∨
      ∃ n, start X n ω ≤ T ∧ T < start X (n + 1) ω ∧
        |R T ω - ∑ j ∈ Finset.range n, reward X j ω| ≤
          entryVariation X ω + variation X n ω

theorem partial_remainder_bound {X : ℕ → Ω → Mark} {R : ℝ → Ω → ℝ}
    (hR : PartialRewardBound X R μ)
    (hL : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ length X n ω)
    (hV : ∀ᵐ ω ∂μ, ∀ n, |reward X n ω| ≤ variation X n ω)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂μ, |R T ω - startedSum (start X) (reward X) T ω| ≤ entryVariation X ω ∨
      ∃ n, start X n ω ≤ T ∧
        |R T ω - startedSum (start X) (reward X) T ω| ≤
          entryVariation X ω + 2 * variation X n ω := by
  filter_upwards [hR.segment T hT, hL, hV] with ω hr hl hv
  rcases hr with ⟨hb, hr⟩ | ⟨n, hn, hn1, hr⟩
  · left
    simpa only [startedSum_before_entry hl hb, sub_zero] using hr
  · refine Or.inr ⟨n, hn, ?_⟩
    rw [startedSum_at_partial_cycle hl hn hn1]
    have he : R T ω - ((∑ j ∈ Finset.range n, reward X j ω) + reward X n ω) =
        (R T ω - ∑ j ∈ Finset.range n, reward X j ω) - reward X n ω := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hv n])

/-- Independence of the entire current mark from its actual delayed
start follows from independence of finite past marks. -/
theorem start_indep_mark {X : ℕ → Ω → Mark} (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (n : ℕ) : IndepFun (start X n) (X (n + 1)) μ := by
  have hi := (hind.indepFun_sum_range_succ hX (n + 1)).comp measurable_fst measurable_id
  have he : (fun ω => (∑ k ∈ Finset.range (n + 1), X k ω).1) = start X n :=
    funext fun ω => (start_eq_prefix X n ω).symm
  simpa only [Function.comp_def, Finset.sum_apply, he, id_eq] using hi

/-- Delayed iid renewal reward theorem at deterministic real horizons.
Finite-horizon reward integrability, the renewal-count limit, and the
unfinished-cycle expectation estimate are conclusions of the proof.
Only entry/cycle moments, actual iid marked cycles, and the literal
partial-cycle variation model are inputs. -/
theorem expected_reward_tendsto [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Mark} {R : ℝ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X (n + 1)) (X 1) μ μ)
    (hD : Integrable (entry X) μ) (hDn : ∀ᵐ ω ∂μ, 0 ≤ entry X ω)
    (hW : Integrable (entryVariation X) μ)
    (hL : Integrable (length X 0) μ) (hLn : ∀ᵐ ω ∂μ, 0 ≤ length X 0 ω)
    (hmean : 0 < ∫ ω, length X 0 ω ∂μ)
    (hV : Integrable (variation X 0) μ)
    (hbound : ∀ᵐ ω ∂μ, |reward X 0 ω| ≤ variation X 0 ω)
    (hR : PartialRewardBound X R μ) :
    (∀ T, 0 ≤ T → Integrable (R T) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, R T ω ∂μ) / T) atTop
        (𝓝 ((∫ ω, reward X 0 ω ∂μ) / (∫ ω, length X 0 ω ∂μ))) := by
  have hDm : Measurable (entry X) := (hX 0).fst
  have hLm n : Measurable (length X n) := (hX (n + 1)).fst
  have hYm n : Measurable (reward X n) := (hX (n + 1)).snd.fst
  have hVm n : Measurable (variation X n) := (hX (n + 1)).snd.snd
  have hSm n : Measurable (start X n) := RenewalDelayedCount.measurable_start hDm hLm n
  have hLi n : IndepFun (start X n) (length X n) μ :=
    (start_indep_mark hX hind n).comp measurable_id measurable_fst
  have hYi n : IndepFun (start X n) (reward X n) μ :=
    (start_indep_mark hX hind n).comp measurable_id measurable_snd.fst
  have hVi n : IndepFun (start X n) (variation X n) μ :=
    (start_indep_mark hX hind n).comp measurable_id measurable_snd.snd
  have hLd n : IdentDistrib (length X n) (length X 0) μ μ := (hid n).comp measurable_fst
  have hYd n : IdentDistrib (reward X n) (reward X 0) μ μ := (hid n).comp measurable_snd.fst
  have hVd n : IdentDistrib (variation X n) (variation X 0) μ μ := (hid n).comp measurable_snd.snd
  have hY : Integrable (reward X 0) μ := hV.mono' (hYm 0).aestronglyMeasurable
    (hbound.mono fun _ hh => by simpa only [Real.norm_eq_abs] using hh)
  have hnon n : ∀ᵐ ω ∂μ, 0 ≤ length X n ω :=
    (hLd n).symm.ae_snd measurableSet_Ici hLn
  have hpred : MeasurableSet {z : Mark | |z.2.1| ≤ z.2.2} := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using measurableSet_le
      (measurable_norm.comp (show Measurable (fun z : Mark => z.2.1) from measurable_snd.fst))
      (show Measurable (fun z : Mark => z.2.2) from measurable_snd.snd)
  have hbn n : ∀ᵐ ω ∂μ, |reward X n ω| ≤ variation X n ω :=
    (hid n).symm.ae_snd hpred hbound
  have hcount (T : ℝ) (hT : 0 ≤ T) := RenewalDelayedCount.count_finite_integrable
    hDm hLm hLi hLd hL hDn hnon hT hmean
  have hlim := RenewalDelayedCount.expected_count_div_tendsto
    hDm hLm hLi hLd hL hDn hnon hD hmean
  have hr := expected_reward_tendsto_of_count hSm hY hYi hYd hVm hV hVi hVd
    (fun T hT => (hcount T hT).2)
    (fun T hT => (hcount T hT).1.mono fun _ hf => RenewalDelayedCount.count_hasSum hf)
    hW hR.measurable
    (partial_remainder_bound hR (ae_all_iff.mpr hnon) (ae_all_iff.mpr hbn)) hlim
  simpa only [div_eq_mul_inv, one_mul] using hr

end ItoPort.IIDDelayedRenewalReward
