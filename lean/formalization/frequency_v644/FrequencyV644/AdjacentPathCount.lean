import FrequencyV644.AdjacentBoundaryBits
import FrequencyV644.BinaryEventClock

/-!
# Counting the actual switches of a separated finite chain

At the chain's indexed times we track the number of switches already assigned
to each binary band. During a holding interval, strict continuation excludes
every active binary target. At its terminal point precisely one binary target
is hit, and the index of that band alone advances. This includes the first
hit when it occurs at time zero.
-/

noncomputable section
namespace ItoPort.AdjacentPathCount

open MeasureTheory Set
open scoped NNReal BigOperators
open AdjacentBoundaryBits

variable {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → ℝ}
variable (u w : Fin N → ℝ) (j : Fin (N + 1))
variable (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
variable (hcont : ∀ ω, Continuous (fun t => X t ω))
variable {ω : Ω} (hinit : FiniteChainHysteresis.ContinuationClosed u w j (X 0 ω))

local notation "chain" => FiniteChainHysteresis.times X u w (fun _ => j)
local notation "mode" => FiniteChainHysteresis.labels X u w (fun _ => j)
local notation "clock" => fun (r : Fin N) => HysteresisPolicy.times X (u r) (w r) (bit j r)

include hsep hband hcont in
private theorem chain_next_le_clock
    {n m : ℕ} {r : Fin N}
    (hphase : HysteresisPolicy.phase (bit j r) m = bit (mode n ω) r)
    (hstart : chain n ω ≤ clock r (m + 1) ω) :
    chain (n + 1) ω ≤ clock r (m + 1) ω := by
  apply le_of_not_gt
  intro hearly
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hearly)
  rw [← hs] at hearly hstart
  have hopen := FiniteChainHysteresis.continuation_before_nextTime u w
    (mode n) hcont hstart hearly
  have hstate := HysteresisPolicy.state_at_switch (u r) (w r) (bit j r) hcont hs.symm
  exact boundary_ne_of_open hsep hband hopen r (by
    simpa only [HysteresisPolicy.target, hphase, boundary] using hstate)

include hsep hband hcont hinit in
private theorem prefix_counters (n : ℕ) {t : ℝ≥0}
    (ht : chain n ω = (t : WithTop ℝ≥0)) :
    ∃ k : Fin N → ℕ, (∑ r, k r) = n ∧ ∀ r,
      HysteresisPolicy.phase (bit j r) (k r) = bit (mode n ω) r ∧
      clock r (k r) ω ≤ (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) ≤ clock r (k r + 1) ω := by
  classical
  induction n generalizing t with
  | zero =>
    have htz : t = 0 := WithTop.coe_injective ht.symm
    subst t
    refine ⟨fun _ => 0, by simp, fun r => ⟨rfl, le_rfl, ?_⟩⟩
    exact HysteresisPolicy.times_mono (u r) (w r) (bit j r) ω (Nat.zero_le 1)
  | succ n ih =>
    obtain ⟨a, ha, hat⟩ := FiniteChainHysteresis.finite_predecessor u w (fun _ => j) ht
    obtain ⟨k, hsum, h⟩ := ih ha
    have hnext (r : Fin N) : (t : WithTop ℝ≥0) ≤ clock r (k r + 1) ω := by
      rw [← ht]
      exact chain_next_le_clock u w j hsep hband hcont (h r).1 (ha ▸ (h r).2.2)
    have htransition := FiniteChainHysteresis.switch_adjacent u w (fun _ => j)
      hsep hband hcont hinit ht
    obtain ⟨e, hpoint, hflip, hother⟩ := switch_bits hsep hband htransition
    have hhit : clock e (k e + 1) ω = (t : WithTop ℝ≥0) := by
      apply le_antisymm _ (hnext e)
      exact BinaryEventClock.next_le_of_hit (u e) (w e) (bit j e)
        ((h e).2.1.trans (WithTop.coe_le_coe.mpr hat)) (by
          simpa only [HysteresisPolicy.target, (h e).1, boundary] using hpoint)
    refine ⟨fun r => k r + if r = e then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hsum]
    · intro r
      by_cases hre : r = e
      · subst r
        simp only [ite_true]
        refine ⟨?_, hhit.le, (HysteresisPolicy.next_switch_gt (hband e) (bit j e) hcont hhit).le⟩
        rw [HysteresisPolicy.phase_succ, (h e).1, hflip]
      · simp only [hre, ite_false, Nat.add_zero]
        exact ⟨(h r).1.trans (hother r hre).2.symm,
          (h r).2.1.trans (WithTop.coe_le_coe.mpr hat), hnext r⟩

include hsep hband hcont hinit in
/-- The original indexed count of the recursive policy equals the sum of the
indexed counts of all binary bands from their prescribed initial bits. -/
theorem count_eq_sum (T : ℝ≥0) :
    SwitchingCount.count chain T ω =
      ∑ r : Fin N, SwitchingCount.count
        (HysteresisPolicy.times X (u r) (w r) (decide (r.val < j.val))) T ω := by
  let n := SwitchingCount.count chain T ω
  have hm : Monotone (fun k : ℕ => chain (k + 1) ω) :=
    fun _ _ h => FiniteChainHysteresis.times_mono u w (fun _ => j) ω (Nat.add_le_add_right h 1)
  have hn := FiniteChainHysteresis.noAccumulation u w (fun _ => j) hsep hband hcont hinit
  have hstart : chain n ω ≤ (T : WithTop ℝ≥0) := by
    by_cases hz : n = 0
    · rw [hz, FiniteChainHysteresis.times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : n ∈ SwitchingCount.indices chain T ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn T]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hstart)
  obtain ⟨k, hsum, h⟩ := prefix_counters u w j hsep hband hcont hinit n ha.symm
  calc
    _ = ∑ r, k r := hsum.symm
    _ = _ := Finset.sum_congr rfl fun r _ => by
      apply Eq.symm
      apply BinaryEventClock.count_eq_of_between (hband r) (bit j r) hcont
      · exact (h r).2.1.trans (ha ▸ hstart)
      · exact (SwitchingLabel.next_time_gt hm hn T).trans_le
          (chain_next_le_clock u w j hsep hband hcont (h r).1 (ha ▸ (h r).2.2))

end ItoPort.AdjacentPathCount
