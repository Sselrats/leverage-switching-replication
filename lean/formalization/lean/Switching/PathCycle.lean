import Switching.CycleNumerator
import Switching.FiniteMenuThreshold

/-!
# Realizing an indexed path as an analytic improving-cycle expression

The abstract inductive `CostPath` is realized by actual consecutive vertices.
This preserves its edge count and cost sum exactly, so its strict surplus
can be used in `CycleNumerator` without assuming an unrelated edge family.
The result concerns an explicit integral ratio. A CIR regenerative-policy
realization and its stochastic reward identity are not proved here.
-/

noncomputable section

namespace Switching.PathCycle

open Set MeasureTheory
open scoped BigOperators

/-- The inductively recorded costs come from an actual anchored vertex sequence. -/
theorem vertices_of_costPath {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hp : PathCertificate.CostPath c b k s) :
    ∃ v : ℕ → ℕ, v 0 = 0 ∧ v k = b ∧
      (∀ h, h < k → v h < v (h + 1)) ∧
      (∀ h, h ≤ k → v h ≤ b) ∧
      (∑ h ∈ Finset.range k, c (v h) (v (h + 1))) = s := by
  induction hp with
  | zero => exact ⟨fun _ => 0, rfl, rfl, by simp, by simp, by simp⟩
  | @step a b k s hab hp ih =>
    obtain ⟨v, hzero, hend, hstep, hbound, hsum⟩ := ih
    let w : ℕ → ℕ := fun h => if h ≤ k then v h else b
    refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [w] using hzero
    · simp [w]
    · intro h hh
      by_cases hh' : h < k
      · simpa [w, Nat.le_of_lt hh', Nat.succ_le_of_lt hh'] using hstep h hh'
      · have he : h = k := by omega
        subst h
        simpa [w, hend] using hab
    · intro h hh
      by_cases hh' : h ≤ k
      · simpa [w, hh'] using (hbound h hh').trans hab.le
      · simp [w, hh']
    · rw [Finset.sum_range_succ]
      have he : (∑ h ∈ Finset.range k, c (w h) (w (h + 1))) =
          ∑ h ∈ Finset.range k, c (v h) (v (h + 1)) := by
        apply Finset.sum_congr rfl
        intro h hh
        have hhk := Finset.mem_range.mp hh
        simp [w, Nat.le_of_lt hhk, Nat.succ_le_of_lt hhk]
      rw [he, hsum]
      simp [w, hend]

/-- A path with a strict cost surplus supplies its own explicit positive ratio. -/
theorem positive_ratio_of_costPath
    {level : ℕ → ℝ} {N b k : ℕ} {F eta cost s : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hp : PathCertificate.CostPath (fun i j => PairCost.gammaCost F eta (level i) (level j)) b k s)
    (hb : b ≤ N) (hk : 0 < k) (hsurplus : ((k : ℝ) + 1) * cost < 2 * s) :
    ∃ v : ℕ → ℕ, v 0 = 0 ∧ v k = b ∧
      (∀ h, h < k → v h < v (h + 1)) ∧ (∀ h, h ≤ k → v h ≤ N) ∧
      (∑ h ∈ Finset.range k, PairCost.gammaCost F eta (level (v h)) (level (v (h + 1)))) = s ∧
      ∃ crossing : Fin k → ℝ,
        (∀ i, 0 < crossing i ∧ ThetaKernel.theta F (crossing i) =
          ((level (v i) + level (v (i.val + 1))) / 2) /
            ((level (v i) + level (v (i.val + 1))) / 2 - eta)) ∧
        ∃ entry : ℝ, 0 < entry ∧ (∀ i, entry < crossing i) ∧
          IntervalIntegrable
            (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹)
            volume entry (crossing ⟨0, hk⟩) ∧
          0 < CycleNumerator.numerator F eta cost
            (fun i : Fin k => level (v i)) (fun i : Fin k => level (v (i.val + 1)))
            crossing entry / CycleNumerator.duration F entry (crossing ⟨0, hk⟩) := by
  obtain ⟨v, hv0, hvk, hvstep, hvbound, hvsum⟩ := vertices_of_costPath hp
  refine ⟨v, hv0, hvk, hvstep, fun h hh => (hvbound h hh).trans hb, hvsum, ?_⟩
  apply CycleNumerator.exists_positive_cycle_ratio hF heta
    (fun i : Fin k => level (v i)) (fun i : Fin k => level (v (i.val + 1))) ⟨0, hk⟩
  · intro i
    exact horder _ _ (hvstep _ i.isLt) ((hvbound _ (by omega)).trans hb)
  · intro i
    exact AnalyticMenuCertificate.midpoint_above_eta horder hpremium
      (hvstep _ i.isLt) ((hvbound _ (by omega)).trans hb)
  · have hs : (∑ i : Fin k, PairCost.gammaCost F eta (level (v i))
        (level (v (i.val + 1)))) = s :=
      (Fin.sum_univ_eq_sum_range
        (fun h => PairCost.gammaCost F eta (level (v h)) (level (v (h + 1)))) k).trans hvsum
    simpa only [Fintype.card_fin, hs] using hsurplus

/-- Adjacent increasing edges have decreasing crossings, as required by the
analytic ordering in the manuscript's proposed descending cycle. -/
theorem adjacent_crossings_ordered
    {level : ℕ → ℝ} {N k : ℕ} {F eta : ℝ} (v : ℕ → ℕ) (crossing : Fin k → ℝ)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hvstep : ∀ h, h < k → v h < v (h + 1))
    (hvbound : ∀ h, h ≤ k → v h ≤ N)
    (hcross : ∀ i, ThetaKernel.theta F (crossing i) =
      ((level (v i) + level (v (i.val + 1))) / 2) /
        ((level (v i) + level (v (i.val + 1))) / 2 - eta))
    {i j : Fin k} (hnext : i.val + 1 = j.val) : crossing j < crossing i := by
  apply CycleNumerator.crossing_reverse_order hF heta
    (AnalyticMenuCertificate.midpoint_above_eta horder hpremium
      (hvstep _ i.isLt) (hvbound _ (by omega))) ?_ (hcross i) (hcross j)
  have hi := horder _ _ (hvstep _ i.isLt) (hvbound _ (by omega))
  have hj := horder _ _ (hvstep _ j.isLt) (hvbound _ (by omega))
  rw [hnext] at hi ⊢
  linarith

/-- Below the exact finite-path threshold, an actual anchored path yields
a positive explicit integral ratio with ordered crossings. -/
theorem below_threshold_has_positive_ratio
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : 0 ≤ cost) (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N) :
    ∃ (k : ℕ) (hk : 0 < k) (v : ℕ → ℕ) (crossing : Fin k → ℝ) (entry : ℝ),
      v 0 = 0 ∧ (∀ h, h ≤ k → v h ≤ N) ∧
      (∀ h, h < k → v h < v (h + 1)) ∧
      (∀ i, 0 < crossing i ∧ ThetaKernel.theta F (crossing i) =
        ((level (v i) + level (v (i.val + 1))) / 2) /
          ((level (v i) + level (v (i.val + 1))) / 2 - eta)) ∧
      (∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) ∧
      0 < entry ∧ (∀ i, entry < crossing i) ∧
      IntervalIntegrable
        (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹)
        volume entry (crossing ⟨0, hk⟩) ∧
      0 < CycleNumerator.numerator F eta cost
        (fun i : Fin k => level (v i)) (fun i : Fin k => level (v (i.val + 1)))
        crossing entry / CycleNumerator.duration F entry (crossing ⟨0, hk⟩) := by
  obtain ⟨b, k, s, hb, hp, hk, hs⟩ :=
    FiniteMenuThreshold.gamma_exists_strict_surplus hcost hbelow
  obtain ⟨v, hv0, _, hvstep, hvbound, _, crossing, hc, entry, he, hlt, hint, hratio⟩ :=
    positive_ratio_of_costPath hF heta horder hpremium hp hb hk hs
  exact ⟨k, hk, v, crossing, entry, hv0, hvbound, hvstep, hc,
    fun _ _ hnext => adjacent_crossings_ordered v crossing hF heta horder hpremium
      hvstep hvbound (fun i => (hc i).2) hnext, he, hlt, hint, hratio⟩

end Switching.PathCycle
