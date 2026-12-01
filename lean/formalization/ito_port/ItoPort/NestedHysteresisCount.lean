import ItoPort.NestedHysteresisEvents

/-!
# Actual event counts of the nested binary construction

The finite event set is the union of the actual indexed pair switch times.
Each pair's finite time map is injective, and different ordered pairs have
disjoint event sets. The resulting event count is therefore exactly the sum
of the actual binary switch counts.
-/

noncomputable section
namespace ItoPort.NestedHysteresisCount
open MeasureTheory Set
open scoped NNReal BigOperators

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

def pairEvents (X : ℝ≥0 → Ω → ℝ) (u w : ℝ) (T : ℝ≥0) (ω : Ω) : Finset ℝ≥0 := by
  classical
  exact (SwitchingCount.events (HysteresisPolicy.times X u w true) T ω).image
    (fun n => (HysteresisPolicy.times X u w true n ω).untopD 0)

private theorem coe_untop_of_le {s : WithTop ℝ≥0} {T : ℝ≥0}
    (hs : s ≤ (T : WithTop ℝ≥0)) :
    (((s.untopD 0 : ℝ≥0)) : WithTop ℝ≥0) = s := by
  cases s with
  | top => exact (WithTop.not_top_le_coe T hs).elim
  | coe t => rfl

theorem mem_pairEvents {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {T t : ℝ≥0} {ω : Ω} :
    t ∈ pairEvents X u w T ω ↔
      ∃ n, 1 ≤ n ∧ HysteresisPolicy.times X u w true n ω =
        (t : WithTop ℝ≥0) ∧ t ≤ T := by
  classical
  have hf := HysteresisPolicy.finite_indices hband true hcont ω T
  constructor
  · intro ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hn' := (SwitchingCount.mem_events hf n).mp hn
    have he := coe_untop_of_le hn'.2
    exact ⟨n, hn'.1, he.symm, WithTop.coe_le_coe.mp (he ▸ hn'.2)⟩
  · rintro ⟨n, hn, he, ht⟩
    apply Finset.mem_image.mpr
    refine ⟨n, (SwitchingCount.mem_events hf n).mpr ⟨hn, ?_⟩, ?_⟩
    · rw [he]
      exact WithTop.coe_le_coe.mpr ht
    · rw [he]
      rfl

private theorem count_at_positive {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ≥0} {ω : Ω}
    (he : HysteresisPolicy.times X u w true n ω = (t : WithTop ℝ≥0)) :
    SwitchingCount.count (HysteresisPolicy.times X u w true) t ω = n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact HysteresisPolicy.count_at_switch hband true hcont he

theorem pairEvents_card {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (ω : Ω) :
    (pairEvents X u w T ω).card =
      SwitchingCount.count (HysteresisPolicy.times X u w true) T ω := by
  classical
  rw [pairEvents, ← SwitchingCount.events_card (HysteresisPolicy.times X u w true) T ω]
  apply Finset.card_image_iff.mpr
  intro n hn m hm he
  have hf := HysteresisPolicy.finite_indices hband true hcont ω T
  have hn' := (SwitchingCount.mem_events hf n).mp hn
  have hm' := (SwitchingCount.mem_events hf m).mp hm
  have he₁ := count_at_positive hband hcont hn'.1 (coe_untop_of_le hn'.2).symm
  have he₂ := count_at_positive hband hcont hm'.1 (coe_untop_of_le hm'.2).symm
  dsimp only at he
  rw [he] at he₁
  exact he₁.symm.trans he₂

variable {N : ℕ}

def mergedEvents (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ) (T : ℝ≥0) (ω : Ω) :
    Finset ℝ≥0 := by
  classical
  exact Finset.univ.biUnion (fun r => pairEvents X (u r) (w r) T ω)

theorem pairEvents_disjoint {u w : Fin N → ℝ}
    (hband : ∀ r, u r < w r)
    (hu : ∀ r s, r < s → u s < u r)
    (hw : ∀ r s, r < s → w s < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ∀ r, X 0 ω ≤ u r) (T : ℝ≥0) {r s : Fin N} (hrs : r ≠ s) :
    Disjoint (pairEvents X (u r) (w r) T ω) (pairEvents X (u s) (w s) T ω) := by
  rw [Finset.disjoint_left]
  intro t htr hts
  obtain ⟨n, hn, hnr, _⟩ := (mem_pairEvents (hband r) hcont).mp htr
  obtain ⟨m, hm, hms, _⟩ := (mem_pairEvents (hband s) hcont).mp hts
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases lt_or_gt_of_ne hrs with hrs | hsr
  · exact NestedHysteresisEvents.not_simultaneous (hband r) (hband s)
      (hu r s hrs) (hw r s hrs) hcont (hinit r) (hinit s) hnr hms
  · exact NestedHysteresisEvents.not_simultaneous (hband s) (hband r)
      (hu s r hsr) (hw s r hsr) hcont (hinit s) (hinit r) hms hnr

/-- The actual finite union of binary switching times has exactly the sum
of the actual indexed binary counts, with no event multiplicity lost. -/
theorem mergedEvents_card {u w : Fin N → ℝ}
    (hband : ∀ r, u r < w r)
    (hu : ∀ r s, r < s → u s < u r)
    (hw : ∀ r s, r < s → w s < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ∀ r, X 0 ω ≤ u r) (T : ℝ≥0) :
    (mergedEvents X u w T ω).card =
      ∑ r : Fin N, SwitchingCount.count (HysteresisPolicy.times X (u r) (w r) true) T ω := by
  classical
  rw [mergedEvents, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ => pairEvents_card (hband r) hcont T ω
  · intro r _ s _ hrs
    exact pairEvents_disjoint hband hu hw hcont hinit T hrs

end ItoPort.NestedHysteresisCount
