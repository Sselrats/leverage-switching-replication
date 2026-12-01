import ItoPort.CanonicalPairTie

/-!
# Actual outer-obstacle selection at the canonical tie

The literal canonical pair biases switch their ordering at their derived
unique tie. The statement holds on the whole real line and hence in
particular on the positive CIR state space. No ordering or obstacle-selection
conclusion is assumed, and no least concave majorant is constructed here.
-/
noncomputable section
namespace ItoPort.CanonicalPairObstacle
open Switching Set ActivePairBias

/-- One canonical-parameter wrapper supplies the tie, strict signs on both
sides, and the actual max/min/lower-obstacle formulas needed in the scale
majorant construction. The two branches agree exactly at the tie. -/
theorem canonical_obstacle_selection {F eta cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost i j eta) :
    let a := PairPremiumRegularity.lower F cost i j eta
    let b := PairPremiumRegularity.upper F cost i j eta
    let g := PairPremiumRegularity.value F cost i j eta
    let Ur := lowerBias F eta cost i j g a
    let Uj := upperBias F eta i j g b
    ∃ z ∈ Ioo a b, Ur z = Uj z ∧
      (∀ x, x < z → Ur x < Uj x) ∧
      (∀ x, z < x → Uj x < Ur x) ∧
      (∀ x, max (Ur x) (Uj x) = if x ≤ z then Uj x else Ur x) ∧
      (∀ x, min (Ur x) (Uj x) = if x ≤ z then Ur x else Uj x) ∧
      (∀ x, max (Ur x) (Uj x) - cost =
        if x ≤ z then Uj x - cost else Ur x - cost) := by
  let a := PairPremiumRegularity.lower F cost i j eta
  let b := PairPremiumRegularity.upper F cost i j eta
  let g := PairPremiumRegularity.value F cost i j eta
  let Ur := lowerBias F eta cost i j g a
  let Uj := upperBias F eta i j g b
  change ∃ z ∈ Ioo a b, Ur z = Uj z ∧ _
  have hcan := CanonicalPairTie.canonical_pair_tie hF hc hi hij hactive
  change StrictAntiOn (difference F eta cost i j g a b) (Icc a b) ∧
    (∃! z : ℝ, z ∈ Ioo a b ∧ difference F eta cost i j g a b z = 0) at hcan
  obtain ⟨hstrict, z, ⟨hz, hzero⟩, _⟩ := hcan
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hi hij hactive
  have hm : 0 < (i + j) / 2 := by linarith
  have hanti : Antitone (difference F eta cost i j g a b) :=
    difference_antitone hF hactive.1 hij hm ha hap hpb hra hrb
  have hzi : z ∈ Icc a b := ⟨hz.1.le, hz.2.le⟩
  have heq : Ur z = Uj z := by
    change Uj z - Ur z = 0 at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hleft (x : ℝ) (hx : x < z) : Ur x < Uj x := by
    have hd : difference F eta cost i j g a b z < difference F eta cost i j g a b x := by
      by_cases hax : a ≤ x
      · exact hstrict ⟨hax, hx.le.trans hz.2.le⟩ hzi hx
      · exact (hstrict ⟨le_rfl, hz.1.le.trans hz.2.le⟩ hzi hz.1).trans_le
          (hanti (le_of_not_ge hax))
    rw [hzero] at hd
    exact sub_pos.mp hd
  have hright (x : ℝ) (hx : z < x) : Uj x < Ur x := by
    have hd : difference F eta cost i j g a b x < difference F eta cost i j g a b z := by
      by_cases hxb : x ≤ b
      · exact hstrict hzi ⟨hz.1.le.trans hx.le, hxb⟩ hx
      · exact (hanti (le_of_not_ge hxb)).trans_lt
          (hstrict hzi ⟨hz.1.le.trans hz.2.le, le_rfl⟩ hz.2)
    rw [hzero] at hd
    exact sub_neg.mp hd
  have hle (x : ℝ) (hx : x ≤ z) : Ur x ≤ Uj x := by
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact (hleft x hlt).le
    · exact heq.le
  have hmax (x : ℝ) : max (Ur x) (Uj x) = if x ≤ z then Uj x else Ur x := by
    by_cases hx : x ≤ z
    · rw [ite_eq_left hx, max_eq_right (hle x hx)]
    · rw [ite_eq_right hx, max_eq_left (hright x (lt_of_not_ge hx)).le]
  have hmin (x : ℝ) : min (Ur x) (Uj x) = if x ≤ z then Ur x else Uj x := by
    by_cases hx : x ≤ z
    · rw [ite_eq_left hx, min_eq_left (hle x hx)]
    · rw [ite_eq_right hx, min_eq_right (hright x (lt_of_not_ge hx)).le]
  refine ⟨z, hz, heq, hleft, hright, hmax, hmin, fun x => ?_⟩
  rw [hmax]
  split_ifs <;> rfl

end ItoPort.CanonicalPairObstacle
