import Switching.PairPremiumRegularity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict outer-bias separation and the actual unique tie

The derivative sign follows from the actual pair-curve superlevel band.
Neither monotonicity nor a tie is assumed. The canonical wrapper obtains
both roots and the area equation from the actual active pair value.
-/
noncomputable section
namespace ItoPort.CanonicalPairTie
open Switching Set
open ActivePairBias

/-- The actual bias difference is strictly decreasing on the entire closed
active band, although its derivative vanishes at the two endpoints. -/
theorem difference_strictAntiOn {F eta cost i j g a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (ha : 0 < a) (hap : a < PairArea.peak eta i j) (hpb : PairArea.peak eta i j < b)
    (hroota : PairArea.curve F eta i j a = g) (hrootb : PairArea.curve F eta i j b = g) :
    StrictAntiOn (difference F eta cost i j g a b) (Icc a b) := by
  have hb := ha.trans (hap.trans hpb)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (difference_hasDerivAt hF ha hb hroota hrootb cost x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  have hs := PairArea.superlevel_eq_of_roots hF heta hij hm ha hap hpb hroota hrootb
  have hg : g < PairArea.curve F eta i j x := by
    have hmem : x ∈ {x : ℝ | 0 < x ∧ g < PairArea.curve F eta i j x} := by
      rw [hs]
      exact hx
    exact hmem.2
  rw [(difference_hasDerivAt hF ha hb hroota hrootb cost x).deriv,
    slope_difference_on_band hF ha hroota hx.1.le hx.2.le]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hg) (GreenPoisson.flux_pos hF (ha.trans hx.1))

/-- The positive cost and actual area identity force a unique interior tie
between the literal upper and lower outer biases. -/
theorem existsUnique_tie {F eta cost i j g a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hc : 0 < cost) (ha : 0 < a) (hap : a < PairArea.peak eta i j)
    (hpb : PairArea.peak eta i j < b)
    (hroota : PairArea.curve F eta i j a = g) (hrootb : PairArea.curve F eta i j b = g)
    (harea : PairArea.bandArea F eta i j a b g = 2 * cost) :
    ∃! z : ℝ, z ∈ Ioo a b ∧ difference F eta cost i j g a b z = 0 := by
  have hab := hap.trans hpb
  have hb := ha.trans hab
  have hleft : difference F eta cost i j g a b a = cost :=
    difference_eq_cost_of_le ha hab.le le_rfl
  have hright := difference_right_endpoint hF ha hab hroota hrootb harea
  have hcont : ContinuousOn (difference F eta cost i j g a b) (Icc a b) :=
    fun x _ => (difference_hasDerivAt hF ha hb hroota hrootb cost x).continuousAt.continuousWithinAt
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' hab.le hcont
    (show (0 : ℝ) ∈ Icc (difference F eta cost i j g a b b)
      (difference F eta cost i j g a b a) from by rw [hleft, hright]; constructor <;> linarith)
  have hza : z ≠ a := by
    intro he
    rw [he, hleft] at heq
    linarith
  have hzb : z ≠ b := by
    intro he
    rw [he, hright] at heq
    linarith
  refine ⟨z, ⟨⟨lt_of_le_of_ne hz.1 hza.symm, lt_of_le_of_ne hz.2 hzb⟩, heq⟩, ?_⟩
  intro w hw
  exact (difference_strictAntiOn hF heta hij hm ha hap hpb hroota hrootb).injOn
    ⟨hw.1.1.le, hw.1.2.le⟩ hz (hw.2.trans heq.symm)

/-- Pair parameters and actual activity supply the canonical roots and their
area equation; the monotonicity and tie conclusions require no band input. -/
theorem canonical_pair_tie {F eta cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost i j eta) :
    let a := PairPremiumRegularity.lower F cost i j eta
    let b := PairPremiumRegularity.upper F cost i j eta
    let g := PairPremiumRegularity.value F cost i j eta
    StrictAntiOn (difference F eta cost i j g a b) (Icc a b) ∧
      ∃! z : ℝ, z ∈ Ioo a b ∧ difference F eta cost i j g a b z = 0 := by
  dsimp only
  obtain ⟨ha, hap, hpb, hra, hrb, harea⟩ := PairPremiumRegularity.roots_spec hF hc hi hij hactive
  have hm : 0 < (i + j) / 2 := by linarith
  have hband := (PairArea.area_eq_bandArea_of_roots hF hactive.1 hij hm ha hap hpb hra hrb).symm.trans harea
  exact ⟨difference_strictAntiOn hF hactive.1 hij hm ha hap hpb hra hrb,
    existsUnique_tie hF hactive.1 hij hm hc ha hap hpb hra hrb hband⟩

/-- A concrete critical-cost inequality discharges canonical outer activity. -/
theorem canonical_pair_tie_of_low_cost {F eta cost i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : eta < (i + j) / 2) (hbelow : cost < PairCost.gammaCost F eta i j) :
    let a := PairPremiumRegularity.lower F cost i j eta
    let b := PairPremiumRegularity.upper F cost i j eta
    let g := PairPremiumRegularity.value F cost i j eta
    StrictAntiOn (difference F eta cost i j g a b) (Icc a b) ∧
      ∃! z : ℝ, z ∈ Ioo a b ∧ difference F eta cost i j g a b z = 0 :=
  canonical_pair_tie hF hc hi hij
    (PairPremiumRegularity.active_of_low_premium hF hc heta hij hm hbelow)

end ItoPort.CanonicalPairTie
