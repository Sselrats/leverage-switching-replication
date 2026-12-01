import Switching.PairBandOccupation
import Switching.PathCycleReward
import Switching.BalancedPremium
import Switching.PairArea

/-!
# Objectives of the actual finite pair-band measure class

The objective below uses the actual normalized occupation and switching
measures, not a separately postulated cycle gain. The two-label path reward
identity connects it to the explicit area quotient. Best-band conclusions
range only over positive finite bands; arbitrary balanced-measure and
stochastic-control optimality are separate obligations.
-/

noncomputable section
namespace Switching.PairBandValue
open MeasureTheory Set
open scoped BigOperators

def levels (i j : ℝ) : Fin 2 → ℝ := Fin.cases i (fun _ => j)

@[simp] theorem levels_zero (i j : ℝ) : levels i j 0 = i := rfl

@[simp] theorem levels_one (i j : ℝ) : levels i j 1 = j := rfl

def objective (F eta cost i j u w : ℝ) : ℝ :=
  OccupationGap.objective (PairBandOccupation.occupation F u w) (PairBandOccupation.switching F u w)
    (fun l => GeneratorIdentity.reward eta (levels i j l)) cost

/-- Membership records actual compact-balanced feasibility as well as the
positive finite band endpoints. -/
def values (F eta cost i j : ℝ) : Set ℝ :=
  {g | ∃ u w, 0 < u ∧ u < w ∧
    BalancedOccupation.Feasible F (PairBandOccupation.occupation F u w)
      (PairBandOccupation.switching F u w) ∧ objective F eta cost i j u w = g}

def value (F eta cost i j : ℝ) : ℝ := sSup (values F eta cost i j)

theorem objective_mem_values {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j : ℝ) : objective F eta cost i j u w ∈ values F eta cost i j :=
  ⟨u, w, hu, huw, PairBandOccupation.feasible hF hu huw, rfl⟩

theorem objective_eq_residual_ratio {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j : ℝ) :
    objective F eta cost i j u w = PairCost.meanReward eta i +
      ((∫ x in u..w, CycleNumerator.pairResidual F eta i j x) - 2 * cost) /
        CycleNumerator.duration F u w := by
  have hcross : ∀ a b : Fin 1, a.val + 1 = b.val →
      (fun _ : Fin 1 => w) b < (fun _ : Fin 1 => w) a := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    omega
  have h := PathCycleReward.objective_eq (by decide : 0 < 1) (fun _ : Fin 1 => w)
    hF hu (fun _ => huw) hcross eta cost (levels i j)
  simp only [CycleNumerator.numerator, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one,
    one_add_one_eq_two, PairBandOccupation.path_duration] at h
  exact h

/-- This is the same actual vector in the full two-label measure class. -/
def policy {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) : BalancedPremium.Policy F 1 :=
  ⟨(PairBandOccupation.occupation F u w, PairBandOccupation.switching F u w),
    PairBandOccupation.feasible hF hu huw⟩

theorem objective_eq_policy_gain {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j : ℝ) : objective F eta cost i j u w =
      BalancedPremium.gain (levels i j) (fun _ => 0) cost (policy hF hu huw) eta := by
  have hR : (fun l : Fin 2 => GeneratorIdentity.reward eta (levels i j l)) =
      OccupationPremium.reward (levels i j) (fun _ => 0) id eta := by
    funext l x
    unfold GeneratorIdentity.reward OccupationPremium.reward
    dsimp only [id_eq]
    ring
  unfold objective
  rw [hR]
  rfl

theorem objective_le_full_value {F cost u w : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (hu : 0 < u) (huw : u < w) (eta i j : ℝ) :
    objective F eta cost i j u w ≤ BalancedPremium.value F 1 (levels i j) (fun _ => 0) cost eta := by
  rw [objective_eq_policy_gain hF hu huw]
  exact BalancedPremium.gain_le_value hF (levels i j) (fun _ => 0) hcost (policy hF hu huw) eta

/-- The explicit area quotient is derived from the actual measure objective. -/
theorem objective_eq_bandValue {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j : ℝ) : objective F eta cost i j u w = PairArea.bandValue F eta cost i j u w := by
  have hi : (∫ x in u..w, CycleNumerator.pairResidual F eta i j x) =
      PairArea.bandArea F eta i j u w (PairCost.meanReward eta i) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 < x := hu.trans_le ((uIcc_of_le huw.le ▸ hx).1)
    exact (PairArea.curve_sub_anchor_div_flux hF hx0 eta i j).symm
  rw [objective_eq_residual_ratio hF hu huw, hi, PairArea.bandArea_eq hF hu huw.le]
  unfold PairArea.bandValue
  field_simp [(CycleNumerator.duration_pos hF hu huw).ne']
  ring

theorem objective_eq_iff_bandArea {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j g : ℝ) :
    objective F eta cost i j u w = g ↔ PairArea.bandArea F eta i j u w g = 2 * cost := by
  rw [objective_eq_bandValue hF hu huw]
  exact PairArea.bandValue_eq_iff_area hF hu huw eta cost i j g

/-- Actual superlevel roots and the area equation give an attained feasible
band objective, without any control-value identification. -/
theorem objective_eq_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) : objective F eta cost i j u w = g := by
  apply (objective_eq_iff_bandArea hF hu (hup.trans hpw) eta cost i j g).2
  rw [← PairArea.area_eq_bandArea_of_roots hF heta hij hm hu hup hpw hueq hweq]
  exact harea

/-- The actual objective on any positive finite trial band is bounded by the
area solution. The trial endpoints need not be roots. -/
theorem objective_le_of_area_eq {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i ≤ g) (harea : PairArea.area F eta i j g = 2 * cost)
    (hu : 0 < u) (huw : u < w) : objective F eta cost i j u w ≤ g := by
  rw [objective_eq_bandValue hF hu huw]
  exact PairArea.bandValue_le_of_area_eq hF heta hij hm hg harea hu huw

theorem values_bddAbove_of_area_eq {F eta cost i j g : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i ≤ g) (harea : PairArea.area F eta i j g = 2 * cost) :
    BddAbove (values F eta cost i j) := by
  refine ⟨g, ?_⟩
  rintro _ ⟨u, w, hu, huw, _, rfl⟩
  exact objective_le_of_area_eq hF heta hij hm hg harea hu huw

/-- This maximum is over the actual finite-band class only. It is not a
maximum claim over all balanced measures or stochastic strategies. -/
theorem isGreatest_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i ≤ g)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) : IsGreatest (values F eta cost i j) g := by
  refine ⟨⟨u, w, hu, hup.trans hpw, PairBandOccupation.feasible hF hu (hup.trans hpw),
    objective_eq_of_roots hF heta hij (heta.trans hm) hu hup hpw hueq hweq harea⟩, ?_⟩
  rintro _ ⟨a, b, ha, hab, _, rfl⟩
  exact objective_le_of_area_eq hF heta hij hm hg harea ha hab

theorem value_eq_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i ≤ g)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) : value F eta cost i j = g :=
  (isGreatest_of_roots hF heta hij hm hg hu hup hpw hueq hweq harea).csSup_eq

/-- Below the explicit pair cost, an actual feasible positive finite band
attains the largest objective among all such bands. It also gives a proved
lower bound for the full balanced-measure supremum. -/
theorem exists_active_band_maximum {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃ g u w, PairCost.meanReward eta i < g ∧
      g < PairArea.curve F eta i j (PairArea.peak eta i j) ∧
      0 < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧
      PairArea.curve F eta i j u = g ∧ PairArea.curve F eta i j w = g ∧
      PairArea.area F eta i j g = 2 * cost ∧
      objective F eta cost i j u w = g ∧ IsGreatest (values F eta cost i j) g ∧
      value F eta cost i j = g ∧
      g ≤ BalancedPremium.value F 1 (levels i j) (fun _ => 0) cost eta := by
  obtain ⟨g, u, w, hg, hgp, hu, hup, hpw, hueq, hweq, harea, hband⟩ :=
    PairArea.exists_active_band hF heta hij hm hcost hbelow
  have hJ : objective F eta cost i j u w = g :=
    (objective_eq_bandValue hF hu (hup.trans hpw) eta cost i j).trans hband
  have hgreatest := isGreatest_of_roots hF heta hij hm hg.le hu hup hpw hueq hweq harea
  refine ⟨g, u, w, hg, hgp, hu, hup, hpw, hueq, hweq, harea, hJ,
    hgreatest, hgreatest.csSup_eq, ?_⟩
  rw [← hJ]
  exact objective_le_full_value hF hcost.le hu (hup.trans hpw) eta i j

end Switching.PairBandValue
end
