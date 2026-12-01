import Switching.ActivePairBias
import Switching.GenericCutoffBalance
import Switching.PairBandValue
import Switching.PairAreaDerivative
import Switching.SmoothGlueBalance

/-!
# The active pair certificate in the original balanced-measure problem

The explicit pair biases and common-cutoff balances bound every original
feasible measure vector. The attaining band is the actual normalized
Green construction. Stochastic policy realization is a separate question.
-/

noncomputable section
namespace Switching.ActivePairMeasureValue
open MeasureTheory Set Filter
open scoped BigOperators Topology

def bias (F eta cost i j g u w : ℝ) : Fin 2 → ℝ → ℝ :=
  Fin.cases (ActivePairBias.lowerBias F eta cost i j g u)
    (fun _ => ActivePairBias.upperBias F eta i j g w)

theorem bias_contDiff_one {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hw : 0 < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (l : Fin 2) : ContDiff ℝ 1 (bias F eta cost i j g u w l) := by
  fin_cases l
  · exact ActivePairBias.lowerBias_C1 hF hu hueq cost
  · exact ActivePairBias.upperBias_C1 hF hw hweq

theorem bias_difference_abs_le {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.bandArea F eta i j u w g = 2 * cost)
    (e : OccupationGap.Edge (Fin 2)) (x : ℝ) :
    |OccupationGap.biasDifference (bias F eta cost i j g u w) e x| ≤ cost := by
  have hs := abs_le.mpr
    (ActivePairBias.difference_mem_strip hF heta hij hm hu hup hpw hueq hweq harea x)
  rcases PairBandOccupation.edge_cases e with rfl | rfl
  · exact hs
  · change |ActivePairBias.lowerBias F eta cost i j g u x -
      ActivePairBias.upperBias F eta i j g w x| ≤ cost
    rw [abs_sub_comm]
    exact hs

/-- The cutoff balance input is discharged below using explicit smooth
approximants. All remaining inputs here are actual root and area equations. -/
theorem objective_le_of_cutoff_balances {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.bandArea F eta i j u w g = 2 * cost)
    (m : Fin 2 → Measure ℝ) (n : OccupationGap.Edge (Fin 2) → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n)
    (htests : ∀ N l, CompactBalance.labelBalance F m n l
      (fun x => SmoothCutoff.cutoff N x * bias F eta cost i j g u w l x) = 0) :
    OccupationGap.objective m n (fun l => GeneratorIdentity.reward eta (PairBandValue.levels i j l))
      cost ≤ g := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have : ∀ l, IsFiniteMeasure (m l) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  have hw : 0 < w := hu.trans (hup.trans hpw)
  let h := bias F eta cost i j g u w
  have hc : ∀ l, ContDiff ℝ 1 (h l) := bias_contDiff_one hF hu hw hueq hweq
  have hΓ : GammaMeasure.law F ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hsecond : ∀ l, ∀ᵐ x ∂GammaMeasure.law F, DifferentiableAt ℝ (deriv (h l)) x := by
    intro l
    fin_cases l
    · exact ActivePairBias.lowerBias_twice_differentiable_ae hF hu hueq hΓ
    · exact ActivePairBias.upperBias_twice_differentiable_ae hF hw hweq hΓ
  have hA : ∀ l, Integrable (GeneratorIdentity.generator F (h l)) (GammaMeasure.law F) := by
    intro l
    fin_cases l
    · exact ActivePairBias.generator_lowerBias_integrable hF hu hueq
        (GammaMeasure.integrable_id_law hF) hΓ
    · exact ActivePairBias.generator_upperBias_integrable hF hw hweq
        (GammaMeasure.integrable_id_law hF) hΓ
  have hbounds : ∀ l, ∃ K : ℝ, 0 ≤ K ∧
      (∀ x, 0 < x → |h l x| ≤ K * (1 + x)) ∧ (∀ x, 0 < x → |deriv (h l) x| ≤ K) := by
    intro l
    fin_cases l
    · obtain ⟨K, hK, hb⟩ := ActivePairBias.lowerBias_bounds hF hu hueq cost
      exact ⟨K, hK, fun x hx => (hb x hx.le).2, fun x hx => (hb x hx.le).1⟩
    · obtain ⟨K, hK, hb⟩ := ActivePairBias.upperBias_bounds hF hw hweq
      exact ⟨K, hK, fun x hx => (hb x hx.le).2, fun x hx => (hb x hx.le).1⟩
  have hstrip : ∀ e x, |OccupationGap.biasDifference h e x| ≤ cost :=
    bias_difference_abs_le hF heta hij hm hu hup hpw hueq hweq harea
  have hbalance := GenericCutoffBalance.summed_balance hF m n hf h
    (fun l => (hc l).differentiable (by norm_num)) (fun l => (hc l).continuous_deriv le_rfl)
    hsecond hA hbounds cost (fun e x _ => hstrip e x) htests
  apply OccupationGap.objective_le_certificate m n _
    (fun l => GeneratorIdentity.generator F (h l)) h g cost
    (fun l => GeneratorIntegrability.reward_integrable (hf.integrable_id hF l) eta _)
    (fun l => (hA l).mono_measure (GammaOccupation.occupation_le_law m (hf.marginal hF) l))
    (OccupationGap.difference_integrable_of_bounded n h cost
      (fun e => ((hc e.val.2).continuous.sub (hc e.val.1).continuous).aestronglyMeasurable)
      (fun e => Eventually.of_forall (hstrip e)))
    (GammaOccupation.sum_mass_eq_one hF m (hf.marginal hF)) hbalance
  · intro l
    fin_cases l
    · filter_upwards [ActivePairBias.generator_lowerBias_le_ae hF hij.le hm hu hup.le hueq
        (hf.absolutelyContinuous hF 0)] with x hx
      change 0 ≤ g - GeneratorIdentity.reward eta i x -
        GeneratorIdentity.generator F (ActivePairBias.lowerBias F eta cost i j g u) x
      linarith
    · filter_upwards [ActivePairBias.generator_upperBias_le_ae hF hij.le hm hw hpw.le hweq
        (hf.absolutelyContinuous hF 1)] with x hx
      change 0 ≤ g - GeneratorIdentity.reward eta j x -
        GeneratorIdentity.generator F (ActivePairBias.upperBias F eta i j g w) x
      linarith
  · intro e
    exact Eventually.of_forall fun x => sub_nonneg.mpr ((le_abs_self _).trans (hstrip e x))

/-- The actual pair biases satisfy every common-cutoff balance because
the matched primitives have explicit C2 approximants, including the
lower bias's label-dependent constant shift. -/
theorem cutoff_balances_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hw : 0 < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (m : Fin 2 → Measure ℝ) (n : OccupationGap.Edge (Fin 2) → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n) (N : ℕ) (l : Fin 2) :
    CompactBalance.labelBalance F m n l
      (fun x => SmoothCutoff.cutoff N x * bias F eta cost i j g u w l x) = 0 := by
  have hA := ActivePairBias.entranceSlope_contDiff_one hF eta j g
  have hB := ActivePairBias.tailSlope_contDiffOn_one hF eta i g
  fin_cases l
  · have ht := SmoothGlueBalance.cutoff_shifted_primitive_balance_of_feasible hF hf 0
      hA hB hu (ActivePairBias.slopes_match hF hu hueq) (-cost) N
    convert ht using 1
    congr 1
    funext x
    change SmoothCutoff.cutoff N x * (-cost + ActivePairBias.primitive F eta i j g u x) =
      SmoothCutoff.cutoff N x * (ActivePairBias.primitive F eta i j g u x + -cost)
    ring
  · exact SmoothGlueBalance.cutoff_primitive_balance_of_feasible hF hf 1
      hA hB hw (ActivePairBias.slopes_match hF hw hweq) N

theorem objective_le_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost)
    (m : Fin 2 → Measure ℝ) (n : OccupationGap.Edge (Fin 2) → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n) :
    OccupationGap.objective m n (fun l => GeneratorIdentity.reward eta (PairBandValue.levels i j l))
      cost ≤ g := by
  have hband : PairArea.bandArea F eta i j u w g = 2 * cost := by
    rw [← PairArea.area_eq_bandArea_of_roots hF heta hij hm hu hup hpw hueq hweq]
    exact harea
  exact objective_le_of_cutoff_balances hF heta hij hm hu hup hpw hueq hweq hband m n hf
    (cutoff_balances_of_roots hF hu (hu.trans (hup.trans hpw)) hueq hweq m n hf)

/-- The full balanced-measure objective, not only its band restriction,
has an attained maximum at the actual active band. -/
theorem gain_isGreatest_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) :
    IsGreatest (Set.range fun p : BalancedPremium.Policy F 1 =>
      BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost p eta) g := by
  have huw := hup.trans hpw
  have hR : OccupationPremium.reward (PairBandValue.levels i j) (fun _ => 0) id eta =
      (fun l => GeneratorIdentity.reward eta (PairBandValue.levels i j l)) := by
    funext l x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  constructor
  · refine ⟨PairBandValue.policy hF hu huw, ?_⟩
    exact (PairBandValue.objective_eq_policy_gain hF hu huw eta cost i j).symm.trans
      (PairBandValue.objective_eq_of_roots hF heta hij hm hu hup hpw hueq hweq harea)
  · rintro _ ⟨p, rfl⟩
    unfold BalancedPremium.gain
    rw [hR]
    exact objective_le_of_roots hF heta hij hm hu hup hpw hueq hweq harea _ _ p.property

theorem value_eq_of_roots {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta = g :=
  (gain_isGreatest_of_roots hF heta hij hm hu hup hpw hueq hweq harea).csSup_eq

/-- At every strictly active low-premium cost the original measure value
is the unique proved area level; no root or cutoff hypothesis remains. -/
theorem value_eq_activeLevel {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta =
      PairAreaDerivative.activeLevel F eta i j cost := by
  have hs := PairAreaDerivative.activeLevel_spec hF heta hij hm hcost hbelow
  obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ :=
    PairArea.exists_band_roots hF heta hij hm hs.1.1 hs.1.2
  exact value_eq_of_roots hF heta hij (heta.trans hm) hu hup hpw hueq hweq hs.2

/-- Differentiation now applies to the actual full measure value as a
function of switching cost. It is not a stochastic frequency statement. -/
theorem exists_value_cost_derivative {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃ u w, 0 < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧
      HasDerivAt (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
        (-2 / CycleNumerator.duration F u w) cost := by
  obtain ⟨u, w, hu, hup, hpw, _, _, _, hd⟩ :=
    PairAreaDerivative.exists_active_derivatives hF heta hij hm hcost hbelow
  refine ⟨u, w, hu, hup, hpw, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show cost ∈ Ioo 0 (PairCost.gammaCost F eta i j)
    from ⟨hcost, hbelow⟩)] with c hc
  exact value_eq_activeLevel hF heta hij hm hc.1 hc.2

end Switching.ActivePairMeasureValue
end
