import ItoPort.ShapeTwoInitialAdjacentOptimality
import ItoPort.ShapeTwoSuccessorControl

/-!
# The complete shape-two numerical transition as actual stochastic control

For F=2, eta=3/2, menu {1,2,3}, and zero holding fees, the same unique
contact in the manuscript's exact rational bracket separates the initial
adjacent optimum from the fully optimal four-threshold successor, through
cost 0.085. The contact policy itself coattains the adjacent value.

All finite numerical cover conditions and all stochastic policy conditions
are discharged by the imported constructions. No renewal or numerical
interval assertion is supplied as a premise of the classification.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace ItoPort.ShapeTwoGlobalOptimality
open Switching Set Filter MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- The actual residual zero, chosen from the proved existence theorem. -/
def contactCost : ℝ := Classical.choose ShapeTwoNNTransition.exists_unique_contact

theorem contactCost_spec : contactCost ∈ Ioo (607/10000) (38/625) ∧
    CertifiedNNTransition.residual 2 (3/2) contactCost = 0 :=
  (Classical.choose_spec ShapeTwoNNTransition.exists_unique_contact).1

theorem contactCost_closed : contactCost ∈ Icc (607/10000) (38/625) :=
  ⟨contactCost_spec.1.1.le,contactCost_spec.1.2.le⟩

theorem contactCost_pos : 0 < contactCost :=
  lt_trans (by norm_num : (0:ℝ)<607/10000) contactCost_spec.1.1

theorem contactCost_precise :
    contactCost ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost :=
  ShapeTwoNNTransition.precise_bracket_of_zero contactCost_closed contactCost_spec.2

/-- Uniqueness is for the actual residual zero in the certified contact
domain, not for all optimal policies. -/
theorem contactCost_unique {c : ℝ} (hc : c ∈ Ioo (607/10000) (38/625))
    (hz : CertifiedNNTransition.residual 2 (3/2) c = 0) : c = contactCost :=
  (Classical.choose_spec ShapeTwoNNTransition.exists_unique_contact).2 c ⟨hc,hz⟩

/-- The distinct, earlier band-touch event has its own certified bracket;
separation, exact contact, and overlap exhaust the initial optimal interval. -/
theorem first_band_touch :
    ShapeTwoBandTouch.touchCost ∈ Ioo
      (1416820446954/100000000000000) (1416820446956/100000000000000) ∧
    ShapeTwoBandTouch.touchCost < contactCost ∧
    ∀ c : ℝ, 0 < c → c ≤ contactCost →
      (CertifiedNNTransition.zeta 2 (3/2) c < CertifiedNNTransition.u 2 (3/2) c ↔
        c < ShapeTwoBandTouch.touchCost) ∧
      (CertifiedNNTransition.u 2 (3/2) c = CertifiedNNTransition.zeta 2 (3/2) c ↔
        c = ShapeTwoBandTouch.touchCost) ∧
      (CertifiedNNTransition.u 2 (3/2) c < CertifiedNNTransition.zeta 2 (3/2) c ↔
        ShapeTwoBandTouch.touchCost < c) := by
  refine ⟨ShapeTwoBandTouch.touchCost_spec.1,?_,?_⟩
  · exact ShapeTwoBandTouch.touchCost_spec.1.2.trans
      ((by norm_num [ShapeTwoBandTouch.rightCost] : ShapeTwoBandTouch.rightCost < 607/10000).trans
        contactCost_spec.1.1)
  · intro c hc hcle
    have hb : c ≤ 38/625 := hcle.trans contactCost_spec.1.2.le
    exact ⟨ShapeTwoBandTouch.separated_iff hc hb,
      ShapeTwoBandTouch.touch_iff (ShapeTwoBandTouch.bothActive hc hb),
      ShapeTwoBandTouch.overlap_iff hc hb⟩

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "hF" => (by norm_num : (1:ℝ)<2)
local notation "S" => ActualCIRControl.solution hBF hcont hnull 2 x hF hx
local notation "hBR" => ActualCIRControl.driver_filtered hBF hcont hnull
local notation "hBmR" => ActualCIRControl.driver_measurable hBF
local notation "hBcR" => ActualCIRControl.driver_continuous (B := B) (μ := μ)

/-- Full and adjacent values coincide and are attained for every positive
cost at or below the same actual contact. -/
theorem left_optimal {c : ℝ} (hc : 0 < c) (hle : c ≤ contactCost) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal (S) c hc.le 𝓕 initial := by
  by_cases hsmall : c ≤ 607/10000
  · exact ShapeTwoInitialAdjacentOptimality.adjacent_optimal_ae_driver
      hBF hcont hnull (x := x) (c := c) hx hc hsmall initial
  · have hbox : c ∈ Icc (607/10000) (38/625) :=
      ⟨(lt_of_not_ge hsmall).le,hle.trans contactCost_spec.1.2.le⟩
    have hr : CertifiedNNTransition.residual 2 (3/2) c ≤ 0 := by
      simpa only [contactCost_spec.2] using
        ShapeTwoNNTransition.residual_strictMono.monotoneOn hbox contactCost_closed hle
    exact ShapeTwoNNTransition.left_optimal hBR hBmR hBcR hnull x hx hbox hr initial

/-- At the boundary the named four-threshold policy has the same genuine
expected-average limit and gain as the adjacent optimum. -/
theorem contact_coattainment (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal (S) contactCost contactCost_pos.le 𝓕 initial ∧
    ShapeTwoNNTransition.Performance (S) contactCost contactCost_pos.le
      (FourThresholdControl.initializedPolicy hBR hBmR hBcR hnull 2 x hF hx
        (ShapeTwoNNGeometry.ordered contactCost_closed) initial)
      (CertifiedNNTransition.gain 2 (3/2) contactCost) := by
  exact ⟨left_optimal hBF hcont hnull x hx contactCost_pos le_rfl initial,
    ShapeTwoNNTransition.contact_four_performance hBR hBmR hBcR hnull x hx
      contactCost_closed contactCost_spec.2 initial⟩

/-- A named, fully optimal four-threshold successor and the strict gap for
the complete adjacent-policy class, at one positive cost. -/
def RightOptimal (c : ℝ) (hc : 0 < c) (initial : Fin 3) : Prop :=
  ∃ g, CertifiedNNTransition.gain 2 (3/2) c < g ∧
    ∃ ho : FourThresholdShooting.Ordered 2 (3/2) c g,
      FourThresholdShooting.Q 2 (3/2) c g = c ∧
      CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        (3/2) c hc.le 𝓕 initial = (g : EReal) ∧
      ShapeTwoNNTransition.Performance (S) c hc.le
        (FourThresholdControl.initializedPolicy hBR hBmR hBcR hnull 2 x hF hx ho initial) g ∧
      CompatibleAdjacentUpper.value (S) (3/2) c hc.le 𝓕 initial =
        (CertifiedNNTransition.gain 2 (3/2) c : EReal) ∧
      CompatibleAdjacentUpper.value (S) (3/2) c hc.le 𝓕 initial <
        CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          (3/2) c hc.le 𝓕 initial ∧
      ∀ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        CompatibleAdjacentUpper.Adjacent p →
        CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          (3/2) c hc.le p <
          CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
            (3/2) c hc.le 𝓕 initial

theorem right_optimal {c : ℝ} (hc : 0 < c) (hgt : contactCost < c)
    (hmax : c ≤ 17/200) (initial : Fin 3) :
    RightOptimal hBF hcont hnull x hx c hc initial := by
  obtain ⟨g,hg,ho,hQ,_h23,_hb,hv,hperf⟩ :=
    ShapeTwoSuccessorControl.value_and_named_attainment hBF hcont hnull x hx
      contactCost_closed contactCost_spec.2 hgt hmax initial
  obtain ⟨ha,hgap,hall⟩ := ShapeTwoSuccessorControl.adjacent_value_and_strict_gap
    hBF hcont hnull x hx contactCost_closed contactCost_spec.2 hgt hmax initial
  exact ⟨g,hg,ho,hQ,hv,hperf,ha,hgap,hall⟩

/-- The literal existence of an adjacent policy attaining the full value. -/
def HasAdjacentOptimal (c : ℝ) (hc : 0 < c) (initial : Fin 3) : Prop :=
  ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
    CompatibleAdjacentUpper.Adjacent p ∧
      CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        (3/2) c hc.le p =
        CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          (3/2) c hc.le 𝓕 initial

/-- Actual adjacent optimality holds exactly on the initial interval,
through the endpoint, within the manuscript's complete certified range. -/
theorem adjacent_optimal_iff {c : ℝ} (hc : 0 < c) (hmax : c ≤ 17/200) (initial : Fin 3) :
    HasAdjacentOptimal hBF hcont hnull x hx c hc initial ↔ c ≤ contactCost := by
  constructor
  · rintro ⟨p,hp,hgain⟩
    by_contra hn
    obtain ⟨_,_,_,_,_,_,_,_,hall⟩ :=
      right_optimal hBF hcont hnull x hx hc (lt_of_not_ge hn) hmax initial
    exact (ne_of_lt (hall p hp)) hgain
  · intro hle
    obtain ⟨hv,_,p,hp,_,_,hg⟩ := left_optimal hBF hcont hnull x hx hc hle initial
    exact ⟨p,hp,hg.trans hv.symm⟩

/-- Complete actual classification at a single contact. The residual
equation ties the transition to the same proved analytic and precise root. -/
structure Classification (cNN : ℝ) : Prop where
  bracket : cNN ∈ Ioo ShapeTwoNNPreciseEndpoint.leftCost ShapeTwoNNPreciseEndpoint.rightCost
  residual_zero : CertifiedNNTransition.residual 2 (3/2) cNN = 0
  left : ∀ c (hc : 0 < c), c ≤ cNN → ∀ initial : Fin 3,
    ShapeTwoNNTransition.LeftOptimal (S) c hc.le 𝓕 initial
  contact : ∀ (hcc : cNN ∈ Icc (607/10000) (38/625)) (initial : Fin 3),
    ShapeTwoNNTransition.Performance (S) cNN (ShapeTwoNNTransition.cost_pos hcc).le
      (FourThresholdControl.initializedPolicy hBR hBmR hBcR hnull 2 x hF hx
        (ShapeTwoNNGeometry.ordered hcc) initial) (CertifiedNNTransition.gain 2 (3/2) cNN)
  right : ∀ c (hc : 0 < c), cNN < c → c ≤ 17/200 → ∀ initial : Fin 3,
    RightOptimal hBF hcont hnull x hx c hc initial

theorem classification : Classification hBF hcont hnull x hx contactCost := by
  refine ⟨contactCost_precise,contactCost_spec.2,?_,?_,?_⟩
  · intro c hc hle initial
    exact left_optimal hBF hcont hnull x hx hc hle initial
  · intro hcc initial
    exact ShapeTwoNNTransition.contact_four_performance hBR hBmR hBcR hnull x hx
      hcc contactCost_spec.2 initial
  · intro c hc hgt hmax initial
    exact right_optimal hBF hcont hnull x hx hc hgt hmax initial

/-- Proposition 4.3 on the original supplied Brownian basis: one contact in
the exact 22-place bracket, all initial positive costs, named coattainment,
and the fully optimal strict successor through cost 0.085. -/
theorem exists_unique_global_transition : ∃! cNN : ℝ, Classification hBF hcont hnull x hx cNN := by
  refine ⟨contactCost,classification hBF hcont hnull x hx,?_⟩
  intro c hc
  apply contactCost_unique ?_ hc.residual_zero
  constructor
  · exact lt_trans (by norm_num [ShapeTwoNNPreciseEndpoint.leftCost]) hc.bracket.1
  · exact lt_trans hc.bracket.2 (by norm_num [ShapeTwoNNPreciseEndpoint.rightCost])

end Control
end ItoPort.ShapeTwoGlobalOptimality
