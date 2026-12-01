import ItoPort.TransverseContactRegret
import ItoPort.FrozenFourThresholdControl

/-!
# Local convexity of the actual control value at a transverse contact

Each nearby nominal premium has an actual attaining policy whose gain at
all premiums is affine. These policies supply supporting lines to the full
admissible-policy supremum. Finiteness is proved only on the resulting local
interval, from the actual left, contact and right verification equalities.
-/
noncomputable section
namespace ItoPort.ContactValueConvex
open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl ContactBranches
open scoped NNReal ENNReal Topology

/-- Pointwise affine supporting lines imply the Jensen inequality. -/
theorem convexOn_of_support {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, ∃ L : ℝ, ∀ y ∈ s, f z + (y-z)*L ≤ f y) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  change f (a*x+b*y) ≤ a*f x+b*f y
  obtain ⟨L, hL⟩ := h (a*x+b*y) (hs hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hL x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hL y hy) hb
  have he : a*(f (a*x+b*y)+(x-(a*x+b*y))*L)+
      b*(f (a*x+b*y)+(y-(a*x+b*y))*L) = f (a*x+b*y) := by
    linear_combination (f (a*x+b*y)-(a*x+b*y)*L)*hab
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels
include hnull

/-- The primitive transverse-contact assumptions yield a genuine open
interval of convexity for the real-valued actual full-menu value. No convexity,
supporting line or nearby optimality statement is an input. -/
theorem exists_convexOn_value
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2*cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta-2)) (initial : Fin 3) :
    ∃ l r : ℝ, l < eta ∧ eta < r ∧
      (∀ e ∈ Ioo l r, ∃ v : ℝ,
        value S levels (fun _ => 0) e cost hc.le 𝓕 initial = (v : EReal)) ∧
      ConvexOn ℝ (Ioo l r) (fun e =>
        (value S levels (fun _ => 0) e cost hc.le 𝓕 initial).toReal) := by
  let V := fun e => value S levels (fun _ => 0) e cost hc.le 𝓕 initial
  let Good := fun e : ℝ => ∃ v L : ℝ, ∃ p : Policy (μ := μ) 𝓕 initial,
    V e = (v : EReal) ∧ ∀ d : ℝ,
      gain S levels (fun _ => 0) d cost hc.le p = ((v+(d-e)*L : ℝ) : EReal)
  obtain ⟨C, _, hl, hr⟩ := TransverseContactControl.exists_two_sided_control
    hBF hBmeas hBcont hnull F x hF hx h hc h13 h23 hQ h12 hgap
  have hcenter : V eta = (outerGain F cost eta : EReal) :=
    (ContactCoattainment.coattainment hBF hBmeas hBcont hnull F x hF hx h hc hQ
      (area13_eq_of_outerGain h hc h13) (area23_eq_of_auxLevel h hc h23) h12.le initial).1
  have he : ∀ᶠ e in 𝓝 eta, Good e := by
    filter_upwards [eventually_nhdsWithin_iff.mp hl, eventually_nhdsWithin_iff.mp hr,
      PairPremiumRegularity.active_eventually hF hc.le h13, C.gain_spec,
      C.gain_area23_eventually hF hc h23] with e hleft hright hactive hs harea
    rcases lt_trichotomy e eta with hel | heq | her
    · obtain ⟨p, _, hp⟩ := TransverseContactRegret.exists_outer_affine
        hBF hBmeas hBcont hnull F x hF hx hc hactive initial
      exact ⟨outerGain F cost e, outerSlope F cost e, p, (hleft hel).1 initial, hp⟩
    · subst e
      obtain ⟨p, _, hp⟩ := TransverseContactRegret.exists_outer_affine
        hBF hBmeas hBcont hnull F x hF hx hc h13 initial
      exact ⟨outerGain F cost eta, outerSlope F cost eta, p, hcenter, hp⟩
    · let ho := FourThresholdReward.ordered_of_rootOrder hs.2
      let p := PolicyInitializationGain.transfer
        (FrozenFourThresholdControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx ho) initial
      have hg := FourThresholdReward.gain_eq_of_calibration hF ho hs.1 harea
      refine ⟨C.gain e, FourThresholdLeverage.ellQ F
        (C.chart.gammaRoot (e, C.gain e, auxLevel F cost e))
        (C.chart.aRoot (e, C.gain e, auxLevel F cost e))
        (C.chart.zetaRoot (e, C.gain e, auxLevel F cost e))
        (C.chart.betaRoot (e, C.gain e, auxLevel F cost e)), p,
        (hright her).1 initial, ?_⟩
      intro d
      rw [show gain S levels (fun _ => 0) d cost hc.le p =
          gain S levels (fun _ => 0) d cost hc.le
            (FrozenFourThresholdControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx ho) from
        PolicyInitializationGain.gain_transfer S levels (fun _ => 0) d cost hc.le _ initial]
      simpa only [hg] using FrozenFourThresholdControl.frozen_gain_affine
        hBF hBmeas hBcont hnull F x hF hx ho cost hc e d
  obtain ⟨l, r, heta, hsub⟩ := he.exists_Ioo_subset
  refine ⟨l, r, heta.1, heta.2, ?_, ?_⟩
  · intro e he
    obtain ⟨v, _, _, hv, _⟩ := hsub he
    exact ⟨v, hv⟩
  · apply convexOn_of_support (convex_Ioo l r)
    intro e he
    obtain ⟨v, L, p, hv, hp⟩ := hsub he
    refine ⟨L, ?_⟩
    intro d hd
    obtain ⟨vd, _, _, hvd, _⟩ := hsub hd
    have hle := gain_le_value S levels (fun _ => 0) d cost hc.le p
    rw [hp d, show value S levels (fun _ => 0) d cost hc.le 𝓕 initial =
      (vd : EReal) from hvd] at hle
    change (V e).toReal + (d-e)*L ≤ (V d).toReal
    rw [hv, hvd, EReal.toReal_coe, EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.mp hle

/-- The same local convexity for the public a.e.-continuous Brownian input,
with the proved common-null-event repair in the original filtration. -/
theorem exists_convexOn_value_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2*cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta-2)) (initial : Fin 3) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    ∃ l r : ℝ, l < eta ∧ eta < r ∧
      (∀ e ∈ Ioo l r, ∃ v : ℝ,
        value S' levels (fun _ => 0) e cost hc.le 𝓕 initial = (v : EReal)) ∧
      ConvexOn ℝ (Ioo l r) (fun e =>
        (value S' levels (fun _ => 0) e cost hc.le 𝓕 initial).toReal) :=
  exists_convexOn_value (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc h13 h23 hQ h12 hgap initial

end ItoPort.ContactValueConvex
