import ItoPort.PolicyTimeChange
import ItoPort.CIRClockScaling
import ItoPort.ExtendedPayoffScaling
import ItoPort.ERealClockScaling
import Switching.PhysicalValue

/-!
The actual CIR state and full admissible policies in physical state/time units.
This module transports the actual reward and extended payoff, including infinite
expected counts. Identification of the rescaled driving stochastic integral is
a separate SDE statement; no such identity is assumed in these payoff results.
-/

noncomputable section
namespace ItoPort.PhysicalCIRControl
open MeasureTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)

def state (theta : ℝ) (kappa : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  theta * S.process (kappa * t) ω

theorem state_measurable (theta : ℝ) (kappa : ℝ≥0) :
    Measurable (Function.uncurry (state S theta kappa)) :=
  measurable_const.mul (S.measurable.comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd))

theorem state_integrable_prod (theta : ℝ) (kappa : ℝ≥0) (hk : 0 < kappa) (T : ℝ≥0) :
    Integrable (Function.uncurry (state S theta kappa)) ((timeMeasure_T T).prod μ) :=
  CIRClockScaling.integrable_prod_scaled_state theta kappa hk T S.measurable (S.integrable_prod _)

def filtration (kappa : ℝ≥0) (hk : 0 < kappa) (𝓕 : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ :=
  PolicyTimeChange.filtration (OrderIso.mulLeft₀ kappa hk) 𝓕

variable (theta : ℝ) (kappa : ℝ≥0) (hk : 0 < kappa)
  {𝓕 : Filtration ℝ≥0 mΩ} {initial : Label}

def toPhysical (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    CIRSwitchingControl.Policy (μ := μ) (filtration kappa hk 𝓕) initial :=
  PolicyTimeChange.transport (OrderIso.mulLeft₀ kappa hk) (fun _ => rfl) p

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
theorem toPhysical_count (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.count (toPhysical kappa hk p).times T ω =
      SwitchingCount.count p.times (kappa * T) ω :=
  PolicyTimeChange.transport_count (OrderIso.mulLeft₀ kappa hk) (fun _ => rfl) p T ω

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
theorem toPhysical_process (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (T : ℝ≥0) (ω : Ω) :
    (toPhysical kappa hk p).process T ω = p.process (kappa * T) ω :=
  PolicyTimeChange.transport_process (OrderIso.mulLeft₀ kappa hk) (fun _ => rfl) p T ω

variable (level fee : Label → ℝ) (b d : ℝ) (hd : 0 ≤ d)

def finiteGain (p : CIRSwitchingControl.Policy (μ := μ) (filtration kappa hk 𝓕) initial)
    (T : ℝ≥0) : EReal :=
  SwitchingRewardIntegrability.expectedGain level fee b p.times p.times_measurable
    p.process (state S theta kappa) p.process_measurable (state_measurable S theta kappa)
    (state_integrable_prod S theta kappa hk) d hd T

def gain (p : CIRSwitchingControl.Policy (μ := μ) (filtration kappa hk 𝓕) initial) : EReal :=
  liminf (fun T : ℝ => finiteGain S theta kappa hk level fee b d hd p T.toNNReal / (T : EReal)) atTop

def value (𝓕 : Filtration ℝ≥0 mΩ) (initial : Label) : EReal :=
  ⨆ p : CIRSwitchingControl.Policy (μ := μ) (filtration kappa hk 𝓕) initial,
    gain S theta kappa hk level fee b d hd p

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem runningReward_toPhysical (hθ : 0 < theta)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) :
    SwitchingRewardIntegrability.runningReward level fee b
      (toPhysical kappa hk p).process (state S theta kappa) T ω =
    theta / (kappa : ℝ) * SwitchingRewardIntegrability.runningReward level
      (fun i => fee i / theta) (b / theta) p.process S.process (kappa * T) ω := by
  unfold SwitchingRewardIntegrability.runningReward
  have he : (fun t => SwitchingRewardIntegrability.rewardRate level fee b
      (toPhysical kappa hk p).process (state S theta kappa) t ω) =
      fun t => theta * SwitchingRewardIntegrability.rewardRate level
        (fun i => fee i / theta) (b / theta) p.process S.process (kappa * t) ω := by
    funext t
    simp only [SwitchingRewardIntegrability.rewardRate, toPhysical_process, state]
    exact Switching.PhysicalValue.reward_scale theta hθ.ne' level fee b _ _
  rw [he, integral_const_mul, CIRClockScaling.integral_mul_clock kappa hk T
    (fun t => SwitchingRewardIntegrability.rewardRate level
      (fun i => fee i / theta) (b / theta) p.process S.process t ω)]
  ring

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem payoff_toPhysical (hθ : 0 < theta)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) :
    ExtendedPayoff.payoff d (SwitchingRewardIntegrability.runningReward level fee b
      (toPhysical kappa hk p).process (state S theta kappa) T)
      (SwitchingCount.count (toPhysical kappa hk p).times T) ω =
    (theta / (kappa : ℝ)) * ExtendedPayoff.payoff ((kappa : ℝ) * d / theta)
      (SwitchingRewardIntegrability.runningReward level (fun i => fee i / theta) (b / theta)
        p.process S.process (kappa * T)) (SwitchingCount.count p.times (kappa * T)) ω := by
  have hkR : (kappa : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold ExtendedPayoff.payoff
  rw [runningReward_toPhysical S theta kappa hk level fee b hθ, toPhysical_count]
  field_simp

theorem finiteGain_toPhysical (hθ : 0 < theta)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) :
    finiteGain S theta kappa hk level fee b d hd (toPhysical kappa hk p) T =
      ((theta / (kappa : ℝ) : ℝ) : EReal) *
        CIRSwitchingControl.finiteGain S level (fun i => fee i / theta) (b / theta)
          ((kappa : ℝ) * d / theta) (div_nonneg (mul_nonneg kappa.coe_nonneg hd) hθ.le)
          p (kappa * T) := by
  let R := SwitchingRewardIntegrability.runningReward level (fun i => fee i / theta)
    (b / theta) p.process S.process (kappa * T)
  let N := SwitchingCount.count p.times (kappa * T)
  have hR : Integrable R μ := SwitchingRewardIntegrability.runningReward_integrable
    level (fun i => fee i / theta) (b / theta) p.process_measurable S.measurable _ (S.integrable_prod _)
  have hN : Measurable N := SwitchingCount.measurable_count p.times p.times_measurable _
  have hc : 0 ≤ (kappa : ℝ) * d / theta := div_nonneg (mul_nonneg kappa.coe_nonneg hd) hθ.le
  have hY := ExtendedPayoff.payoff_aestronglyMeasurable hR hN ((kappa : ℝ) * d / theta)
  have hp := ExtendedPayoff.positivePart_integrable hR hN hc
  have ha : 0 ≤ theta / (kappa : ℝ) := div_nonneg hθ.le kappa.coe_nonneg
  let Rp := SwitchingRewardIntegrability.runningReward level fee b
    (toPhysical kappa hk p).process (state S theta kappa) T
  let Np := SwitchingCount.count (toPhysical kappa hk p).times T
  have hRp : Integrable Rp μ := SwitchingRewardIntegrability.runningReward_integrable level fee b
    (toPhysical kappa hk p).process_measurable (state_measurable S theta kappa) T
    (state_integrable_prod S theta kappa hk T)
  have hNp : Measurable Np := SwitchingCount.measurable_count
    (toPhysical kappa hk p).times (toPhysical kappa hk p).times_measurable _
  change ExtendedPayoff.expectation μ (ExtendedPayoff.payoff d Rp Np)
      (ExtendedPayoff.payoff_aestronglyMeasurable hRp hNp d)
      (ExtendedPayoff.positivePart_integrable hRp hNp hd) =
    ((theta / (kappa : ℝ) : ℝ) : EReal) *
      ExtendedPayoff.expectation μ (ExtendedPayoff.payoff ((kappa : ℝ) * d / theta) R N) hY hp
  rw [← ExtendedPayoffScaling.expectation_const_mul hY hp ha]
  exact ExtendedPayoffScaling.expectation_congr_ae
    (ExtendedPayoff.payoff_aestronglyMeasurable hRp hNp d)
    (ExtendedPayoff.positivePart_integrable hRp hNp hd)
    (hY.const_mul _) (ExtendedPayoffScaling.positivePart_const_mul hp ha)
    (ae_of_all μ (payoff_toPhysical S theta kappa hk level fee b d hθ p T))

/-- Physical long-run expected growth is theta times normalized growth,
with normalized intervention cost kappa*d/theta. -/
theorem gain_toPhysical (hθ : 0 < theta)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    gain S theta kappa hk level fee b d hd (toPhysical kappa hk p) =
      (theta : EReal) * CIRSwitchingControl.gain S level (fun i => fee i / theta) (b / theta)
        ((kappa : ℝ) * d / theta) (div_nonneg (mul_nonneg kappa.coe_nonneg hd) hθ.le) p := by
  have hkR : (0 : ℝ) < kappa := by exact_mod_cast hk
  let f : ℝ → EReal := fun T => CIRSwitchingControl.finiteGain S level
    (fun i => fee i / theta) (b / theta) ((kappa : ℝ) * d / theta)
    (div_nonneg (mul_nonneg kappa.coe_nonneg hd) hθ.le) p T.toNNReal / (T : EReal)
  have he (T : ℝ) :
      finiteGain S theta kappa hk level fee b d hd (toPhysical kappa hk p) T.toNNReal /
        (T : EReal) = (theta : EReal) * f ((kappa : ℝ) * T) := by
    rw [finiteGain_toPhysical S theta kappa hk level fee b d hd hθ,
      ERealClockScaling.scaled_average]
    simp only [f, Real.toNNReal_mul kappa.coe_nonneg, Real.toNNReal_coe]
  unfold gain
  simp_rw [he]
  rw [ExtendedPayoffScaling.liminf_const_mul atTop _ hθ.le,
    ERealClockScaling.liminf_mul_clock (kappa : ℝ) hkR]
  rfl

/-- Equality of suprema over the full actual admissible classes in both clocks. -/
theorem value_eq_normalized (hθ : 0 < theta) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Label) :
    value S theta kappa hk level fee b d hd 𝓕 initial =
      (theta : EReal) * CIRSwitchingControl.value S level (fun i => fee i / theta) (b / theta)
        ((kappa : ℝ) * d / theta) (div_nonneg (mul_nonneg kappa.coe_nonneg hd) hθ.le) 𝓕 initial := by
  let e := PolicyTimeChange.policyEquiv (μ := μ) (OrderIso.mulLeft₀ kappa hk)
    (𝓕 := 𝓕) (𝓖 := filtration kappa hk 𝓕) (fun _ => rfl) initial
  unfold value
  rw [← e.iSup_comp]
  change (⨆ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
    gain S theta kappa hk level fee b d hd (toPhysical kappa hk p)) = _
  simp_rw [gain_toPhysical S theta kappa hk level fee b d hd hθ]
  exact ERealClockScaling.iSup_scale theta hθ _

end ItoPort.PhysicalCIRControl
