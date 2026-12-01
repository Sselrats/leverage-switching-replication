import ItoPort.CIRLamperti

/-! # A measurable actual CIR path functional and restart identification

The map is the already constructed positive CIR process on the canonical
Gaussian coordinate space, not an assumed solution operator. Its actual
Lamperti equation is pulled back under the Brownian path law and deterministic
uniqueness identifies any positive solution of that equation. The final
random-start statement uses the original CIR equation on one event and
ordinary integral translation. Brownian future-law hypotheses are explicit;
they are supplied separately by stopping-time Brownian theorems.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRLampertiFunctional
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

def canonical (F a : ℝ) (hF : 1 < F) (ha : 0 < a) :
    CIRConstructedProcess.Solution (μ := gaussianLimit) measurable_brownian F a :=
  CIRConstructedProcess.construct isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian continuous_brownian F a hF ha

/-- An actual measurable path map on the canonical Gaussian sample space. -/
def pathMap (F a : ℝ) (hF : 1 < F) (ha : 0 < a)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := (canonical F a hF ha).process t w

theorem pathMap_measurable (F a : ℝ) (hF : 1 < F) (ha : 0 < a) :
    Measurable (pathMap F a hF ha) := by
  apply Measurable.of_eval
  intro t
  exact (canonical F a hF ha).measurable.comp (measurable_const.prodMk measurable_id)

def pathLaw (F a : ℝ) (hF : 1 < F) (ha : 0 < a) : Measure (ℝ≥0 → ℝ) :=
  gaussianLimit.map (pathMap F a hF ha)

theorem pathMap_hasLaw (F a : ℝ) (hF : 1 < F) (ha : 0 < a) :
    HasLaw (pathMap F a hF ha) (pathLaw F a hF ha) gaussianLimit :=
  ⟨(pathMap_measurable F a hF ha).aemeasurable, rfl⟩

/-- The actual canonical construction admits a common-driver square-root
contraction. This is a proved coupling estimate, not a continuity assumption
on the choice involved in constructing solutions. -/
theorem pathMap_sqrt_contraction (F a b : ℝ) (hF : 1 < F)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ w ∂gaussianLimit, ∀ t,
      |Real.sqrt (pathMap F a hF ha w t) - Real.sqrt (pathMap F b hF hb w t)| ≤
        |Real.sqrt a - Real.sqrt b| := by
  filter_upwards [CIRLamperti.formula isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian continuous_brownian F a hF ha,
    CIRLamperti.formula isBrownianReal_brownian.toIsPreBrownianReal
      measurable_brownian continuous_brownian F b hF hb] with w hea heb
  exact CIRLamperti.positive_path_contraction (F := F) (by linarith)
    (Real.continuous_sqrt.comp ((canonical F a hF ha).continuous w))
    (Real.continuous_sqrt.comp ((canonical F b hF hb).continuous w))
    (fun t => Real.sqrt_pos.2 ((canonical F a hF ha).positive t w))
    (fun t => Real.sqrt_pos.2 ((canonical F b hF hb).positive t w)) hea heb

section Pullback
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  (F a : ℝ) (hF : 1 < F) (ha : 0 < a)
  {W : Ω → ℝ≥0 → ℝ} (hW : HasLaw W gaussianLimit μ)
  (hWcont : ∀ ω, Continuous (W ω))

include hW hWcont

/-- Pullback of the canonical continuous Brownian modification agrees with
the continuous input on one event for every time. -/
theorem canonical_driver_eq : ∀ᵐ ω ∂μ, ∀ t, brownian t (W ω) = W ω t := by
  apply indistinguishable_of_modification
    (ae_of_all _ (fun ω => continuous_brownian (W ω)))
    (ae_of_all _ hWcont)
  intro t
  exact ae_of_ae_map hW.aemeasurable (p := fun w => brownian t w = w t)
    (by rw [hW.map_eq]; exact brownian_ae_eq_preBrownian t)

/-- The actual map satisfies the additive equation under any continuous
input with the proved canonical Brownian path law. -/
theorem pathMap_formula :
    ∀ᵐ ω ∂μ, ∀ t, Real.sqrt (pathMap F a hF ha (W ω) t) = Real.sqrt a +
      (∫ s, CIRLamperti.drift F (Real.sqrt (pathMap F a hF ha (W ω) s))
        ∂timeMeasure_T t) + CIRLamperti.noise F * (W ω t - W ω 0) := by
  have hp := CIRLamperti.formula isBrownianReal_brownian.toIsPreBrownianReal
    measurable_brownian continuous_brownian F a hF ha
  have he : ∀ᵐ ω ∂μ, ∀ t, Real.sqrt (pathMap F a hF ha (W ω) t) = Real.sqrt a +
      (∫ s, CIRLamperti.drift F (Real.sqrt (pathMap F a hF ha (W ω) s))
        ∂timeMeasure_T t) + CIRLamperti.noise F * (brownian t (W ω) - brownian 0 (W ω)) := by
    exact ae_of_ae_map hW.aemeasurable
      (p := fun w => ∀ t, Real.sqrt (pathMap F a hF ha w t) = Real.sqrt a +
        (∫ s, CIRLamperti.drift F (Real.sqrt (pathMap F a hF ha w s)) ∂timeMeasure_T t) +
        CIRLamperti.noise F * (brownian t w - brownian 0 w))
      (by rw [hW.map_eq]; exact hp)
  filter_upwards [he, canonical_driver_eq hW hWcont] with ω he hd t
  simpa only [hd] using he t

/-- A positive continuous solution is the concrete canonical path functional.
The only equation input here is the ordinary additive integral equation; the
actual CIR restart theorem below derives that input from the constructed SDE. -/
theorem identify {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ ω, Continuous (fun t => Y t ω)) (hYpos : ∀ t ω, 0 < Y t ω)
    (heY : ∀ᵐ ω ∂μ, ∀ t, Real.sqrt (Y t ω) = Real.sqrt a +
      (∫ s, CIRLamperti.drift F (Real.sqrt (Y s ω)) ∂timeMeasure_T t) +
      CIRLamperti.noise F * (W ω t - W ω 0)) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = pathMap F a hF ha (W ω) t := by
  filter_upwards [heY, pathMap_formula F a hF ha hW hWcont] with ω hYeq hPeq
  have he := CIRLamperti.positive_path_unique (F := F) (by linarith)
    (Real.continuous_sqrt.comp (hY ω))
    (Real.continuous_sqrt.comp ((canonical F a hF ha).continuous (W ω)))
    (fun t => Real.sqrt_pos.2 (hYpos t ω))
    (fun t => Real.sqrt_pos.2 ((canonical F a hF ha).positive t (W ω))) hYeq hPeq
  intro t
  have ht := congrFun he t
  exact (Real.sqrt_inj (hYpos t ω).le ((canonical F a hF ha).positive t (W ω)).le).mp ht

theorem hasLaw_of_formula {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ ω, Continuous (fun t => Y t ω)) (hYpos : ∀ t ω, 0 < Y t ω)
    (heY : ∀ᵐ ω ∂μ, ∀ t, Real.sqrt (Y t ω) = Real.sqrt a +
      (∫ s, CIRLamperti.drift F (Real.sqrt (Y s ω)) ∂timeMeasure_T t) +
      CIRLamperti.noise F * (W ω t - W ω 0)) :
    HasLaw (fun ω t => Y t ω) (pathLaw F a hF ha) μ := by
  apply ((pathMap_hasLaw F a hF ha).comp hW).congr
  filter_upwards [identify F a hF ha hW hWcont hY hYpos heY] with ω he
  exact funext he
end Pullback

/-- The time-measure integral of a continuous path is its real interval
integral after the canonical extension by the value at zero. -/
theorem timeIntegral_eq_interval (f : ℝ≥0 → ℝ) (T : ℝ≥0) :
    (∫ t, f t ∂timeMeasure_T T) = ∫ t in 0..(T : ℝ), f t.toNNReal := by
  simpa only [Real.toNNReal_coe] using
    (CIRTimeBridge.intervalIntegral_eq T (fun r => f r.toNNReal)).symm

/-- Exact deterministic translation of genuine finite path integrals. -/
theorem timeIntegral_add {f : ℝ≥0 → ℝ} (hf : Continuous f) (s t : ℝ≥0) :
    (∫ r, f r ∂timeMeasure_T (s + t)) =
      (∫ r, f r ∂timeMeasure_T s) + (∫ r, f (s + r) ∂timeMeasure_T t) := by
  let fR : ℝ → ℝ := fun r => f r.toNNReal
  have hc : Continuous fR := hf.comp (by fun_prop)
  rw [timeIntegral_eq_interval, timeIntegral_eq_interval, timeIntegral_eq_interval]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (s + t))
  change (∫ r in 0..((s : ℝ) + t), fR r) = (∫ r in 0..(s : ℝ), fR r) + _
  rw [← he]
  congr 1
  rw [← show (∫ r in 0..(t : ℝ), fR ((s : ℝ) + r)) = ∫ r in (s : ℝ)..(s : ℝ) + t, fR r by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ)) fR (s : ℝ)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [fR, Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx

/-- The constructed process on any supplied continuous Brownian basis is
the same measurable canonical path map, almost surely at all times. -/
theorem constructed_pathMap : ∀ᵐ ω ∂μ, ∀ t,
    (S).process t ω = pathMap F x hF hx (fun s => B s ω) t :=
  identify F x hF hx
    (hB.hasLaw_gaussianLimit (Measurable.of_eval hBmeas).aemeasurable)
    hBcont (S).continuous (S).positive
    (CIRLamperti.formula hB hBmeas hBcont F x hF hx)

/-- In particular the entire actual path law is independent of the chosen
continuous Brownian realization. -/
theorem constructed_hasLaw :
    HasLaw (fun ω t => (S).process t ω) (pathLaw F x hF hx) μ :=
  hasLaw_of_formula F x hF hx
    (hB.hasLaw_gaussianLimit (Measurable.of_eval hBmeas).aemeasurable)
    hBcont (S).continuous (S).positive
    (CIRLamperti.formula hB hBmeas hBcont F x hF hx)

/-- The actual CIR equation holds after every finite start on one common
event. Only ordinary time integration is translated. -/
theorem shifted_formula :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, Real.sqrt ((S).process (s + t) ω) =
      Real.sqrt ((S).process s ω) +
        (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process (s + r) ω)) ∂timeMeasure_T t) +
        CIRLamperti.noise F * (B (s + t) ω - B s ω) := by
  filter_upwards [CIRLamperti.formula hB hBmeas hBcont F x hF hx] with ω he s t
  have hst := he (s + t)
  have hs := he s
  have hi := timeIntegral_add
    (CIRLamperti.drift_path_continuous hB hBmeas hBcont F x hF hx ω) s t
  change (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process r ω)) ∂timeMeasure_T (s + t)) =
    (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process r ω)) ∂timeMeasure_T s) +
    (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process (s + r) ω)) ∂timeMeasure_T t) at hi
  change Real.sqrt ((S).process (s + t) ω) = Real.sqrt x +
    (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process r ω)) ∂timeMeasure_T (s + t)) +
      CIRLamperti.noise F * (B (s + t) ω - B 0 ω) at hst
  change Real.sqrt ((S).process s ω) = Real.sqrt x +
    (∫ r, CIRLamperti.drift F (Real.sqrt ((S).process r ω)) ∂timeMeasure_T s) +
      CIRLamperti.noise F * (B s ω - B 0 ω) at hs
  rw [hi] at hst
  linarith

/-- Fixed-state restart identification from the actual CIR process and a
Brownian future path law. No CIR law or restarted SDE is assumed. The start
need not be a stopping time for this deterministic identification; stopping
is needed separately to prove the displayed future law. -/
theorem restart_identification {τ : Ω → ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (τ ω) ω = a)
    (hfuture : HasLaw (fun ω t => B (τ ω + t) ω - B (τ ω) ω) gaussianLimit μ) :
    ∀ᵐ ω ∂μ, ∀ t, (S).process (τ ω + t) ω =
      pathMap F a hF ha (fun s => B (τ ω + s) ω - B (τ ω) ω) t := by
  apply identify F a hF ha hfuture
    (fun ω => ((hBcont ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    (fun ω => ((S).continuous ω).comp (continuous_const.add continuous_id))
    (fun t ω => (S).positive (τ ω + t) ω)
  filter_upwards [shifted_formula hB hBmeas hBcont F x hF hx, hhit] with ω he hh t
  simpa only [hh, add_zero, sub_self, sub_zero, Function.comp_apply, Pi.add_apply, id_eq]
    using he (τ ω) t

theorem restart_hasLaw {τ : Ω → ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (τ ω) ω = a)
    (hfuture : HasLaw (fun ω t => B (τ ω + t) ω - B (τ ω) ω) gaussianLimit μ) :
    HasLaw (fun ω t => (S).process (τ ω + t) ω) (pathLaw F a hF ha) μ := by
  apply ((pathMap_hasLaw F a hF ha).comp hfuture).congr
  filter_upwards [restart_identification hB hBmeas hBcont F x hF hx ha hhit hfuture] with ω he
  exact funext he

/-- Independence of a Brownian future from a past observable transfers to
the actual restarted CIR path through the proved measurable path map. -/
theorem restart_indepFun {E : Type*} [MeasurableSpace E]
    {Z : Ω → E} {τ : Ω → ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (τ ω) ω = a)
    (hfuture : HasLaw (fun ω t => B (τ ω + t) ω - B (τ ω) ω) gaussianLimit μ)
    (hindep : IndepFun Z (fun ω t => B (τ ω + t) ω - B (τ ω) ω) μ) :
    IndepFun Z (fun ω t => (S).process (τ ω + t) ω) μ := by
  have hi := hindep.comp measurable_id (pathMap_measurable F a hF ha)
  apply hi.congr (ae_of_all _ (fun _ => rfl))
  filter_upwards [restart_identification hB hBmeas hBcont F x hF hx ha hhit hfuture] with ω he
  exact (funext he).symm
end Actual

end ItoPort.CIRLampertiFunctional
