import ItoPort.FourThresholdCycleCount
import ItoPort.FourThresholdFailureCount
import ItoPort.CIRStoppingRestartEvent

/-! # Expected actual intervention count of the a-start four-threshold cycle

The observable is the literal finite policy count, evaluated at the literal
first beta hit. Its canonical measurability is proved directly. Its genuine
integrability and mean are transported from the proved actual iid trials,
then fixed-state stopping restart transfers it after the first zeta hit.
The pathwise cycle decomposition supplies the two additional interventions.
-/
set_option quotPrecheck false
noncomputable section
namespace ItoPort.CIRFourThresholdCycleCount
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

/-- Real-valued actual middle-start count before the first beta hit. -/
def middleCount {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ) (ω : Ω) : ℝ :=
  SwitchingCount.count (FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1))
    ((hittingAfter X {beta} 0 ω).untopD 0) ω

theorem middleCount_path_congr {Ω Λ : Type*} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Λ → ℝ}
    (gamma a zeta beta : ℝ) {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) :
    middleCount X gamma a zeta beta ω = middleCount Y gamma a zeta beta v := by
  apply congrArg Nat.cast
  unfold SwitchingCount.count
  apply congrArg Set.ncard
  ext n
  change (1 ≤ n ∧ _ ≤ _) ↔ (1 ≤ n ∧ _ ≤ _)
  rw [(FourThresholdOccupationRenewal.history_path_congr gamma a zeta beta hXY
    (L₀ := fun _ => 1) (K₀ := fun _ => 1) rfl n).1,
    FourThresholdOccupationRenewal.hittingAfter_path_congr hXY {beta} 0]

def functional (gamma a zeta beta : ℝ) (w : ℝ≥0 → ℝ) : ℝ :=
  middleCount (fun (t : ℝ≥0) (_ : Unit) => w t) gamma a zeta beta ()

theorem functional_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (gamma a zeta beta : ℝ) (ω : Ω) :
    functional gamma a zeta beta (fun t => X t ω) = middleCount X gamma a zeta beta ω :=
  middleCount_path_congr gamma a zeta beta (fun _ => rfl)

theorem canonical_measurable (F zeta : ℝ) (hF : 1 < F) (hz : 0 < zeta)
    (gamma a beta : ℝ) :
    Measurable (fun w => functional gamma a zeta beta (CIRLampertiFunctional.pathMap F zeta hF hz w)) := by
  let S := CIRLampertiFunctional.canonical F zeta hF hz
  have hτ (n : ℕ) (_ : 1 ≤ n) := (FourThresholdPolicy.times_isStoppingTime
    gamma a zeta beta (fun _ => (1 : Fin 3)) S.adapted S.continuous measurable_const n).measurable'
  have hH := (CIRRegenerativeTimes.canonicalHit_measurable F zeta hF hz beta).untopD 0
  have hm := (SwitchingLabel.measurable_uncurry_count _ hτ).comp (hH.prodMk measurable_id)
  have hc : Measurable (middleCount S.process gamma a zeta beta) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp hm
  have he : (fun w => functional gamma a zeta beta (CIRLampertiFunctional.pathMap F zeta hF hz w)) =
      middleCount S.process gamma a zeta beta := by
    funext w
    exact functional_eq S.process gamma a zeta beta w
  rw [he]
  exact hc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma a zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)

local notation "ha" => lt_trans hg hga
local notation "hz" => lt_trans (lt_trans hg hga) haz
local notation "Sz" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz
local notation "Xa" => ActualCIRControl.solution hBF hcont hnull F a hF ha
local notation "Ψ" => (fun w => functional gamma a zeta beta (CIRLampertiFunctional.pathMap F zeta hF hz w))

include hBF hcont hnull haz hzb

/-- Canonical count integrability is proved from actual trials, using the
actual Brownian path law and actual all-time restart identification. -/
theorem canonical_integrable_mean :
    Integrable Ψ gaussianLimit ∧ (∫ w, Ψ w ∂gaussianLimit) =
      1+2*((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma)) := by
  let τ₀ : Ω → WithTop ℝ≥0 := fun _ => (0 : ℝ≥0)
  let W : Ω → (ℝ≥0 → ℝ) := fun ω t => BrownianStoppingRestartAE.future (B := B) τ₀ t ω
  have ht : IsStoppingTime 𝓕 τ₀ := isStoppingTime_const 𝓕 (0 : ℝ≥0)
  have hf : ∀ᵐ ω ∂μ, τ₀ ω ≠ ⊤ := ae_of_all _ fun _ => WithTop.coe_ne_top
  have hW : HasLaw W gaussianLimit μ := BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull ht hf
  have hp := CIRStoppingRestart.path_identification hBF hcont hnull F zeta hF hz ht hf hz
    (ae_of_all _ fun ω => (Sz).initial ω)
  have heq : (Ψ ∘ W) =ᵐ[μ] middleCount (Sz).process gamma a zeta beta := by
    filter_upwards [hp] with ω hω
    have hp' : ∀ t, (Sz).process t ω = CIRLampertiFunctional.pathMap F zeta hF hz (W ω) t := by
      simpa only [τ₀,BrownianStoppingRestartAE.finiteTime,WithTop.untopD_coe,zero_add,W] using hω
    exact (functional_eq (Sz).process gamma a zeta beta ω).symm.trans
      (congrArg (functional gamma a zeta beta) (funext hp')) |>.symm
  obtain ⟨hi,he⟩ := FourThresholdFailureCount.intervention_count_integrable_and_integral
    hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb
  have hcomp : Integrable (Ψ ∘ W) μ := hi.congr (Filter.EventuallyEq.symm heq)
  have hm := canonical_measurable F zeta hF hz gamma a beta
  have himap := (integrable_map_measure hm.aestronglyMeasurable hW.aemeasurable).2 hcomp
  rw [hW.map_eq] at himap
  refine ⟨himap,?_⟩
  rw [←hW.integral_comp hm.aestronglyMeasurable,integral_congr_ae heq]
  exact he

/-- Actual a-start policy count at its literal return to a after beta. -/
def cycleCount (ω : Ω) : ℝ :=
  SwitchingCount.count (FourThresholdPolicy.times (Xa).process gamma a zeta beta (fun _ => 2))
    ((FourThresholdCycleRotation.returnTime (Xa).process a beta ω).untopD 0) ω

/-- The manuscript's actual cycle switch count is integrable and has mean
three compulsory switches plus twice the geometric failure ratio. -/
theorem cycleCount_integrable_and_integral :
    Integrable (cycleCount hBF hcont hnull F gamma a zeta beta hF hg hga) μ ∧
    (∫ ω, cycleCount hBF hcont hnull F gamma a zeta beta hF hg hga ω ∂μ) =
      3+2*((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma)) := by
  let τz := ActualCIRHittingMean.firstHit hBF hcont hnull F a hF ha zeta
  let τb := ActualCIRHittingMean.firstHit hBF hcont hnull F a hF ha beta
  let s := BrownianStoppingRestartAE.finiteTime τz
  let Y := ThresholdCycleShift.shift (Xa).process s
  have htz := ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F a hF ha zeta
  have htb := ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F a hF ha beta
  have hfz := (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F a hF ha zeta hz).1
  have hfb := (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F a hF ha beta ((hz).trans hzb)).1
  have hzs := BrownianStoppingRestartAE.coe_finiteTime_ae hfz
  have hbs := BrownianStoppingRestartAE.coe_finiteTime_ae hfb
  have hhit : ∀ᵐ ω ∂μ, (Xa).process (s ω) ω = zeta := by
    filter_upwards [hzs] with ω hω
    exact ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton (Xa).continuous hω.symm
  have hhitb : ∀ᵐ ω ∂μ, (Xa).process (BrownianStoppingRestartAE.finiteTime τb ω) ω = beta := by
    filter_upwards [hbs] with ω hω
    exact ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton (Xa).continuous hω.symm
  have hreturn := CIRRegenerativeTimes.hitAfter_finite hBF hcont hnull F a hF ha htb hfb
    ((hz).trans hzb) hhitb a ha
  have hupper : FourThresholdCycleRotation.upperTime (Xa).process beta = τb := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe {beta} rfl
  have hret : ∀ᵐ ω ∂μ, FourThresholdCycleRotation.returnTime (Xa).process a beta ω ≠ ⊤ := by
    simpa only [FourThresholdCycleRotation.returnTime,hupper] using hreturn
  have hrs := BrownianStoppingRestartAE.coe_finiteTime_ae hret
  obtain ⟨hci,hce⟩ := canonical_integrable_mean hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb
  have he := CIRStoppingRestartEvent.expected_functional_on_event hBF hcont hnull F a hF ha
    htz hfz hz (A := univ) MeasurableSet.univ (hhit.mono fun _ h _ => h)
    (canonical_measurable F zeta hF hz gamma a beta) hci
  have hobs : (fun ω => functional gamma a zeta beta (fun t => (Xa).process (s ω+t) ω)) =
      middleCount Y gamma a zeta beta := by
    funext ω
    exact functional_eq Y gamma a zeta beta ω
  rw [hobs] at he
  have hmean : Integrable (middleCount Y gamma a zeta beta) μ ∧
      (∫ ω, middleCount Y gamma a zeta beta ω ∂μ) =
        1+2*((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma)) := by
    simpa only [indicator_univ,probReal_univ,one_mul,hce] using he
  have heq : cycleCount hBF hcont hnull F gamma a zeta beta hF hg hga =ᵐ[μ]
      fun ω => 2+middleCount Y gamma a zeta beta ω := by
    filter_upwards [hzs,hbs,hrs] with ω hzω hbω hrω
    have hs : FourThresholdPolicy.times (Xa).process gamma a zeta beta (fun _ => 2) 1 ω =
        (s ω : WithTop ℝ≥0) := by
      rw [FourThresholdCycleRotation.first_time,
        ThresholdHittingPolicy.hitAfterStopping_of_coe (X := (Xa).process)
          (S := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) {zeta} rfl]
      exact hzω.symm
    have hpath := FourThresholdCycleCount.cycle_count_eq_shifted_middle gamma a zeta beta
      hga haz hzb (Xa).continuous s ((Xa).initial ω) hs hbω.symm hrω.symm
    simpa only [cycleCount,middleCount,Y,BrownianStoppingRestartAE.finiteTime,
      Nat.cast_add,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℝ)) hpath
  have hi : Integrable (fun ω => 2+middleCount Y gamma a zeta beta ω) μ :=
    (integrable_const 2).add hmean.1
  refine ⟨hi.congr (Filter.EventuallyEq.symm heq),?_⟩
  rw [integral_congr_ae heq,integral_add (integrable_const 2) hmean.1,hmean.2]
  simp only [integral_const,probReal_univ,one_smul]
  ring

end ItoPort.CIRFourThresholdCycleCount
