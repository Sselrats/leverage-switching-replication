import ItoPort.CIRExitTrialCycles
import ItoPort.CIRRegenerativeMarks
import ItoPort.StoppedMarkIndependence

/-!
# Actual independent marked two-sided-exit CIR trials

The mark preserves the upper-exit flag jointly with the duration and bounded
occupation of the subsequent return to zeta. Success trials also return in
the counterfactual construction; restricting the marked reward to failure
removes exactly those extra returns. Independence is obtained from the
actual Brownian future at each zeta restart, not postulated for the marks.
-/

noncomputable section
namespace ItoPort.CIRExitTrialMarks
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open CIRExitTrialCycles
open scoped NNReal ENNReal Topology BoundedContinuousFunction

abbrev Mark := Bool × CIRRegenerativeMarks.Mark

/-- Literal upper-exit flag, evaluated at the actual stopped state. -/
def success {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (beta : ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Bool := by
  classical
  exact decide (stoppedValue X τ ω = beta)

/-- Completed trial mark. Its second component is the actual return leg. -/
def mark {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (f : CIRFeller.State →ᵇ ℝ)
    (gamma zeta beta : ℝ) (n : ℕ) (ω : Ω) : Mark :=
  (success X beta (exits X gamma zeta beta n) ω,
    CIRRegenerativeMarks.mark X f (exits X gamma zeta beta n)
      (starts X gamma zeta beta (n+1)) ω)

section Measurable
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
  (hcont : ∀ ω, Continuous (fun t => X t ω))

include hX hcont in
theorem success_measurable (beta : ℝ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.measurableSpace] (success X beta τ) := by
  classical
  have hm := measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hcont) hτ
  apply measurable_to_bool
  convert hm (measurableSet_singleton beta) using 1
  ext ω
  simp [success]

include hX hcont in
theorem mark_measurable (hpos : ∀ t ω, 0 < X t ω)
    (f : CIRFeller.State →ᵇ ℝ) (gamma zeta beta : ℝ) (n : ℕ) :
    Measurable[(starts_stopping hX hcont gamma zeta beta (n+1)).measurableSpace]
      (mark X f gamma zeta beta n) := by
  have he := exits_stopping hX hcont gamma zeta beta n
  have hr := starts_stopping hX hcont gamma zeta beta (n+1)
  have her : exits X gamma zeta beta n ≤ starts X gamma zeta beta (n+1) :=
    exit_le_next_start X gamma zeta beta n
  exact ((success_measurable hX hcont beta he).mono (he.measurableSpace_mono hr her) le_rfl).prodMk
    (CIRRegenerativeMarks.mark_measurable hX hcont hpos f he hr her)

end Measurable

/-- The concrete canonical trial mark on Gaussian path space. -/
def canonicalMark (F zeta : ℝ) (hF : 1 < F) (hz : 0 < zeta)
    (gamma beta : ℝ) (f : CIRFeller.State →ᵇ ℝ) : (ℝ≥0 → ℝ) → Mark :=
  mark (CIRLampertiFunctional.canonical F zeta hF hz).process f gamma zeta beta 0

theorem canonicalMark_measurable (F zeta : ℝ) (hF : 1 < F) (hz : 0 < zeta)
    (gamma beta : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    Measurable (canonicalMark F zeta hF hz gamma beta f) := by
  let S := CIRLampertiFunctional.canonical F zeta hF hz
  exact (mark_measurable S.adapted S.continuous S.positive f gamma zeta beta 0).mono
    (starts_stopping S.adapted S.continuous gamma zeta beta 1).measurableSpace_le le_rfl

def canonicalMarkLaw (F zeta : ℝ) (hF : 1 < F) (hz : 0 < zeta)
    (gamma beta : ℝ) (f : CIRFeller.State →ᵇ ℝ) : Measure Mark :=
  gaussianLimit.map (canonicalMark F zeta hF hz gamma beta f)

section Shift
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- A closed-target hit commutes with the actual finite path translation,
including arbitrary extended relative starts and absorbing infinity. -/
private theorem hitAfter_shift (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) {A : Set ℝ} (hA : IsClosed A)
    {U V : Ω → WithTop ℝ≥0} (ω : Ω)
    (hUV : U ω = (s ω : WithTop ℝ≥0) + V ω) :
    ThresholdHittingPolicy.hitAfterStopping X A U ω =
      (s ω : WithTop ℝ≥0) +
        ThresholdHittingPolicy.hitAfterStopping (ThresholdCycleShift.shift X s) A V ω := by
  cases hv : V ω with
  | top =>
    have hu : U ω=⊤ := by rw [hUV,hv,add_top]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_top A hu,
      ThresholdHittingPolicy.hitAfterStopping_of_top A hv,add_top]
  | coe v =>
    have hu : U ω=((s ω+v : ℝ≥0) : WithTop ℝ≥0) := by rw [hUV,hv,WithTop.coe_add]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe A hu,
      ThresholdHittingPolicy.hitAfterStopping_of_coe A hv]
    exact ThresholdCycleShift.hittingAfter_shift hX s hA v ω

end Shift

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hgz : gamma < zeta) (hzb : zeta < beta)

local notation "hz" => lt_trans hg hgz
local notation "S" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F zeta hF hz
local notation "C" => CIRLampertiFunctional.canonical F zeta hF hz
include hzb

/-- Every complete actual trial is the same canonical measurable functional
of the Brownian future at its own zeta start. -/
theorem mark_eq_canonical (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    mark (S).process f gamma zeta beta n =ᵐ[μ]
      fun ω => canonicalMark F zeta hF hz gamma beta f
        (fun t => BrownianStoppingRestartAE.future (B := B)
          (starts (S).process gamma zeta beta n) t ω) := by
  let τ := starts (S).process gamma zeta beta n
  let ε := exits (S).process gamma zeta beta n
  let ρ := starts (S).process gamma zeta beta (n+1)
  let st := BrownianStoppingRestartAE.finiteTime τ
  let W := fun ω t => BrownianStoppingRestartAE.future (B := B) τ t ω
  let Y := fun t ω => (C).process t (W ω)
  have ht := starts_stopping hS (S).continuous gamma zeta beta n
  have htf := starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n
  have hef := exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n
  have hrf := starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb (n+1)
  have hp := CIRStoppingRestart.path_identification hBF hcont hnull F zeta hF hz ht
    (htf.mono fun _ h => h.1) hz (htf.mono fun _ h => h.2)
  filter_upwards [hp,BrownianStoppingRestartAE.coe_finiteTime_ae (htf.mono fun _ h => h.1),hef,hrf]
    with ω hp hτ hε hρ
  have he0 := hitAfter_shift (S).continuous st
    (A := {gamma,beta}) (isClosed_singleton.union isClosed_singleton)
    (U := τ) (V := fun _ => (0 : WithTop ℝ≥0)) ω (by
      change τ ω = (st ω : WithTop ℝ≥0) + ((0 : ℝ≥0) : WithTop ℝ≥0)
      rw [←WithTop.coe_add,add_zero]
      exact hτ.symm)
  have hepath : exits (ThresholdCycleShift.shift (S).process st) gamma zeta beta 0 ω =
      exits Y gamma zeta beta 0 ω :=
    ThresholdCycleShift.hitAfterStopping_congr hp {gamma,beta} rfl
  change ε ω = (st ω : WithTop ℝ≥0) +
    exits (ThresholdCycleShift.shift (S).process st) gamma zeta beta 0 ω at he0
  have hr0 := hitAfter_shift (S).continuous st (A := {zeta}) isClosed_singleton
    (U := ε) (V := exits (ThresholdCycleShift.shift (S).process st) gamma zeta beta 0) ω he0
  have hrpath : starts (ThresholdCycleShift.shift (S).process st) gamma zeta beta 1 ω =
      starts Y gamma zeta beta 1 ω :=
    ThresholdCycleShift.hitAfterStopping_congr hp {zeta} hepath
  change ρ ω = (st ω : WithTop ℝ≥0) +
    starts (ThresholdCycleShift.shift (S).process st) gamma zeta beta 1 ω at hr0
  rw [hepath] at he0
  rw [hrpath] at hr0
  change ε ω = (st ω : WithTop ℝ≥0) + exits (C).process gamma zeta beta 0 (W ω) at he0
  change ρ ω = (st ω : WithTop ℝ≥0) + starts (C).process gamma zeta beta 1 (W ω) at hr0
  have hce : exits (C).process gamma zeta beta 0 (W ω) ≠ ⊤ := by
    intro h
    have : ε ω=⊤ := by rw [he0,h,add_top]
    exact hε.1 this
  have hcr : starts (C).process gamma zeta beta 1 (W ω) ≠ ⊤ := by
    intro h
    have : ρ ω=⊤ := by rw [hr0,h,add_top]
    exact hρ.1 this
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hce
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hcr
  have he : ε ω=((st ω+u : ℝ≥0) : WithTop ℝ≥0) := by rw [he0,←hu,WithTop.coe_add]
  have hr : ρ ω=((st ω+v : ℝ≥0) : WithTop ℝ≥0) := by rw [hr0,←hv,WithTop.coe_add]
  have hstate : stoppedValue (S).process ε ω =
      stoppedValue (C).process (exits (C).process gamma zeta beta 0) (W ω) := by
    simp only [stoppedValue,he,←hu,WithTop.untopA,WithTop.untopD_coe]
    exact hp u
  have hL : StoppingTimeFiniteMean.realTime ρ ω - StoppingTimeFiniteMean.realTime ε ω =
      StoppingTimeFiniteMean.realTime (starts (C).process gamma zeta beta 1) (W ω) -
        StoppingTimeFiniteMean.realTime (exits (C).process gamma zeta beta 0) (W ω) := by
    simp only [StoppingTimeFiniteMean.realTime,hr,he,←hv,←hu,WithTop.untopD_coe,NNReal.coe_add]
    ring
  have hY (t : ℝ≥0) : CIRCycleOccupation.primitive (CIRRegenerativeMarks.rate (S).process f)
      (st ω+t) ω = CIRCycleOccupation.primitive (CIRRegenerativeMarks.rate (S).process f) (st ω) ω +
        CIRCycleOccupation.primitive (CIRRegenerativeMarks.rate (C).process f) t (W ω) := by
    rw [CIRCycleOccupation.primitive_add
      (CIRRegenerativeMarks.rate_continuous (S).continuous (S).positive f)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg (CIRGammaState.lift f) (hp t)
  have hO : CIRCycleOccupation.atStop (CIRRegenerativeMarks.rate (S).process f) ρ ω -
      CIRCycleOccupation.atStop (CIRRegenerativeMarks.rate (S).process f) ε ω =
      CIRCycleOccupation.atStop (CIRRegenerativeMarks.rate (C).process f)
        (starts (C).process gamma zeta beta 1) (W ω) -
      CIRCycleOccupation.atStop (CIRRegenerativeMarks.rate (C).process f)
        (exits (C).process gamma zeta beta 0) (W ω) := by
    simp only [CIRCycleOccupation.atStop_eq_integral,hr,he,←hv,←hu,WithTop.untopD_coe]
    change CIRCycleOccupation.primitive _ (st ω+v) ω -
      CIRCycleOccupation.primitive _ (st ω+u) ω = _
    rw [hY v,hY u]
    dsimp only [CIRCycleOccupation.primitive]
    ring
  apply Prod.ext
  · change decide (stoppedValue (S).process ε ω=beta) =
      decide (stoppedValue (C).process (exits (C).process gamma zeta beta 0) (W ω)=beta)
    rw [hstate]
  · exact Prod.ext hL (Prod.ext hO (congrArg (‖f‖ * ·) hL))

/-- Each actual trial has one fixed, explicitly constructed marked law. -/
theorem mark_hasLaw (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    HasLaw (mark (S).process f gamma zeta beta n)
      (canonicalMarkLaw F zeta hF hz gamma beta f) μ := by
  have hM : HasLaw (canonicalMark F zeta hF hz gamma beta f)
      (canonicalMarkLaw F zeta hF hz gamma beta f) gaussianLimit :=
    ⟨(canonicalMark_measurable F zeta hF hz gamma beta f).aemeasurable,rfl⟩
  have hτ := starts_stopping hS (S).continuous gamma zeta beta n
  have hf := (starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n).mono
    (fun _ h => h.1)
  exact (hM.comp (BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hf)).congr
    (mark_eq_canonical hBF hcont hnull F gamma zeta beta hF hg hgz hzb f n)

/-- Independence of a completed trial from every actual observable at its start. -/
theorem mark_indepFun (f : CIRFeller.State →ᵇ ℝ) (n : ℕ)
    {E : Type*} [MeasurableSpace E] {Z : Ω → E}
    (hZ : Measurable[(starts_stopping hS (S).continuous gamma zeta beta n).measurableSpace] Z) :
    IndepFun Z (mark (S).process f gamma zeta beta n) μ := by
  have hτ := starts_stopping hS (S).continuous gamma zeta beta n
  have hf := (starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n).mono
    (fun _ h => h.1)
  have hi := (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hf hZ).comp
    measurable_id (canonicalMark_measurable F zeta hF hz gamma beta f)
  exact hi.congr EventuallyEq.rfl
    (mark_eq_canonical hBF hcont hnull F gamma zeta beta hF hg hgz hzb f n).symm

/-- The whole counterfactual sequence consists of independent marked trials. -/
theorem marks_iIndepFun (f : CIRFeller.State →ᵇ ℝ) :
    iIndepFun (mark (S).process f gamma zeta beta) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => starts_stopping hS (S).continuous gamma zeta beta (n+1))
    (fun ω n m hnm => starts_mono (S).process gamma zeta beta ω (Nat.add_le_add_right hnm 1))
    (mark_measurable hS (S).continuous (S).positive f gamma zeta beta)
  intro n
  let hτ := starts_stopping hS (S).continuous gamma zeta beta (n+1)
  have hZ : @Measurable Ω Ω hτ.measurableSpace hτ.measurableSpace id := measurable_id
  have hi := @mark_indepFun Ω mΩ μ _ B 𝓕 hBF hcont hnull F gamma zeta beta hF hg hgz hzb
    f (n+1) Ω hτ.measurableSpace id hZ
  simpa only [IndepFun,Kernel.IndepFun,MeasurableSpace.comap_id,Indep] using hi

/-- Identical distribution is derived from the common actual marked law. -/
theorem marks_identDistrib (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    IdentDistrib (mark (S).process f gamma zeta beta n)
      (mark (S).process f gamma zeta beta 0) μ μ := by
  have hn := mark_hasLaw hBF hcont hnull F gamma zeta beta hF hg hgz hzb f n
  have h0 := mark_hasLaw hBF hcont hnull F gamma zeta beta hF hg hgz hzb f 0
  exact ⟨hn.aemeasurable,h0.aemeasurable,hn.map_eq.trans h0.map_eq.symm⟩

end Actual
end ItoPort.CIRExitTrialMarks
