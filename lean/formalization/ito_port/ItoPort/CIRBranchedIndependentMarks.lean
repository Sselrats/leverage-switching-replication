import ItoPort.CIRBranchedMarkShift
import ItoPort.CIRBranchedRegeneration
import ItoPort.CIRBranchedEntranceMarks
import ItoPort.CIRRegenerativeFunctional
import ItoPort.StoppedMarkIndependence

/-! # Actual iid charged marks at branched returns

The marks are the literal duration, signed net reward and absolute variation
on consecutive returns of the same supplied CIR. Their common law and joint
independence follow from stopped Brownian restart and exact path translation.
The zero lower boundary is included through its actual unreachable-branch
construction. No desired mark law or iid premise is imposed in the final APIs.
-/
noncomputable section
namespace ItoPort.CIRBranchedIndependentMarks
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedCycleMarkedMoments CIRBranchedRegeneration
open scoped NNReal

/-- Cycle zero is already a complete cycle; there is no entry mark here. -/
def marks {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dL dU : ℝ)
    (f : Sources) (cL cU : ℕ) (cost : ℝ) (n : ℕ) : Ω → Mark :=
  fromMark X gamma z beta dL dU f cL cU cost (times X gamma z beta dL dU n)

def observable (gamma z beta dL dU : ℝ) (f : Sources)
    (cL cU : ℕ) (cost : ℝ) (Y : ℝ≥0 → ℝ) : Mark :=
  fromMark (fun t (_ : Unit) => Y t) gamma z beta dL dU f cL cU cost (fun _ => 0) ()

theorem observable_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (gamma z beta dL dU : ℝ) (f : Sources) (cL cU : ℕ) (cost : ℝ) (ω : Ω) :
    observable gamma z beta dL dU f cL cU cost (fun t => X t ω) =
      fromMark X gamma z beta dL dU f cL cU cost (fun _ => 0) ω := rfl

def canonicalMark (F z : ℝ) (hF : 1 < F) (hz : 0 < z)
    (gamma beta dL dU : ℝ) (f : Sources) (cL cU : ℕ) (cost : ℝ) : (ℝ≥0 → ℝ) → Mark :=
  fromMark (CIRLampertiFunctional.canonical F z hF hz).process gamma z beta dL dU
    f cL cU cost (fun _ => 0)

theorem canonicalMark_measurable (F z : ℝ) (hF : 1 < F) (hz : 0 < z)
    (gamma beta dL dU : ℝ) (f : Sources) (hf : ∀ i, Continuous (f i))
    (cL cU : ℕ) (cost : ℝ) :
    Measurable (canonicalMark F z hF hz gamma beta dL dU f cL cU cost) := by
  let S := CIRLampertiFunctional.canonical F z hF hz
  have h0 := isStoppingTime_const
    (MathFin.ItoIntegralProcessLocalMartingaleGeneral.augFiltration
      (μ := gaussianLimit) measurable_brownian) (0 : ℝ≥0)
  exact (fromMark_stopped_measurable S.adapted S.continuous gamma z beta dL dU f hf h0
    cL cU cost).mono
    (returnFrom_stopping S.adapted S.continuous gamma z beta dL dU h0).measurableSpace_le le_rfl

def canonicalLaw (F z : ℝ) (hF : 1 < F) (hz : 0 < z)
    (gamma beta dL dU : ℝ) (f : Sources) (cL cU : ℕ) (cost : ℝ) : Measure Mark :=
  gaussianLimit.map (canonicalMark F z hF hz gamma beta dL dU f cL cU cost)

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F z : ℝ) (hF : 1 < F) (hz : 0 < z)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz

/-- A finite completed mark is the same observable of the actual shifted path. -/
theorem fromMark_eq_observable (gamma beta dL dU : ℝ) (f : Sources)
    (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hreturn : ∀ᵐ ω ∂μ, returnFrom (S).process gamma z beta dL dU τ ω ≠ ⊤) :
    fromMark (S).process gamma z beta dL dU f cL cU cost τ =ᵐ[μ]
      fun ω => observable gamma z beta dL dU f cL cU cost
        (fun t => (S).process (BrownianStoppingRestartAE.finiteTime τ ω + t) ω) := by
  filter_upwards [BrownianStoppingRestartAE.coe_finiteTime_ae hfinite, hreturn] with ω ht hr
  exact (CIRBranchedMarkShift.fromMark_shift (S).continuous
    (BrownianStoppingRestartAE.finiteTime τ) gamma z beta dL dU f hf cL cU cost ht.symm hr).trans
      (observable_eq _ gamma z beta dL dU f cL cU cost ω).symm

/-- Generic intermediate: actual finite start and return, with the common state z. -/
theorem fromMark_hasLaw_of_finite_state (gamma beta dL dU : ℝ) (f : Sources)
    (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hstate : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = z)
    (hreturn : ∀ᵐ ω ∂μ, returnFrom (S).process gamma z beta dL dU τ ω ≠ ⊤) :
    HasLaw (fromMark (S).process gamma z beta dL dU f cL cU cost τ)
      (canonicalLaw F z hF hz gamma beta dL dU f cL cU cost) μ := by
  have hm := canonicalMark_measurable F z hF hz gamma beta dL dU f hf cL cU cost
  have h := CIRRegenerativeFunctional.observable_hasLaw hBF hcont hnull F z hF hz
    hτ hfinite hz hstate (observable gamma z beta dL dU f cL cU cost) hm
  exact h.congr (fromMark_eq_observable hBF hcont hnull F z hF hz gamma beta dL dU f hf
    cL cU cost hfinite hreturn)

theorem fromMark_indepFun_of_finite_state (gamma beta dL dU : ℝ) (f : Sources)
    (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hstate : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = z)
    (hreturn : ∀ᵐ ω ∂μ, returnFrom (S).process gamma z beta dL dU τ ω ≠ ⊤)
    {D : Type*} [MeasurableSpace D] {Z : Ω → D} (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (fromMark (S).process gamma z beta dL dU f cL cU cost τ) μ := by
  have hm := canonicalMark_measurable F z hF hz gamma beta dL dU f hf cL cU cost
  have h := CIRRegenerativeFunctional.observable_indepFun hBF hcont hnull F z hF hz
    hτ hfinite hz hstate (observable gamma z beta dL dU f cL cU cost) hm hZ
  exact h.congr EventuallyEq.rfl (fromMark_eq_observable hBF hcont hnull F z hF hz
    gamma beta dL dU f hf cL cU cost hfinite hreturn).symm

/-- Both positive and entrance lower boundaries give genuine finite returns. -/
theorem times_finite_state (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma)
    (hgz : gamma < z) (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU) (n : ℕ) :
    ∀ᵐ ω ∂μ, times (S).process gamma z beta dL dU n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (times (S).process gamma z beta dL dU n) ω) ω = z := by
  rcases hg.eq_or_lt with rfl | hg
  · exact CIRBranchedEntranceMarks.times_finite_state hBF hcont hnull F z beta hF hz hzb dL dU hdU n
  · exact CIRBranchedRegeneration.times_finite_state hBF hcont hnull F gamma z beta dL dU
      hF hg hgz hzb hdL hdU n

theorem marks_stopped_measurable (gamma beta dL dU : ℝ) (f : Sources)
    (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    Measurable[(times_stopping hS (S).continuous gamma z beta dL dU (n+1)).measurableSpace]
      (marks (S).process gamma z beta dL dU f cL cU cost n) :=
  fromMark_stopped_measurable hS (S).continuous gamma z beta dL dU f hf
    (times_stopping hS (S).continuous gamma z beta dL dU n) cL cU cost

theorem marks_measurable (gamma beta dL dU : ℝ) (f : Sources)
    (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    Measurable (marks (S).process gamma z beta dL dU f cL cU cost n) :=
  (marks_stopped_measurable hBF hcont hnull F z hF hz gamma beta dL dU f hf cL cU cost n).mono
    (times_stopping hS (S).continuous gamma z beta dL dU (n+1)).measurableSpace_le le_rfl

theorem marks_hasLaw (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    HasLaw (marks (S).process gamma z beta dL dU f cL cU cost n)
      (canonicalLaw F z hF hz gamma beta dL dU f cL cU cost) μ := by
  have ht := times_finite_state hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU n
  have hr := times_finite_state hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU (n+1)
  exact fromMark_hasLaw_of_finite_state hBF hcont hnull F z hF hz gamma beta dL dU f hf cL cU cost
    (times_stopping hS (S).continuous gamma z beta dL dU n)
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2) (hr.mono fun _ h => h.1)

theorem marks_identDistrib (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    IdentDistrib (marks (S).process gamma z beta dL dU f cL cU cost n)
      (marks (S).process gamma z beta dL dU f cL cU cost 0) μ μ := by
  have hn := marks_hasLaw hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf cL cU cost n
  have h0 := marks_hasLaw hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf cL cU cost 0
  exact ⟨hn.aemeasurable, h0.aemeasurable, hn.map_eq.trans h0.map_eq.symm⟩

theorem mark_indep_past (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    Indep (times_stopping hS (S).continuous gamma z beta dL dU n).measurableSpace
      (MeasurableSpace.comap (marks (S).process gamma z beta dL dU f cL cU cost n) inferInstance) μ := by
  let hτ := times_stopping hS (S).continuous gamma z beta dL dU n
  have ht := times_finite_state hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU n
  have hr := times_finite_state hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU (n+1)
  have hZ : @Measurable Ω Ω hτ.measurableSpace hτ.measurableSpace id := measurable_id
  have hi := @fromMark_indepFun_of_finite_state Ω mΩ μ _ B 𝓕 hBF hcont hnull F z hF hz
    gamma beta dL dU f hf cL cU cost _ hτ (ht.mono fun _ h => h.1)
    (ht.mono fun _ h => h.2) (hr.mono fun _ h => h.1) Ω hτ.measurableSpace id hZ
  simpa only [IndepFun, Kernel.IndepFun, MeasurableSpace.comap_id, Indep, marks] using hi

theorem marks_iIndepFun (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (cL cU : ℕ) (cost : ℝ) :
    iIndepFun (marks (S).process gamma z beta dL dU f cL cU cost) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => times_stopping hS (S).continuous gamma z beta dL dU (n+1))
    (fun ω n m hnm => times_mono (S).process gamma z beta dL dU ω (Nat.add_le_add_right hnm 1))
    (marks_stopped_measurable hBF hcont hnull F z hF hz gamma beta dL dU f hf cL cU cost)
  exact fun n => mark_indep_past hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU f hf cL cU cost (n+1)

theorem marks_integrable (gamma beta dL dU : ℝ) (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < beta) (hdL : 0 < dL) (hdU : 0 < dU)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Integrable (f i) (Switching.GammaMeasure.law F))
    (cL cU : ℕ) (cost : ℝ) (n : ℕ) :
    Integrable (marks (S).process gamma z beta dL dU f cL cU cost n) μ := by
  apply (marks_identDistrib hBF hcont hnull F z hF hz gamma beta dL dU hg hgz hzb hdL hdU
    f hf cL cU cost n).integrable_iff.mpr
  rcases hg.eq_or_lt with rfl | hg
  · exact CIRBranchedEntranceMarks.integrable hBF hcont hnull F z beta hF hz hzb dL dU hdU f hf hi cL cU cost
  · exact CIRBranchedCycleMarkedMoments.integrable hBF hcont hnull F gamma z beta hF hg hgz hzb
      dL dU hdL hdU f hf hi cL cU cost

end Actual
end ItoPort.CIRBranchedIndependentMarks
