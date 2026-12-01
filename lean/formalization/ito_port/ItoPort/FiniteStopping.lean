import MathFin.Foundations.ItoIntegralLocality
import MathFin.Foundations.ItoIntegralProcessContinuousModification
import ItoPort.CIRPredictable

/-!
# The Itô stopping identity for finite-valued stopping times

The stopped integrand is constructed in the actual predictable L² space.
Its equality with the stopping mask is proved, and bounded past-measurable
factor linearity yields the integral identity. The theorem covers stopping
times with a supplied finite range in `[0,T]`; arbitrary bounded stopping
times still require an approximation and limit argument.
-/

noncomputable section

namespace ItoPort.FiniteStopping

open MeasureTheory Filter Set ProbabilityTheory
open MathFin MathFin.ItoIntegralCLM MathFin.ItoIntegralL2
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal BigOperators

theorem coe_sum_ae {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (K : Finset ι) (f : ι → Lp ℝ 2 ν) :
    (⇑(∑ i ∈ K, f i) : α → ℝ) =ᵐ[ν] fun a => ∑ i ∈ K, f i a := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with a ha
    simpa only [Finset.sum_empty, Pi.zero_apply] using ha
  | @insert i K hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ K, f j), ih] with a ha hb
    simp only [ha, Pi.add_apply, hb]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

def atom (τ : Ω → ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ := if τ ω = u then 1 else 0

theorem atom_measurable (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (u : ℝ≥0) : Measurable[natFiltration hBmeas u] (atom τ u) := by
  have hs : MeasurableSet[natFiltration hBmeas u] {ω | τ ω = u} := by
    convert hτ.measurableSet_eq u using 1
    ext ω
    exact WithTop.coe_inj.symm
  exact measurable_const.piecewise hs measurable_const

theorem atom_abs_le (τ : Ω → ℝ≥0) (u : ℝ≥0) (ω : Ω) : |atom τ u ω| ≤ 1 := by
  unfold atom
  split_ifs <;> norm_num

def afterAtom (T u : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  smulAdapted T u hBmeas (atom τ u) (atom_measurable hBmeas hτ u) 1 (atom_abs_le τ u)
    (restrictAfterCLM T u hBmeas φ)

omit [IsProbabilityMeasure μ] in
theorem afterAtom_coe (T u : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(afterAtom T u hBmeas hτ φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => if u < z.1 then atom τ u z.2 * φ z else 0 := by
  filter_upwards [coeFn_smulAdapted_afterFactor T u hBmeas (atom τ u)
    (atom_measurable hBmeas hτ u) 1 (atom_abs_le τ u) (restrictAfterCLM T u hBmeas φ),
    coeFn_restrictAfterCLM T u hBmeas φ] with z hs hr
  change (smulAdapted T u hBmeas _ _ _ _ _) z = _
  rw [hs, hr]
  unfold afterFactor
  split_ifs <;> simp

theorem integral_afterAtom (hB : IsPreBrownianReal B μ) (T u : ℝ≥0) (hu : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)) =ᵐ[μ]
      fun ω => atom τ u ω *
        (itoIntegralCLM_T hB T hBmeas φ ω - itoProcessCLM hB T u hBmeas φ ω) := by
  have hafter : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      z.1 ≤ u → restrictAfterCLM T u hBmeas φ z = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ] with z hz hzu
    rw [hz, ite_eq_right (not_lt.mpr hzu)]
  have hs := itoIntegralCLM_T_smulAdapted hB T u hBmeas (atom τ u)
    (atom_measurable hBmeas hτ u) 1 (atom_abs_le τ u)
    (restrictAfterCLM T u hBmeas φ) hafter
  rw [itoIntegralCLM_T_restrictAfterCLM hB T u hu] at hs
  filter_upwards [hs, Lp.coeFn_sub (itoIntegralCLM_T hB T hBmeas φ)
    (itoProcessCLM hB T u hBmeas φ)] with ω hω hd
  exact hω.trans (congrArg (fun z => atom τ u ω * z) hd)

/-- Remove the integrand after whichever member of `K` is the realized stop. -/
def stoppedIntegrand (T : ℝ≥0) (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  φ - ∑ u ∈ K, afterAtom T u hBmeas hτ φ

omit [IsProbabilityMeasure μ] in
theorem stoppedIntegrand_coe (T : ℝ≥0) (K : Finset ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(stoppedIntegrand T K hBmeas hτ φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => CIRPredictable.stoppingMask (fun ω => (τ ω : WithTop ℝ≥0)) z.1 z.2 * φ z := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have ha := (K.eventually_all).mpr (fun u _ => afterAtom_coe T u hBmeas hτ φ)
  filter_upwards [Lp.coeFn_sub φ (∑ u ∈ K, afterAtom T u hBmeas hτ φ),
    coe_sum_ae K (fun u => afterAtom T u hBmeas hτ φ), ha] with z hd hs ha
  change (φ - ∑ u ∈ K, afterAtom T u hBmeas hτ φ) z = _
  rw [hd, Pi.sub_apply, hs]
  have he : (∑ u ∈ K, afterAtom T u hBmeas hτ φ z) =
      if τ z.2 < z.1 then φ z else 0 := by
    rw [Finset.sum_eq_single_of_mem (τ z.2) (hK z.2)]
    · rw [ha _ (hK z.2)]
      simp [atom]
    · intro u hu hne
      rw [ha u hu]
      simp [atom, Ne.symm hne]
  rw [he]
  simp only [CIRPredictable.stoppingMask, WithTop.coe_le_coe]
  by_cases ht : z.1 ≤ τ z.2
  · simp [ht, not_lt.mpr ht]
  · simp [ht, lt_of_not_ge ht]

/-- Actual finite-valued random stopping, obtained from bounded past-factor
linearity and deterministic restrictions of the Itô integral. -/
theorem integral_stoppedIntegrand (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (stoppedIntegrand T K hBmeas hτ φ)) =ᵐ[μ]
      fun ω => itoProcessCLM hB T (τ ω) hBmeas φ ω := by
  classical
  have ha := (K.eventually_all).mpr
    (fun u hu => integral_afterAtom hB T u (hKT u hu) hBmeas hτ φ)
  unfold stoppedIntegrand
  rw [map_sub, map_sum]
  filter_upwards [Lp.coeFn_sub (itoIntegralCLM_T hB T hBmeas φ)
      (∑ u ∈ K, itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)),
    coe_sum_ae K (fun u => itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)), ha]
      with ω hd hs ha
  rw [hd, Pi.sub_apply, hs]
  have he : (∑ u ∈ K, itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ) ω) =
      itoIntegralCLM_T hB T hBmeas φ ω - itoProcessCLM hB T (τ ω) hBmeas φ ω := by
    rw [Finset.sum_eq_single_of_mem (τ ω) (hK ω)]
    · rw [ha _ (hK ω)]
      simp [atom]
    · intro u hu hne
      rw [ha u hu]
      simp [atom, Ne.symm hne]
  rw [he]
  ring

/-- Evaluation of the actual continuous Itô representative at the finite
random time agrees with the constructed stopped stochastic integral. -/
theorem integral_stoppedIntegrand_continuousMod (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (stoppedIntegrand T K hBmeas hτ φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τ ω) ω := by
  have hm := (K.eventually_all).mpr (fun u hu =>
    itoContinuousMod_modification hB T hBmeas hBcont φ (hKT u hu))
  filter_upwards [integral_stoppedIntegrand hB T K hBmeas hτ hK hKT φ, hm] with ω hi hm
  exact hi.trans (hm _ (hK ω)).symm

/-- The finite stopped continuous representative is integrable and centered,
with both conclusions supplied by the actual stopped Itô L² class. -/
theorem stopped_continuousMod_integrable_centered (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) μ ∧
      (∫ ω, itoContinuousMod T hBmeas φ (τ ω) ω ∂μ) = 0 := by
  have he := integral_stoppedIntegrand_continuousMod hB T K hBmeas hBcont hτ hK hKT φ
  constructor
  · exact ((Lp.memLp (itoIntegralCLM_T hB T hBmeas
      (stoppedIntegrand T K hBmeas hτ φ))).integrable (by norm_num)).congr he
  · rw [← integral_congr_ae he]
    exact integral_itoIntegralCLM_T hB T hBmeas _

end ItoPort.FiniteStopping
