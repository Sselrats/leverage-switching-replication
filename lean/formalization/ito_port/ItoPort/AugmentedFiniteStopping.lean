import ItoPort.FiniteStopping
import ItoPort.PredictableAugmentation
import ItoPort.AugmentedStoppedIntegrand

/-!
# Finite stopping for the measurable-null augmented filtration

Each atom of an augmented finite-valued stopping time has a raw past-measurable
indicator representative. Applying the existing raw Itô bounded-factor identity
to these indicators proves actual stopping, without assuming that the stopping
time itself is raw measurable. The coefficient identity is initially proved for
the ordinary product measure; only two raw-predictable representatives are then
compared under the predictable trim. Finite intersection of probability-one
events makes evaluation of the continuous Itô representative at the random time
legitimate. No arbitrary usual-filtration extension is asserted.
-/

noncomputable section

namespace ItoPort.AugmentedFiniteStopping

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralCLM MathFin.ItoIntegralL2
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoLocalMartingale MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

theorem exists_rawAtomSet (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    ∃ A : Set Ω, MeasurableSet[natFiltration hBmeas u] A ∧
      {ω | τ ω = u} =ᵐ[μ] A := by
  have hs : MeasurableSet[augFiltration (μ := μ) hBmeas u] {ω | τ ω = u} := by
    convert hτ.measurableSet_eq u using 1
    ext ω
    exact WithTop.coe_inj.symm
  exact exists_ae_eq_of_sup_nulls hs

def rawAtomSet (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) : Set Ω :=
  (exists_rawAtomSet hBmeas hτ u).choose

theorem rawAtomSet_spec (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    MeasurableSet[natFiltration hBmeas u] (rawAtomSet hBmeas hτ u) ∧
      {ω | τ ω = u} =ᵐ[μ] rawAtomSet hBmeas hτ u :=
  (exists_rawAtomSet hBmeas hτ u).choose_spec

def rawAtom (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ rawAtomSet hBmeas hτ u then 1 else 0

theorem rawAtom_measurable (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    Measurable[natFiltration hBmeas u] (rawAtom hBmeas hτ u) :=
  measurable_const.piecewise (rawAtomSet_spec hBmeas hτ u).1 measurable_const

theorem rawAtom_abs_le (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) (ω : Ω) :
    |rawAtom hBmeas hτ u ω| ≤ 1 := by
  unfold rawAtom
  split_ifs <;> norm_num

theorem rawAtom_ae_eq (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    rawAtom hBmeas hτ u =ᵐ[μ] FiniteStopping.atom τ u := by
  filter_upwards [(rawAtomSet_spec hBmeas hτ u).2] with ω hω
  change (τ ω = u) = (ω ∈ rawAtomSet hBmeas hτ u) at hω
  classical
  change (if ω ∈ rawAtomSet hBmeas hτ u then (1 : ℝ) else 0) =
    (if τ ω = u then (1 : ℝ) else 0)
  by_cases h : τ ω = u
  · have h' : ω ∈ rawAtomSet hBmeas hτ u := hω.mp h
    simp only [h, h', ite_true]
  · have h' : ω ∉ rawAtomSet hBmeas hτ u := fun hm => h (hω.mpr hm)
    simp only [h, h', ite_false]

def afterAtom (T u : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  smulAdapted T u hBmeas (rawAtom hBmeas hτ u) (rawAtom_measurable hBmeas hτ u)
    1 (rawAtom_abs_le hBmeas hτ u) (restrictAfterCLM T u hBmeas φ)

theorem afterAtom_coe (T u : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(afterAtom T u hBmeas hτ φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => if u < z.1 then rawAtom hBmeas hτ u z.2 * φ z else 0 := by
  filter_upwards [coeFn_smulAdapted_afterFactor T u hBmeas (rawAtom hBmeas hτ u)
    (rawAtom_measurable hBmeas hτ u) 1 (rawAtom_abs_le hBmeas hτ u)
    (restrictAfterCLM T u hBmeas φ), coeFn_restrictAfterCLM T u hBmeas φ] with z hs hr
  change (smulAdapted T u hBmeas _ _ _ _ _) z = _
  rw [hs, hr]
  unfold afterFactor
  split_ifs <;> simp

theorem afterAtom_coe_product [SFinite μ] (T u : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(afterAtom T u hBmeas hτ φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => if u < z.1 then FiniteStopping.atom τ u z.2 * φ z else 0 := by
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (afterAtom_coe T u hBmeas hτ φ),
    Measure.quasiMeasurePreserving_snd.ae (rawAtom_ae_eq hBmeas hτ u)] with z hs ha
  rw [hs, ha]

variable [IsProbabilityMeasure μ]

theorem integral_afterAtom (hB : IsPreBrownianReal B μ) (T u : ℝ≥0) (hu : u ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)) =ᵐ[μ]
      fun ω => FiniteStopping.atom τ u ω *
        (itoIntegralCLM_T hB T hBmeas φ ω - itoProcessCLM hB T u hBmeas φ ω) := by
  have hafter : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      z.1 ≤ u → restrictAfterCLM T u hBmeas φ z = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ] with z hz hzu
    rw [hz, ite_eq_right (not_lt.mpr hzu)]
  have hs := itoIntegralCLM_T_smulAdapted hB T u hBmeas (rawAtom hBmeas hτ u)
    (rawAtom_measurable hBmeas hτ u) 1 (rawAtom_abs_le hBmeas hτ u)
    (restrictAfterCLM T u hBmeas φ) hafter
  rw [itoIntegralCLM_T_restrictAfterCLM hB T u hu] at hs
  filter_upwards [hs, rawAtom_ae_eq hBmeas hτ u,
    Lp.coeFn_sub (itoIntegralCLM_T hB T hBmeas φ)
      (itoProcessCLM hB T u hBmeas φ)] with ω hω ha hd
  exact hω.trans (by rw [ha, hd]; rfl)

/-- An intermediate raw L² construction, before identifying the canonical
augmented stopped class. No partition property of raw atoms is postulated. -/
def finiteStopLp (T : ℝ≥0) (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  φ - ∑ u ∈ K, afterAtom T u hBmeas hτ φ

theorem finiteStopLp_coe_product (T : ℝ≥0) (K : Finset ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(finiteStopLp T K hBmeas hτ φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => CIRPredictable.stoppingMask (fun ω => (τ ω : WithTop ℝ≥0)) z.1 z.2 * φ z := by
  classical
  have ha := K.eventually_all.mpr (fun u _ => afterAtom_coe_product T u hBmeas hτ φ)
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_sub φ (∑ u ∈ K, afterAtom T u hBmeas hτ φ)),
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (@FiniteStopping.coe_sum_ae (ℝ≥0 × Ω) ℝ≥0
        (natFiltration hBmeas).predictable (trimMeasure_T (μ := μ) T hBmeas)
        K (fun u => afterAtom T u hBmeas hτ φ)), ha]
      with z hd hs ha
  change (φ - ∑ u ∈ K, afterAtom T u hBmeas hτ φ) z = _
  rw [hd, Pi.sub_apply, hs]
  have he : (∑ u ∈ K, afterAtom T u hBmeas hτ φ z) =
      if τ z.2 < z.1 then φ z else 0 := by
    rw [Finset.sum_eq_single_of_mem (τ z.2) (hK z.2)]
    · rw [ha _ (hK z.2)]
      simp [FiniteStopping.atom]
    · intro u hu hne
      rw [ha u hu]
      simp [FiniteStopping.atom, Ne.symm hne]
  rw [he]
  simp only [CIRPredictable.stoppingMask, WithTop.coe_le_coe]
  by_cases ht : z.1 ≤ τ z.2
  · simp [ht, not_lt.mpr ht]
  · simp [ht, lt_of_not_ge ht]

theorem integral_finiteStopLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (finiteStopLp T K hBmeas hτ φ)) =ᵐ[μ]
      fun ω => itoProcessCLM hB T (τ ω) hBmeas φ ω := by
  classical
  have ha := K.eventually_all.mpr
    (fun u hu => integral_afterAtom hB T u (hKT u hu) hBmeas hτ φ)
  unfold finiteStopLp
  rw [map_sub, map_sum]
  filter_upwards [Lp.coeFn_sub (itoIntegralCLM_T hB T hBmeas φ)
      (∑ u ∈ K, itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)),
    FiniteStopping.coe_sum_ae K
      (fun u => itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ)), ha]
      with ω hd hs ha
  rw [hd, Pi.sub_apply, hs]
  have he : (∑ u ∈ K, itoIntegralCLM_T hB T hBmeas (afterAtom T u hBmeas hτ φ) ω) =
      itoIntegralCLM_T hB T hBmeas φ ω - itoProcessCLM hB T (τ ω) hBmeas φ ω := by
    rw [Finset.sum_eq_single_of_mem (τ ω) (hK ω)]
    · rw [ha _ (hK ω)]
      simp [FiniteStopping.atom]
    · intro u hu hne
      rw [ha u hu]
      simp [FiniteStopping.atom, Ne.symm hne]
  rw [he]
  ring

theorem integral_finiteStopLp_continuousMod (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (finiteStopLp T K hBmeas hτ φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τ ω) ω := by
  have hm := K.eventually_all.mpr (fun u hu =>
    itoContinuousMod_modification hB T hBmeas hBcont φ (hKT u hu))
  filter_upwards [integral_finiteStopLp hB T K hBmeas hτ hK hKT φ, hm] with ω hi hm
  exact hi.trans (hm _ (hK ω)).symm

/-- The atom construction is the canonical augmented stopped input. Only the
two raw-predictable representatives are compared under the predictable trim. -/
theorem finiteStopLp_eq_augStopLp (T : ℝ≥0) (K : Finset ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    finiteStopLp T K hBmeas hτ φ =
      AugmentedStoppedIntegrand.augStopLp T hBmeas τ hτ φ := by
  apply Lp.ext
  exact ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    ((finiteStopLp_coe_product T K hBmeas hτ hK φ).trans
      (AugmentedStoppedIntegrand.coeFn_augStopLp T hBmeas τ hτ φ).symm)

/-- Actual stopping at a finite-valued augmented stopping time. The continuous
representative on the right is evaluated on one common probability-one event. -/
theorem integral_augStopLp_continuousMod (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas
      (AugmentedStoppedIntegrand.augStopLp T hBmeas τ hτ φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τ ω) ω := by
  rw [← finiteStopLp_eq_augStopLp T K hBmeas hτ hK φ]
  exact integral_finiteStopLp_continuousMod hB T K hBmeas hBcont hτ hK hKT φ

theorem stopped_continuousMod_memLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) 2 μ :=
  (Lp.memLp _).ae_eq
    (integral_augStopLp_continuousMod hB T K hBmeas hBcont hτ hK hKT φ)

theorem stopped_continuousMod_integrable_centered (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (K : Finset ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (hKT : ∀ u ∈ K, u ≤ T)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) μ ∧
      (∫ ω, itoContinuousMod T hBmeas φ (τ ω) ω ∂μ) = 0 := by
  constructor
  · exact (stopped_continuousMod_memLp hB T K hBmeas hBcont hτ hK hKT φ).integrable
      (by norm_num)
  · rw [← integral_congr_ae
      (integral_augStopLp_continuousMod hB T K hBmeas hBcont hτ hK hKT φ)]
    exact integral_itoIntegralCLM_T hB T hBmeas _

end ItoPort.AugmentedFiniteStopping

end
