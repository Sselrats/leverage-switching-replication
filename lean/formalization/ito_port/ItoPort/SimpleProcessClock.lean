import ItoPort.BrownianClock
import MathFin.Foundations.ItoIntegralCLM

/-! Actual pullback of elementary predictable processes and Brownian increment sums. -/
noncomputable section
namespace ItoPort.SimpleProcessClock
open MeasureTheory ProbabilityTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

def pullback (e : ℝ≥0 ≃o ℝ≥0) {𝓕 : Filtration ℝ≥0 mΩ}
    (V : SimpleProcess ℝ 𝓕) :
    SimpleProcess ℝ (PolicyTimeChange.filtration e 𝓕) where
  valueBot := V.valueBot
  value := Finsupp.equivMapDomain (Equiv.prodCongr e.symm.toEquiv e.symm.toEquiv) V.value
  le_of_mem_support_value p hp := by
    have hp' : (e p.1, e p.2) ∈ V.value.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      exact hp
    exact e.le_iff_le.mp (V.le_of_mem_support_value _ hp')
  measurable_valueBot := by
    change Measurable[𝓕 (e ⊥)] V.valueBot
    exact e.map_bot.symm ▸ V.measurable_valueBot
  measurable_value' p _ := V.measurable_value (e p.1, e p.2)
  bounded_valueBot := V.bounded_valueBot
  bounded_value := ⟨V.valueBound, fun p _ ω => V.value_le_valueBound (e p.1, e p.2) ω⟩

theorem pullback_apply (e : ℝ≥0 ≃o ℝ≥0) {𝓕 : Filtration ℝ≥0 mΩ}
    (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) (ω : Ω) :
    pullback e V t ω = V (e t) ω := by
  rw [SimpleProcess.apply_eq, SimpleProcess.apply_eq]
  change ({⊥} : Set ℝ≥0).indicator (fun _ => V.valueBot ω) t +
    (Finsupp.equivMapDomain (Equiv.prodCongr e.symm.toEquiv e.symm.toEquiv) V.value).sum _ = _
  rw [Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index_inj (Equiv.prodCongr e.symm.toEquiv e.symm.toEquiv).injective]
  congr 1
  · have ht : e t = ⊥ ↔ t = ⊥ :=
      ⟨fun h => e.injective (h.trans e.map_bot.symm), fun h => h ▸ e.map_bot⟩
    simp only [indicator, mem_singleton_iff, ht]
  · apply Finsupp.sum_congr
    intro p _
    change (Ioc (e.symm p.1) (e.symm p.2)).indicator (fun _ => V.value p ω) t = _
    simp only [indicator, mem_Ioc, e.symm_apply_lt, e.le_symm_apply]

def unscaled (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ)
    (V : SimpleProcess ℝ (natFiltration hBm)) :
    SimpleProcess ℝ (natFiltration (BrownianClock.measurable hBm κ)) where
  valueBot := V.valueBot
  value := (pullback (OrderIso.mulLeft₀ κ hk) V).value
  le_of_mem_support_value := (pullback (OrderIso.mulLeft₀ κ hk) V).le_of_mem_support_value
  measurable_valueBot := by
    rw [BrownianClock.natural_at hBm hk]
    have hz : κ * (⊥ : ℝ≥0) = ⊥ := mul_zero κ
    exact hz.symm ▸ V.measurable_valueBot
  measurable_value' p _ := by
    rw [BrownianClock.natural_at hBm hk]
    exact V.measurable_value (κ * p.1, κ * p.2)
  bounded_valueBot := V.bounded_valueBot
  bounded_value := (pullback (OrderIso.mulLeft₀ κ hk) V).bounded_value

def clock (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ)
    (V : SimpleProcess ℝ (natFiltration hBm)) :
    SimpleProcess ℝ (natFiltration (BrownianClock.measurable hBm κ)) :=
  Real.sqrt κ • unscaled hBm hk V

theorem clock_apply (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ)
    (V : SimpleProcess ℝ (natFiltration hBm)) (t : ℝ≥0) (ω : Ω) :
    clock hBm hk V t ω = Real.sqrt κ * V (κ * t) ω := by
  rw [clock, SimpleProcess.coe_smul]
  change Real.sqrt κ * pullback (OrderIso.mulLeft₀ κ hk) V t ω = _
  rw [pullback_apply]
  rfl

theorem clock_support (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ)
    (V : SimpleProcess ℝ (natFiltration hBm)) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ (clock hBm hk V).value.support) :
    (κ * p.1, κ * p.2) ∈ V.value.support := by
  have hp' := Finsupp.support_smul hp
  change p ∈ (pullback (OrderIso.mulLeft₀ κ hk) V).value.support at hp'
  rw [Finsupp.mem_support_iff] at hp' ⊢
  exact hp'

def bounded (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ) (T : ℝ≥0)
    (V : TBoundedSP (κ * T) hBm) : TBoundedSP T (BrownianClock.measurable hBm κ) :=
  ⟨clock hBm hk V.val, fun _ hp =>
    (mul_le_mul_iff_right₀ hk).mp (V.property _ (clock_support hBm hk V.val hp))⟩

theorem itoSimple_clock (hBm : ∀ t, Measurable (B t))
    {κ : ℝ≥0} (hk : 0 < κ) (V : SimpleProcess ℝ (natFiltration hBm)) :
    itoSimple (BrownianClock.measurable hBm κ) (clock hBm hk V) = itoSimple hBm V := by
  rw [clock, itoSimple_smul]
  funext ω
  change Real.sqrt κ *
    (Finsupp.equivMapDomain
      (Equiv.prodCongr (OrderIso.mulLeft₀ κ hk).symm.toEquiv (OrderIso.mulLeft₀ κ hk).symm.toEquiv)
      V.value).sum (fun p v => v ω * (BrownianClock.driver B κ p.2 ω - BrownianClock.driver B κ p.1 ω)) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index_inj
      (Equiv.prodCongr (OrderIso.mulLeft₀ κ hk).symm.toEquiv (OrderIso.mulLeft₀ κ hk).symm.toEquiv).injective,
    Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro p _
  change Real.sqrt κ * (V.value p ω *
    ((Real.sqrt κ)⁻¹ * B (κ * (OrderIso.mulLeft₀ κ hk).symm p.2) ω -
     (Real.sqrt κ)⁻¹ * B (κ * (OrderIso.mulLeft₀ κ hk).symm p.1) ω)) = _
  have htime (s : ℝ≥0) : κ * (OrderIso.mulLeft₀ κ hk).symm s = s :=
    (OrderIso.mulLeft₀ κ hk).apply_symm_apply s
  rw [htime, htime]
  have hs : Real.sqrt (κ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hk)
  field_simp

end ItoPort.SimpleProcessClock
