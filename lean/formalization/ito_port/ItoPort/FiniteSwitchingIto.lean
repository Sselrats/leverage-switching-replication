import ItoPort.FiniteHoldingPartition
import ItoPort.CappedSwitchingNoise
import ItoPort.CalibratedSwitchingLimit

/-!
# Finite-index switching identities from actual modewise formulas

The holding intervals and the jump sum are the actual first-index truncation:
after its last indexed switch the truncated policy continues to hold that
label until the horizon. All time-zero and coincident indexed jumps remain.

The inputs are modewise common-event formulas, genuine integrable generator
rates, and continuous martingales. The finite-policy identity is derived from
these inputs and the actual holding partition, not assumed. No calibration of
the full policy is asserted to remain valid on the final truncated holding
interval. The modewise Itô formula itself remains an explicit intermediate
input here.
-/

noncomputable section
namespace ItoPort.FiniteSwitchingIto

open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open FiniteHoldingPartition
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Selection from finitely many genuine L¹ functions preserves L¹. -/
theorem selected_integrable {A Label : Type*} [MeasurableSpace A]
    [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {ν : Measure A} (f : Label → A → ℝ) (hf : ∀ i, Integrable (f i) ν)
    {J : A → Label} (hJ : Measurable J) : Integrable (fun z => f (J z) z) ν := by
  classical
  have he : (fun z => f (J z) z) =
      fun z => ∑ i : Label, ({z | J z = i}).indicator (f i) z := by
    funext z
    rw [Finset.sum_eq_single (J z)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [he]
  exact integrable_finsetSum _ (fun i _ => (hf i).indicator (hJ (measurableSet_singleton i)))

section Noise
variable [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ}

/-- An almost-sure order suffices: repair the later stopping time by its
maximum with the earlier one, then transfer the actual increment a.e. -/
theorem selected_capped_increment_of_ae_order
    (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hcont : ∀ i ω, Continuous (fun t => M i t ω))
    {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (horder : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) (T : ℝ≥0)
    (J : Ω → Fin (n + 1)) (hJ : Measurable[hτ.measurableSpace] J) :
    Integrable (fun ω => M (J ω) (StoppingApproximation.cap T σ ω) ω -
      M (J ω) (StoppingApproximation.cap T τ ω) ω) μ ∧
    (∫ ω, M (J ω) (StoppingApproximation.cap T σ ω) ω -
      M (J ω) (StoppingApproximation.cap T τ ω) ω ∂μ) = 0 := by
  have hh := CappedSwitchingNoise.selected_capped_stopped_increment M hM hcont
    hτ (hσ.max hτ) (isStoppingTime_const 𝓕 T)
    (fun ω => le_max_right (σ ω) (τ ω)) (fun _ => le_rfl) J hJ 0
  have he : ConditionalSwitchingNoise.selectedIncrement M J
      (fun ω => min (τ ω) (T : WithTop ℝ≥0))
      (fun ω => min (max (σ ω) (τ ω)) (T : WithTop ℝ≥0)) =ᵐ[μ]
      fun ω => M (J ω) (StoppingApproximation.cap T σ ω) ω -
        M (J ω) (StoppingApproximation.cap T τ ω) ω := by
    filter_upwards [horder] with ω hω
    simp only [ConditionalSwitchingNoise.selectedIncrement, stoppedValue,
      StoppingApproximation.cap, max_eq_left hω]
  exact ⟨hh.1.congr he, (integral_congr_ae he.symm).trans hh.2⟩

variable (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Fin (n + 1))
  (hτ : ∀ j, 1 ≤ j → IsStoppingTime 𝓕 (τ j))
  (hι0 : Measurable[𝓕 0] (ι 0))
  (hι : ∀ j (hj : 1 ≤ j), Measurable[(hτ j hj).measurableSpace] (ι j))

include hτ in
theorem startTime_isStoppingTime (j : ℕ) : IsStoppingTime 𝓕 (startTime τ j) := by
  cases j with
  | zero => exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ j => exact hτ (j + 1) (by omega)

include hτ hι0 hι in
theorem label_measurable_startTime (j : ℕ) :
    Measurable[(startTime_isStoppingTime τ hτ j).measurableSpace] (ι j) := by
  cases j with
  | zero =>
    change Measurable[(isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace] (ι 0)
    exact hι0.mono (IsStoppingTime.measurableSpace_const 𝓕 (0 : ℝ≥0)).symm.le le_rfl
  | succ j => exact hι (j + 1) (by omega)

include hτ hι0 hι in
theorem label_measurable (j : ℕ) : Measurable (ι j) :=
  (label_measurable_startTime τ ι hτ hι0 hι j).mono
    (startTime_isStoppingTime τ hτ j).measurableSpace_le le_rfl

/-- The literal finite sum of label-selected capped martingale increments. -/
def noise (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (m : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range m,
    (M (ι j ω) (endpoint τ T (j + 1) ω) ω - M (ι j ω) (endpoint τ T j ω) ω)) +
    (M (ι m ω) T ω - M (ι m ω) (endpoint τ T m ω) ω)

include hτ hι0 hι in
theorem noise_integrable_centered
    (horder : ∀ᵐ ω ∂μ, Monotone (fun j : ℕ => τ (j + 1) ω))
    (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hcont : ∀ i ω, Continuous (fun t => M i t ω)) (m : ℕ) (T : ℝ≥0) :
    Integrable (noise τ ι M m T) μ ∧ (∫ ω, noise τ ι M m T ω ∂μ) = 0 := by
  have hh (j : ℕ) :
      Integrable (fun ω => M (ι j ω) (endpoint τ T (j + 1) ω) ω -
        M (ι j ω) (endpoint τ T j ω) ω) μ ∧
      (∫ ω, M (ι j ω) (endpoint τ T (j + 1) ω) ω -
        M (ι j ω) (endpoint τ T j ω) ω ∂μ) = 0 :=
    selected_capped_increment_of_ae_order M hM hcont
    (startTime_isStoppingTime τ hτ j) (startTime_isStoppingTime τ hτ (j + 1))
    (horder.mono fun ω hω => startTime_monotone hω (Nat.le_succ j)) T
    (ι j) (label_measurable_startTime τ ι hτ hι0 hι j)
  have htop : IsStoppingTime 𝓕 (fun _ : Ω => (⊤ : WithTop ℝ≥0)) := by
    intro t
    simp
  have hl := selected_capped_increment_of_ae_order M hM hcont
    (startTime_isStoppingTime τ hτ m) htop (ae_of_all _ fun _ => le_top) T
    (ι m) (label_measurable_startTime τ ι hτ hι0 hι m)
  have hc : (min (⊤ : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA = T :=
    StoppingApproximation.cap_of_top T (fun _ : Unit => (⊤ : WithTop ℝ≥0)) (ω := ()) rfl
  change Integrable (fun ω => M (ι m ω) ((min (⊤ : WithTop ℝ≥0) T).untopA) ω -
    M (ι m ω) (endpoint τ T m ω) ω) μ ∧
    (∫ ω, M (ι m ω) ((min (⊤ : WithTop ℝ≥0) T).untopA) ω -
      M (ι m ω) (endpoint τ T m ω) ω ∂μ) = 0 at hl
  rw [hc] at hl
  have hsumI : Integrable (fun ω => ∑ j ∈ Finset.range m,
      (M (ι j ω) (endpoint τ T (j + 1) ω) ω - M (ι j ω) (endpoint τ T j ω) ω)) μ :=
    integrable_finsetSum _ fun j _ => (hh j).1
  refine ⟨hsumI.add hl.1, ?_⟩
  change (∫ ω, (∑ j ∈ Finset.range m,
    (M (ι j ω) (endpoint τ T (j + 1) ω) ω - M (ι j ω) (endpoint τ T j ω) ω)) +
    (M (ι m ω) T ω - M (ι m ω) (endpoint τ T m ω) ω) ∂μ) = 0
  rw [integral_add hsumI hl.1, integral_finsetSum (Finset.range m) fun j _ => (hh j).1]
  simp only [fun j => (hh j).2, hl.2, Finset.sum_const_zero, add_zero]

end Noise

/-- The difference of two actual zero-based time primitives is the integral
on the intervening half-open holding interval. -/
theorem primitive_sub {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) :
    (∫ t, f t ∂timeMeasure_T b) - (∫ t, f t ∂timeMeasure_T a) =
      ∫ t in Ioc a b, f t ∂timeMeasure := by
  have hf0 : IntegrableOn f (Ioc 0 T) timeMeasure := hf
  have hb := hf0.mono_set (Ioc_subset_Ioc_right hbT)
  have he : (∫ t in Ioc 0 b, f t ∂timeMeasure) =
      (∫ t in Ioc 0 a, f t ∂timeMeasure) + ∫ t in Ioc a b, f t ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (show 0 ≤ a from bot_le) hab]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb.1))
      measurableSet_Ioc (hb.mono_set (Ioc_subset_Ioc_right hab))
      (hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ a from bot_le)))
  change (∫ t in Ioc 0 b, f t ∂timeMeasure) -
    (∫ t in Ioc 0 a, f t ∂timeMeasure) = _
  linarith

/-- Actual modewise formulas imply the actual finite-index pathwise identity.
No finite-policy formula or calibration identity is among the hypotheses. -/
theorem pathwise_identity {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Fin (n + 1)) (X : ℝ≥0 → Ω → ℝ)
    (u L : Fin (n + 1) → ℝ → ℝ) (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    {ω : Ω} (hmono : Monotone (fun j : ℕ => τ (j + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (m : ℕ) (T : ℝ≥0)
    (hL : ∀ i, Integrable (fun t => L i (X t ω)) (timeMeasure_T T))
    (hselected : Integrable (fun t => L (SwitchingLabel.truncatedProcess τ ι m t ω)
      (X t ω)) (timeMeasure_T T))
    (hformula : ∀ i t, t ≤ T → u i (X t ω) = u i (X 0 ω) +
      (∫ s, L i (X s ω) ∂timeMeasure_T t) + M i t ω) :
    u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) - u (ι 0 ω) (X 0 ω) =
      CalibratedSwitchingLimit.timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω +
        SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω + noise τ ι M m T ω := by
  have hincr (i : Fin (n + 1)) {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
      u i (X b ω) - u i (X a ω) =
        (∫ t in Ioc a b, L i (X t ω) ∂timeMeasure) + (M i b ω - M i a ω) := by
    have ha := hformula i a (hab.trans hbT)
    have hb := hformula i b hbT
    have hp := primitive_sub hab hbT (hL i)
    linarith
  have heach := fun j => hincr (ι j ω) (endpoint_monotone hmono T (Nat.le_succ j))
    (endpoint_le τ T (j + 1) ω)
  have hlast := hincr (ι m ω) (endpoint_le τ T m ω) le_rfl
  have hsum : (∑ j ∈ Finset.range m,
      (u (ι j ω) (X (endpoint τ T (j + 1) ω) ω) -
        u (ι j ω) (X (endpoint τ T j ω) ω))) =
      (∑ j ∈ Finset.range m,
        ∫ t in Ioc (endpoint τ T j ω) (endpoint τ T (j + 1) ω), L (ι j ω) (X t ω) ∂timeMeasure) +
      ∑ j ∈ Finset.range m,
        (M (ι j ω) (endpoint τ T (j + 1) ω) ω - M (ι j ω) (endpoint τ T j ω) ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => heach j)
  have hpart := integral_truncatedProcess ι (fun i t ω => L i (X t ω))
    hmono hnoacc m T hselected
  rw [capped_telescope ι X u hmono hnoacc m T, cappedHoldingSum, hsum, hlast]
  change _ = (∫ t in Ioc 0 T,
    L (SwitchingLabel.truncatedProcess τ ι m t ω) (X t ω) ∂timeMeasure) + _ + _
  rw [hpart, noise]
  ring

section Expectations

variable [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ}
  (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Fin (n + 1))
  (hτ : ∀ j, 1 ≤ j → IsStoppingTime 𝓕 (τ j))
  (hι0 : Measurable[𝓕 0] (ι 0))
  (hι : ∀ j (hj : 1 ≤ j), Measurable[(hτ j hj).measurableSpace] (ι j))
  (hpath : ∀ᵐ ω ∂μ, Monotone (fun j : ℕ => τ (j + 1) ω) ∧
    SwitchingCount.NoAccumulation τ ω)
  (X : ℝ≥0 → Ω → ℝ) (u L : Fin (n + 1) → ℝ → ℝ)

include hτ hι0 hι hpath in
/-- Genuine mode-rate product L¹ implies genuine selected-rate product L¹.
Only the null exceptional policy representative is replaced. -/
theorem truncated_rate_integrable (T : ℝ≥0)
    (hL : ∀ i, Integrable (fun z : ℝ≥0 × Ω => L i (X z.1 z.2))
      ((timeMeasure_T T).prod μ)) (m : ℕ) :
    Integrable (fun z : ℝ≥0 × Ω =>
      L (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2))
      ((timeMeasure_T T).prod μ) := by
  have hp := CalibratedSwitchingLimit.measurable_prefixProcess τ ι
    (fun j hj => (hτ j hj).measurable') (label_measurable τ ι hτ hι0 hι) m
  apply (selected_integrable (fun i (z : ℝ≥0 × Ω) => L i (X z.1 z.2)) hL hp).congr
  filter_upwards [CalibratedSwitchingLimit.truncatedProcess_ae_eq_prefix_prod
    τ hpath ι m T] with z hz
  simp only [Function.uncurry] at hz ⊢
  rw [hz]

include hτ hι0 hι hpath in
theorem truncated_timeIntegral_integrable (T : ℝ≥0)
    (hL : ∀ i, Integrable (fun z : ℝ≥0 × Ω => L i (X z.1 z.2))
      ((timeMeasure_T T).prod μ)) (m : ℕ) :
    Integrable (CalibratedSwitchingLimit.timeIntegral L
      (SwitchingLabel.truncatedProcess τ ι m) X T) μ :=
  (truncated_rate_integrable τ ι hτ hι0 hι hpath X L T hL m).integral_prod_right

omit [IsFiniteMeasure μ] in
include hτ hι0 hι hpath in
theorem truncated_terminal_integrable (T : ℝ≥0)
    (huT : ∀ i, Integrable (fun ω => u i (X T ω)) μ) (m : ℕ) :
    Integrable (fun ω => u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω)) μ := by
  have hp := (CalibratedSwitchingLimit.measurable_prefixProcess τ ι
    (fun j hj => (hτ j hj).measurable') (label_measurable τ ι hτ hι0 hι) m).comp
      (measurable_prodMk_left (x := T))
  apply (selected_integrable (fun i ω => u i (X T ω)) huT hp).congr
  filter_upwards [CalibratedSwitchingLimit.truncatedProcess_ae_eq_prefix τ hpath ι m T]
    with ω hω
  simp only [Function.uncurry, Function.comp_apply]
  rw [hω]

/-- Endpoint L¹ is a consequence of the modewise formula and its actual
integrable drift and martingale terms; it is not a terminal-bias premise. -/
theorem mode_terminal_integrable
    (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ) (T : ℝ≥0)
    (hinit : ∀ i, Integrable (fun ω => u i (X 0 ω)) μ)
    (hL : ∀ i, Integrable (fun z : ℝ≥0 × Ω => L i (X z.1 z.2))
      ((timeMeasure_T T).prod μ))
    (hformula : ∀ᵐ ω ∂μ, ∀ i t, t ≤ T → u i (X t ω) = u i (X 0 ω) +
      (∫ s, L i (X s ω) ∂timeMeasure_T t) + M i t ω) (i : Fin (n + 1)) :
    Integrable (fun ω => u i (X T ω)) μ := by
  apply ((hinit i).add (hL i).integral_prod_right |>.add ((hM i).integrable T)).congr
  filter_upwards [hformula] with ω hω
  exact (hω i T le_rfl).symm

include hτ hι0 hι hpath in
/-- The actual finite-index expected switching identity, together with the
jump sum's genuine L¹ integrability. No desired finite-policy identity or
expected-count finiteness appears among the inputs. -/
theorem expected_identity
    (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hcont : ∀ i ω, Continuous (fun t => M i t ω)) (T : ℝ≥0)
    (hinit : ∀ i, Integrable (fun ω => u i (X 0 ω)) μ)
    (hL : ∀ i, Integrable (fun z : ℝ≥0 × Ω => L i (X z.1 z.2))
      ((timeMeasure_T T).prod μ))
    (hformula : ∀ᵐ ω ∂μ, ∀ i t, t ≤ T → u i (X t ω) = u i (X 0 ω) +
      (∫ s, L i (X s ω) ∂timeMeasure_T t) + M i t ω) (m : ℕ) :
    Integrable (SwitchingTelescoping.truncatedJumpSum τ ι X u m T) μ ∧
      (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
        (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) =
      (∫ ω, CalibratedSwitchingLimit.timeIntegral L
        (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) +
      (∫ ω, SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω ∂μ) := by
  have hrate := truncated_rate_integrable τ ι hτ hι0 hι hpath X L T hL m
  have htime : Integrable (CalibratedSwitchingLimit.timeIntegral L
      (SwitchingLabel.truncatedProcess τ ι m) X T) μ := hrate.integral_prod_right
  have hterminal := truncated_terminal_integrable τ ι hτ hι0 hι hpath X u T
    (mode_terminal_integrable X u L M hM T hinit hL hformula) m
  have hinitial := selected_integrable (fun i ω => u i (X 0 ω)) hinit
    (label_measurable τ ι hτ hι0 hι 0)
  have hnoise := noise_integrable_centered τ ι hτ hι0 hι
    (hpath.mono fun _ h => h.1) M hM hcont m T
  have hmodes : ∀ᵐ ω ∂μ, ∀ i, Integrable (fun t => L i (X t ω)) (timeMeasure_T T) :=
    ae_all_iff.mpr (fun i => (hL i).prod_left_ae)
  have he : (fun ω => u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) -
      u (ι 0 ω) (X 0 ω)) =ᵐ[μ] fun ω =>
      CalibratedSwitchingLimit.timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω +
        SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω + noise τ ι M m T ω := by
    filter_upwards [hpath, hmodes, hrate.prod_left_ae, hformula] with ω hω hmode hs hf
    exact pathwise_identity ι X u L M hω.1 hω.2 m T hmode hs hf
  have hjump : Integrable (SwitchingTelescoping.truncatedJumpSum τ ι X u m T) μ := by
    apply (((hterminal.sub hinitial).sub htime).sub hnoise.1).congr
    filter_upwards [he] with ω hω
    simp only [Pi.sub_apply]
    linarith
  refine ⟨hjump, ?_⟩
  have hsum : Integrable (fun ω =>
      CalibratedSwitchingLimit.timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω +
        SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω) μ := htime.add hjump
  have hh := integral_congr_ae he
  rw [integral_sub hterminal hinitial,
    integral_add hsum hnoise.1, integral_add htime hjump,
    hnoise.2, add_zero] at hh
  exact hh

end Expectations

end ItoPort.FiniteSwitchingIto
