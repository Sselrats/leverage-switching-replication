import Switching.BalancedPremium

/-!
# Signed residual comparison for actual occupation measures

Two signed gap identities and a common marginal give a candidate error
bound without requiring an attained optimal vector. A lower residual
envelope for all labels and an upper envelope on the candidate's occupied
labels suffice; running residuals need not be nonnegative.

The generic lemma exposes summed balance. The final theorems discharge
that assumption from the original balanced class for actual compact C2
biases. Extension to every nominal C1,1 certificate in supplement C1,
physical parameter changes, and stochastic policy identification are not
claimed by this module.
-/

noncomputable section
namespace Switching.ResidualComparison
open MeasureTheory Set Filter
open scoped BigOperators

variable {Label State : Type*} [Fintype Label] [DecidableEq Label]
  [MeasurableSpace State]

omit [DecidableEq Label] in
theorem component_le_marginal (m : Label → Measure State) (μ : Measure State)
    (hm : ∑ i, m i = μ) (i : Label) : m i ≤ μ := by
  rw [← hm]
  exact Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)

omit [DecidableEq Label] in
theorem sum_integrals_le_marginal (m : Label → Measure State) (μ : Measure State)
    (hm : ∑ i, m i = μ) (f : Label → State → ℝ) (upper : State → ℝ)
    (hf : ∀ i, Integrable (f i) (m i)) (hu : Integrable upper μ)
    (hle : ∀ i, ∀ᵐ x ∂m i, f i x ≤ upper x) :
    (∑ i, ∫ x, f i x ∂m i) ≤ ∫ x, upper x ∂μ := by
  have hui : ∀ i, Integrable upper (m i) := fun i =>
    hu.mono_measure (component_le_marginal m μ hm i)
  rw [← hm, integral_finsetSum_measure (fun i _ => hui i)]
  exact Finset.sum_le_sum fun i _ => integral_mono_ae (hf i) (hui i) (hle i)

omit [DecidableEq Label] in
theorem marginal_integral_le_sum (m : Label → Measure State) (μ : Measure State)
    (hm : ∑ i, m i = μ) (f : Label → State → ℝ) (lower : State → ℝ)
    (hf : ∀ i, Integrable (f i) (m i)) (hl : Integrable lower μ)
    (hle : ∀ i, ∀ᵐ x ∂m i, lower x ≤ f i x) :
    (∫ x, lower x ∂μ) ≤ ∑ i, ∫ x, f i x ∂m i := by
  have hli : ∀ i, Integrable lower (m i) := fun i =>
    hl.mono_measure (component_le_marginal m μ hm i)
  rw [← hm, integral_finsetSum_measure (fun i _ => hli i)]
  exact Finset.sum_le_sum fun i _ => integral_mono_ae (hli i) (hf i) (hle i)

omit [DecidableEq Label] in
theorem mass_one (m : Label → Measure State) [∀ i, IsFiniteMeasure (m i)]
    (μ : Measure State) [IsProbabilityMeasure μ] (hm : ∑ i, m i = μ) :
    (∑ i, (m i).real univ) = 1 := by
  have h := integral_finsetSum_measure (μ := m) (s := Finset.univ)
    (f := fun _ : State => (1 : ℝ)) (fun _ _ => integrable_const 1)
  rw [hm] at h
  simpa using h.symm

/-- Subtract signed gap identities and discard only the competitor's
nonnegative switching slack. The candidate's slack stays in the bound. -/
theorem objective_sub_le
    (m mN : Label → Measure State) (n nN : OccupationGap.Edge Label → Measure State)
    [∀ i, IsFiniteMeasure (m i)] [∀ i, IsFiniteMeasure (mN i)]
    [∀ e, IsFiniteMeasure (n e)] [∀ e, IsFiniteMeasure (nN e)]
    (μ : Measure State) [IsProbabilityMeasure μ]
    (hm : ∑ i, m i = μ) (hmN : ∑ i, mN i = μ)
    (R A h : Label → State → ℝ) (g cost : ℝ)
    (hR : ∀ i, Integrable (R i) (m i)) (hRN : ∀ i, Integrable (R i) (mN i))
    (hA : ∀ i, Integrable (A i) (m i)) (hAN : ∀ i, Integrable (A i) (mN i))
    (hd : ∀ e, Integrable (OccupationGap.biasDifference h e) (n e))
    (hdN : ∀ e, Integrable (OccupationGap.biasDifference h e) (nN e))
    (hb : (∑ i, ∫ x, A i x ∂m i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂n e) = 0)
    (hbN : (∑ i, ∫ x, A i x ∂mN i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂nN e) = 0)
    (lower upper : State → ℝ) (hl : Integrable lower μ) (hu : Integrable upper μ)
    (hlower : ∀ i, ∀ᵐ x ∂m i, lower x ≤ OccupationGap.runningResidual R A g i x)
    (hupper : ∀ i, ∀ᵐ x ∂mN i, OccupationGap.runningResidual R A g i x ≤ upper x)
    (hs : ∀ e, ∀ᵐ x ∂n e, 0 ≤ OccupationGap.switchingSlack h cost e x) :
    OccupationGap.objective m n R cost - OccupationGap.objective mN nN R cost ≤
      (∫ x, upper x - lower x ∂μ) + OccupationGap.switchingGap nN h cost := by
  have hgap := OccupationGap.gap_identity m n R A h g cost hR hA hd
    (mass_one m μ hm) hb
  have hgapN := OccupationGap.gap_identity mN nN R A h g cost hRN hAN hdN
    (mass_one mN μ hmN) hbN
  have hlow := marginal_integral_le_sum m μ hm _ lower
    (OccupationGap.runningResidual_integrable m R A hR hA g) hl hlower
  have hupp := sum_integrals_le_marginal mN μ hmN _ upper
    (OccupationGap.runningResidual_integrable mN R A hRN hAN g) hu hupper
  have hswitch := OccupationGap.sum_integrals_nonneg n
    (OccupationGap.switchingSlack h cost) hs
  change (∫ x, lower x ∂μ) ≤ OccupationGap.runningGap m R A g at hlow
  change OccupationGap.runningGap mN R A g ≤ (∫ x, upper x ∂μ) at hupp
  change 0 ≤ OccupationGap.switchingGap n h cost at hswitch
  rw [integral_sub hu hl]
  linarith

omit [Fintype Label] [DecidableEq Label] in
/-- A holding mask only has to contain labels actually occupied by the
candidate. No false pointwise assertion is made off their occupation. -/
theorem upper_of_holding_mask (mN : Label → Measure State)
    (mask : State → Set Label) (e : Label → State → ℝ)
    (upper : State → ℝ) (hmask : ∀ i, ∀ᵐ x ∂mN i, i ∈ mask x)
    (hbound : ∀ x i, i ∈ mask x → e i x ≤ upper x) :
    ∀ i, ∀ᵐ x ∂mN i, e i x ≤ upper x := by
  intro i
  exact (hmask i).mono fun x hx => hbound x i hx

section CompactCertificates

variable {F : ℝ} {N : ℕ}

def compactResidual (leverage fee : Fin (N + 1) → ℝ) (premium g F : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction) (i : Fin (N + 1)) (x : ℝ) : ℝ :=
  OccupationGap.runningResidual (OccupationPremium.reward leverage fee id premium)
    (fun i => GeneratorIdentity.generator F (φ i)) g i x

/-- All integrability and summed-balance inputs are discharged from the
original feasible vectors for this compact C2 certificate class. -/
theorem compact_gain_sub_le (hF : 1 < F) (p q : BalancedPremium.Policy F N)
    (leverage fee : Fin (N + 1) → ℝ) (cost premium g : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (lower upper : ℝ → ℝ)
    (hl : Integrable lower (GammaMeasure.law F))
    (hu : Integrable upper (GammaMeasure.law F))
    (hlower : ∀ i, ∀ᵐ x ∂GammaMeasure.law F,
      lower x ≤ compactResidual leverage fee premium g F φ i x)
    (hupper : ∀ i, ∀ᵐ x ∂BalancedPremium.occupation q i,
      compactResidual leverage fee premium g F φ i x ≤ upper x)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ x, 0 < x →
      (φ e.val.2) x - (φ e.val.1) x ≤ cost) :
    BalancedPremium.gain leverage fee cost p premium -
      BalancedPremium.gain leverage fee cost q premium ≤
      (∫ x, upper x - lower x ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have : ∀ e, IsFiniteMeasure (p.val.2 e) := p.property.switching_finite
  have : ∀ e, IsFiniteMeasure (q.val.2 e) := q.property.switching_finite
  apply objective_sub_le (BalancedPremium.occupation p) (BalancedPremium.occupation q)
    (BalancedPremium.switching p) (BalancedPremium.switching q) (GammaMeasure.law F)
    (BalancedPremium.marginal hF p) (BalancedPremium.marginal hF q)
    (OccupationPremium.reward leverage fee id premium)
    (fun i => GeneratorIdentity.generator F (φ i)) (fun i => (φ i).toFun) g cost
    (BalancedPremium.reward_integrable hF p leverage fee premium)
    (BalancedPremium.reward_integrable hF q leverage fee premium)
    (fun i => (φ i).generator_integrable F _)
    (fun i => (φ i).generator_integrable F _)
    (fun e => ((φ e.val.2).integrable _).sub ((φ e.val.1).integrable _))
    (fun e => ((φ e.val.2).integrable _).sub ((φ e.val.1).integrable _))
    (CompactBalance.summed_tests F _ _ p.property.balance φ)
    (CompactBalance.summed_tests F _ _ q.property.balance φ) lower upper hl hu
    (fun i => ae_mono (GammaOccupation.occupation_le_law _
      (BalancedPremium.marginal hF p) i) (hlower i)) hupper
  intro e
  filter_upwards [p.property.switching_positive e] with x hx
  exact sub_nonneg.mpr (hstrip e x hx)

/-- A finite bound for the actual supremum, with no optimizer assumption. -/
theorem compact_value_sub_gain_le (hF : 1 < F) (q : BalancedPremium.Policy F N)
    (leverage fee : Fin (N + 1) → ℝ) (cost premium g : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (lower upper : ℝ → ℝ)
    (hl : Integrable lower (GammaMeasure.law F))
    (hu : Integrable upper (GammaMeasure.law F))
    (hlower : ∀ i, ∀ᵐ x ∂GammaMeasure.law F,
      lower x ≤ compactResidual leverage fee premium g F φ i x)
    (hupper : ∀ i, ∀ᵐ x ∂BalancedPremium.occupation q i,
      compactResidual leverage fee premium g F φ i x ≤ upper x)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ x, 0 < x →
      (φ e.val.2) x - (φ e.val.1) x ≤ cost) :
    0 ≤ BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ∧
    BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ≤
      (∫ x, upper x - lower x ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost := by
  let b := (∫ x, upper x - lower x ∂GammaMeasure.law F) +
    OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost
  have hp : ∀ p : BalancedPremium.Policy F N,
      BalancedPremium.gain leverage fee cost p premium ≤
        b + BalancedPremium.gain leverage fee cost q premium := by
    intro p
    have h := compact_gain_sub_le hF p q leverage fee cost premium g φ lower upper
      hl hu hlower hupper hstrip
    dsimp only [b]
    linarith
  have hb : BddAbove (Set.range fun p : BalancedPremium.Policy F N =>
      BalancedPremium.gain leverage fee cost p premium) :=
    ⟨b + BalancedPremium.gain leverage fee cost q premium, by rintro _ ⟨p, rfl⟩; exact hp p⟩
  have hq := le_csSup hb (Set.mem_range_self (f := fun p : BalancedPremium.Policy F N =>
    BalancedPremium.gain leverage fee cost p premium) q)
  have hv : BalancedPremium.value F N leverage fee cost premium ≤
      b + BalancedPremium.gain leverage fee cost q premium := by
    apply csSup_le ⟨_, Set.mem_range_self q⟩
    rintro _ ⟨p, rfl⟩
    exact hp p
  exact ⟨sub_nonneg.mpr hq, by dsimp only [b] at hv; linarith⟩

end CompactCertificates

section FiniteEnvelopes

omit [Fintype Label] [DecidableEq Label] in
theorem integrable_sup' (μ : Measure State) (S : Finset Label) (hS : S.Nonempty)
    (f : Label → State → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (S.sup' hS f) μ :=
  Finset.sup'_induction hS f (p := fun f => Integrable f μ)
    (fun _ hu _ hv => hu.sup hv) hf

omit [Fintype Label] [DecidableEq Label] in
theorem integrable_inf' (μ : Measure State) (S : Finset Label) (hS : S.Nonempty)
    (f : Label → State → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (S.inf' hS f) μ :=
  Finset.inf'_induction hS f (p := fun f => Integrable f μ)
    (fun _ hu _ hv => hu.inf hv) hf

variable {F : ℝ} {N : ℕ}

theorem compactResidual_integrable (hF : 1 < F)
    (leverage fee : Fin (N + 1) → ℝ) (premium g : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction) (i : Fin (N + 1)) :
    Integrable (compactResidual leverage fee premium g F φ i) (GammaMeasure.law F) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  exact ((integrable_const g).sub
    (OccupationPremium.reward_integrable (fun _ : Fin (N + 1) => GammaMeasure.law F)
      leverage fee id (fun _ => GammaMeasure.integrable_id_law hF) premium i)).sub
    ((φ i).generator_integrable F _)

/-- A completely specified finite residual bound: the upper envelope is
the actual maximum over a fixed holding mask and the lower envelope is
the actual minimum over the full menu. Envelope integrability is proved,
not added as a separate certificate obligation. -/
theorem compact_value_sub_gain_le_finite_mask (hF : 1 < F)
    (q : BalancedPremium.Policy F N)
    (leverage fee : Fin (N + 1) → ℝ) (cost premium g : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (S : Finset (Fin (N + 1))) (hS : S.Nonempty)
    (hsupport : ∀ i, i ∉ S → BalancedPremium.occupation q i = 0)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ x, 0 < x →
      (φ e.val.2) x - (φ e.val.1) x ≤ cost) :
    let e := compactResidual leverage fee premium g F φ
    let lower := Finset.univ.inf' Finset.univ_nonempty e
    let upper := S.sup' hS e
    0 ≤ BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ∧
    BalancedPremium.value F N leverage fee cost premium -
      BalancedPremium.gain leverage fee cost q premium ≤
      (∫ x, upper x - lower x ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost := by
  dsimp only
  apply compact_value_sub_gain_le hF q leverage fee cost premium g φ _ _
    (integrable_inf' _ _ _ _ (fun i _ => compactResidual_integrable hF leverage fee premium g φ i))
    (integrable_sup' _ _ _ _ (fun i _ => compactResidual_integrable hF leverage fee premium g φ i))
    _ _ hstrip
  · intro i
    exact Eventually.of_forall fun x => by
      rw [Finset.inf'_apply]
      exact Finset.inf'_le (fun j => compactResidual leverage fee premium g F φ j x)
        (Finset.mem_univ i)
  · intro i
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun x => by
        rw [Finset.sup'_apply]
        exact Finset.le_sup' (fun j => compactResidual leverage fee premium g F φ j x) hi
    · rw [hsupport i hi]
      simp

end FiniteEnvelopes
end Switching.ResidualComparison
end
