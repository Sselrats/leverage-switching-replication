import ItoPort.PolicyInitialization

/-!
# Gain invariance under finite time-zero initialization

The actual post-intervention process is preserved and every prepended index
is charged. The finite-horizon extended payoff therefore decreases by exactly
the deterministic initialization charge. After division by time this charge
vanishes, including for policies whose expected switching count is infinite.
The latter case uses the one-sided extended expectation, never the totalized
real Bochner integral.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ItoPort.PolicyInitializationGain

open MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl PolicyInitialization
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [MeasurableSpace Label]
  {𝓕 : Filtration ℝ≥0 mΩ} {i j : Label}

theorem prepend_count_integrable_iff (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) (T : ℝ≥0) :
    Integrable (fun ω => (SwitchingCount.count (prepend p m v h0 hm hstep).times T ω : ℝ)) μ ↔
      Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ := by
  have he : (fun ω => (SwitchingCount.count (prepend p m v h0 hm hstep).times T ω : ℝ)) =ᵐ[μ]
      fun ω => (m : ℝ) + (SwitchingCount.count p.times T ω : ℝ) := by
    filter_upwards [prepend_count p m v h0 hm hstep] with ω hc
    rw [hc T, Nat.cast_add]
  rw [integrable_congr he]
  constructor
  · intro h
    apply (h.sub (integrable_const (m : ℝ))).congr
    exact ae_of_all _ (fun ω => by
      change (m : ℝ) + (SwitchingCount.count p.times T ω : ℝ) - m =
        (SwitchingCount.count p.times T ω : ℝ)
      ring)
  · exact fun h => (integrable_const (m : ℝ)).add h

variable [Fintype Label] [MeasurableSingletonClass Label]

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
theorem runningReward_prepend (level fee : Label → ℝ) (eta : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingRewardIntegrability.runningReward level fee eta
          (prepend p m v h0 hm hstep).process X T ω =
        SwitchingRewardIntegrability.runningReward level fee eta p.process X T ω := by
  filter_upwards [prepend_process p m v h0 hm hstep] with ω he T
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    simp only [SwitchingRewardIntegrability.rewardRate, he t])

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
theorem payoff_prepend (level fee : Label → ℝ) (eta cost : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      ExtendedPayoff.payoff cost
          (SwitchingRewardIntegrability.runningReward level fee eta
            (prepend p m v h0 hm hstep).process X T)
          (SwitchingCount.count (prepend p m v h0 hm hstep).times T) ω =
        ExtendedPayoff.payoff cost
          (SwitchingRewardIntegrability.runningReward level fee eta p.process X T)
          (SwitchingCount.count p.times T) ω - cost * m := by
  filter_upwards [runningReward_prepend level fee eta X p m v h0 hm hstep,
    prepend_count p m v h0 hm hstep] with ω hR hN T
  simp only [ExtendedPayoff.payoff, hR T, hN T, Nat.cast_add]
  ring

variable {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : Label → ℝ) (eta cost : ℝ) (hcost : 0 ≤ cost)

theorem finiteGain_eq_integral_of_payoff_integrable
    (p : Policy (μ := μ) 𝓕 j) (T : ℝ≥0)
    (hY : Integrable (ExtendedPayoff.payoff cost
      (SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T)
      (SwitchingCount.count p.times T)) μ) :
    finiteGain S level fee eta cost hcost p T =
      ((∫ ω, ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T)
        (SwitchingCount.count p.times T) ω ∂μ : ℝ) : EReal) :=
  ExtendedPayoff.expectation_eq_integral hY

theorem finiteGain_prepend_of_integrable_payoff
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) (T : ℝ≥0)
    (hY : Integrable (ExtendedPayoff.payoff cost
      (SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T)
      (SwitchingCount.count p.times T)) μ) :
    finiteGain S level fee eta cost hcost (prepend p m v h0 hm hstep) T =
      finiteGain S level fee eta cost hcost p T - ((cost * m : ℝ) : EReal) := by
  have he := (payoff_prepend level fee eta cost S.process p m v h0 hm hstep).mono
    (fun _ h => h T)
  have hnew := (hY.sub (integrable_const (cost * (m : ℝ)))).congr
    (he.mono (fun _ h => h.symm))
  rw [finiteGain_eq_integral_of_payoff_integrable S level fee eta cost hcost _ T hnew,
    finiteGain_eq_integral_of_payoff_integrable S level fee eta cost hcost _ T hY,
    ← EReal.coe_sub]
  congr 1
  rw [integral_congr_ae he, integral_sub hY (integrable_const _), integral_const]
  simp

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] in
theorem count_lintegral_eq_top_of_not_integrable {N : Ω → ℕ} (hN : Measurable N)
    (hnot : ¬ Integrable (fun ω => (N ω : ℝ)) μ) :
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∞ := by
  by_contra hne
  apply hnot
  have hm : Measurable (fun ω => (N ω : ℝ)) := by fun_prop
  apply (lintegral_ofReal_ne_top_iff_integrable
    hm.aestronglyMeasurable
    (ae_of_all _ (fun ω => Nat.cast_nonneg (N ω)))).mp
  simpa only [ENNReal.ofReal_natCast] using hne

/-- Exact shift for the full extended-payoff class, without a finite
expected-count assumption and including zero switching cost. -/
theorem finiteGain_prepend
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) (T : ℝ≥0) :
    finiteGain S level fee eta cost hcost (prepend p m v h0 hm hstep) T =
      finiteGain S level fee eta cost hcost p T - ((cost * m : ℝ) : EReal) := by
  have hR := SwitchingRewardIntegrability.runningReward_integrable level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T)
  by_cases hc : cost = 0
  · apply finiteGain_prepend_of_integrable_payoff S level fee eta cost hcost p m v h0 hm hstep T
    apply hR.congr
    exact ae_of_all _ (fun ω => by simp [ExtendedPayoff.payoff, hc])
  · have hcpos : 0 < cost := lt_of_le_of_ne hcost (Ne.symm hc)
    by_cases hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ
    · exact finiteGain_prepend_of_integrable_payoff S level fee eta cost hcost p m v
        h0 hm hstep T (hR.sub (hN.const_mul cost))
    · have hN' := (prepend_count_integrable_iff p m v h0 hm hstep T).not.mpr hN
      have hbot (q : Policy (μ := μ) 𝓕 i)
          (hq : ¬ Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) :
          finiteGain S level fee eta cost hcost q T = ⊥ := by
        exact ExtendedPayoff.expectation_payoff_eq_bot
          (SwitchingRewardIntegrability.runningReward_integrable level fee eta
            q.process_measurable S.measurable T (S.integrable_prod T))
          (SwitchingCount.measurable_count q.times q.times_measurable T) hcpos
          (count_lintegral_eq_top_of_not_integrable
            (SwitchingCount.measurable_count q.times q.times_measurable T) hq)
      have hold : finiteGain S level fee eta cost hcost p T = ⊥ := by
        exact ExtendedPayoff.expectation_payoff_eq_bot hR
          (SwitchingCount.measurable_count p.times p.times_measurable T) hcpos
          (count_lintegral_eq_top_of_not_integrable
            (SwitchingCount.measurable_count p.times p.times_measurable T) hN)
      rw [hbot _ hN', hold, EReal.bot_sub]

/-- The normalized discrepancy is an ordinary deterministic real term. -/
theorem average_prepend
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n)
    {t : ℝ} (ht : 0 ≤ t) :
    finiteGain S level fee eta cost hcost (prepend p m v h0 hm hstep) t.toNNReal /
        (t : EReal) =
      ((-(cost * m) / t : ℝ) : EReal) +
        finiteGain S level fee eta cost hcost p t.toNNReal / (t : EReal) := by
  rw [finiteGain_prepend S level fee eta cost hcost p m v h0 hm hstep,
    sub_eq_add_neg, add_comm, EReal.add_div_of_nonneg_right (by exact_mod_cast ht),
    ← EReal.coe_neg, ← EReal.coe_div]

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] in
theorem liminf_add_vanishing_real {f : ℝ → EReal} {e : ℝ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    liminf (fun t => (e t : EReal) + f t) atTop = liminf f atTop := by
  have heq : ((fun t => (e t : EReal)) + f) = (fun t => (e t : EReal) + f t) := rfl
  rw [← heq]
  have he' := EReal.tendsto_coe.mpr he
  have hi : liminf (fun t => (e t : EReal)) atTop = 0 := by
    simpa only [EReal.coe_zero] using he'.liminf_eq
  have hs : limsup (fun t => (e t : EReal)) atTop = 0 := by
    simpa only [EReal.coe_zero] using he'.limsup_eq
  apply le_antisymm
  · have h := EReal.liminf_add_le (u := fun t => (e t : EReal)) (v := f)
      (f := atTop) (Or.inl (by rw [hs]; exact EReal.coe_ne_bot 0))
      (Or.inl (by rw [hs]; exact EReal.coe_ne_top 0))
    simpa only [hs, zero_add] using h
  · have h := EReal.le_liminf_add (u := fun t => (e t : EReal)) (v := f) (f := atTop)
    simpa only [hi, zero_add] using h

/-- A finite initialization preserves the paper's full extended-real liminf,
whether its gain is finite, positive infinite, or negative infinite. -/
theorem gain_prepend
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    gain S level fee eta cost hcost (prepend p m v h0 hm hstep) =
      gain S level fee eta cost hcost p := by
  unfold gain
  rw [liminf_congr (show (fun t : ℝ =>
    finiteGain S level fee eta cost hcost (prepend p m v h0 hm hstep) t.toNNReal /
      (t : EReal)) =ᶠ[atTop] fun t =>
      ((-(cost * m) / t : ℝ) : EReal) +
        finiteGain S level fee eta cost hcost p t.toNNReal / (t : EReal) from by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact average_prepend S level fee eta cost hcost p m v h0 hm hstep ht)]
  exact liminf_add_vanishing_real (tendsto_id.const_div_atTop (-(cost * (m : ℝ))))

/-- The stronger convergence statement is also preserved, with an arbitrary
extended-real limit. -/
theorem average_prepend_tendsto
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) {g : EReal}
    (hg : Tendsto (fun t : ℝ =>
      finiteGain S level fee eta cost hcost p t.toNNReal / (t : EReal)) atTop (𝓝 g)) :
    Tendsto (fun t : ℝ =>
      finiteGain S level fee eta cost hcost (prepend p m v h0 hm hstep) t.toNNReal /
        (t : EReal)) atTop (𝓝 g) := by
  have he : Tendsto (fun t : ℝ => ((-(cost * m) / t : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa only [EReal.coe_zero, id_eq] using
      EReal.tendsto_coe.mpr (tendsto_id.const_div_atTop (-(cost * (m : ℝ))))
  have hadd := EReal.continuousAt_add
    (p := ((0 : EReal), g)) (Or.inl (EReal.coe_ne_top 0)) (Or.inl (EReal.coe_ne_bot 0))
  have h := hadd.tendsto.comp (he.prodMk_nhds hg)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (average_prepend S level fee eta cost hcost p m v h0 hm hstep ht).symm

/-- Change the prescribed initial label by one genuine switch at time zero,
or leave the policy untouched when the two initial labels already coincide. -/
def transfer (p : Policy (μ := μ) 𝓕 j) (i : Label) : Policy (μ := μ) 𝓕 i := by
  classical
  exact if hij : i = j then hij.symm ▸ p else prependOne p i (Ne.symm hij)

theorem gain_transfer (p : Policy (μ := μ) 𝓕 j) (i : Label) :
    gain S level fee eta cost hcost (transfer p i) = gain S level fee eta cost hcost p := by
  classical
  by_cases hij : i = j
  · subst i
    simp [transfer]
  · simp only [transfer, hij]
    exact gain_prepend S level fee eta cost hcost p 1 (fun n => if n = 0 then i else j)
      (by simp) (by simp) (by
        intro n hn
        have hn0 : n = 0 := by omega
        simpa [hn0] using Ne.symm hij)

theorem average_transfer_tendsto (p : Policy (μ := μ) 𝓕 j) (i : Label) {g : EReal}
    (hg : Tendsto (fun t : ℝ =>
      finiteGain S level fee eta cost hcost p t.toNNReal / (t : EReal)) atTop (𝓝 g)) :
    Tendsto (fun t : ℝ =>
      finiteGain S level fee eta cost hcost (transfer p i) t.toNNReal / (t : EReal))
      atTop (𝓝 g) := by
  classical
  by_cases hij : i = j
  · subst i
    simpa [transfer] using hg
  · simp only [transfer, hij]
    exact average_prepend_tendsto S level fee eta cost hcost p 1
      (fun n => if n = 0 then i else j) (by simp) (by simp) (by
        intro n hn
        have hn0 : n = 0 := by omega
        simpa [hn0] using Ne.symm hij) hg

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem transfer_count_integrable_iff (p : Policy (μ := μ) 𝓕 j) (i : Label) (T : ℝ≥0) :
    Integrable (fun ω => (SwitchingCount.count (transfer p i).times T ω : ℝ)) μ ↔
      Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ := by
  classical
  by_cases hij : i = j
  · subst i
    simp [transfer]
  · simp only [transfer, hij]
    exact prepend_count_integrable_iff p 1 (fun n => if n = 0 then i else j)
      (by simp) (by simp) (by
        intro n hn
        have hn0 : n = 0 := by omega
        simpa [hn0] using Ne.symm hij) T

/-- Full policy values are independent of the prescribed pre-intervention
label. The proof transfers actual admissible policies in both directions. -/
theorem value_initialLabel_eq (𝓕 : Filtration ℝ≥0 mΩ) (i j : Label) :
    value S level fee eta cost hcost 𝓕 i = value S level fee eta cost hcost 𝓕 j := by
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [← gain_transfer S level fee eta cost hcost p j]
    exact gain_le_value S level fee eta cost hcost _
  · apply iSup_le
    intro p
    rw [← gain_transfer S level fee eta cost hcost p i]
    exact gain_le_value S level fee eta cost hcost _

section FiniteChain

variable {N : ℕ} {a b : Fin (N + 1)}

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
    [IsProbabilityMeasure μ] in
/-- All finite jumps remain adjacent when the finite initialization path and
the original policy have adjacent jumps. Simultaneous zero-time jumps are
retained index by index. -/
theorem prepend_adjacent (p : Policy (μ := μ) 𝓕 b) (m : ℕ) (v : ℕ → Fin (N + 1))
    (h0 : v 0 = a) (hm : v m = b) (hstep : ∀ n < m, v (n + 1) ≠ v n)
    (hwalk : ∀ n < m,
      (v (n + 1)).val = (v n).val + 1 ∨ (v n).val = (v (n + 1)).val + 1)
    (hp : ∀ᵐ ω ∂μ, ∀ n, p.times (n + 1) ω < ⊤ →
      (p.labels (n + 1) ω).val = (p.labels n ω).val + 1 ∨
        (p.labels n ω).val = (p.labels (n + 1) ω).val + 1) :
    ∀ᵐ ω ∂μ, ∀ n, (prepend p m v h0 hm hstep).times (n + 1) ω < ⊤ →
      ((prepend p m v h0 hm hstep).labels (n + 1) ω).val =
          ((prepend p m v h0 hm hstep).labels n ω).val + 1 ∨
        ((prepend p m v h0 hm hstep).labels n ω).val =
          ((prepend p m v h0 hm hstep).labels (n + 1) ω).val + 1 := by
  filter_upwards [hp] with ω h n hn
  change prependTimes m p.times (n + 1) ω < ⊤ at hn
  change (prependLabels m v p.labels (n + 1) ω).val =
      (prependLabels m v p.labels n ω).val + 1 ∨
    (prependLabels m v p.labels n ω).val =
      (prependLabels m v p.labels (n + 1) ω).val + 1
  by_cases hprefix : n + 1 ≤ m
  · simp only [prependLabels, hprefix, show n ≤ m by omega, ite_true]
    exact hwalk n (by omega)
  · have hnfinite : p.times (n + 1 - m) ω < ⊤ := by
      simpa only [prependTimes, hprefix, ite_false] using hn
    by_cases hboundary : n = m
    · subst n
      simp only [prependLabels, hprefix, ite_false, le_refl, ite_true,
        Nat.add_sub_cancel_left, hm]
      simpa only [zero_add, p.initial_label ω] using h 0 (by simpa using hnfinite)
    · have hnold : ¬ n ≤ m := by omega
      have heq : n + 1 - m = (n - m) + 1 := by omega
      simp only [prependLabels, hprefix, hnold, ite_false, heq]
      exact h (n - m) (by simpa only [heq] using hnfinite)

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- The actual adjacent initialization already constructed for the finite
chain has the same full long-run gain as its aligned tail policy. -/
theorem gain_initializedChainPolicy (level fee : Fin (N + 1) → ℝ)
    (u w : Fin N → ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r) :
    gain S level fee eta cost hcost
        (initializedChainPolicy u w x initial hsep hband S.adapted S.continuous S.initial) =
      gain S level fee eta cost hcost
        (alignedTail u w x initial hsep hband S.adapted S.continuous S.initial) :=
  gain_prepend S level fee eta cost hcost _ _ _ _ _ _

end FiniteChain

end ItoPort.PolicyInitializationGain
