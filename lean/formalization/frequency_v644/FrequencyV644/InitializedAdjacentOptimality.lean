import ItoPort.AdjacentControl

/-!
# Optimality of the named initialized adjacent policy

These conclusions refer to the policy's actual indexed interventions, including
every step of the finite adjacent walk at time zero.
-/

noncomputable section
namespace ItoPort.InitializedAdjacentOptimality

open Switching MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {N : ℕ} {eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}

/-- A calibrated family of separated adjacent bands yields this specific
initialized policy, including all steps of the finite prefix in its objective. -/
theorem calibrated (hc : 0 < cost) {g : Fin N → ℝ}
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r) (initial : Fin (N + 1)) :
    let p := PolicyInitialization.initializedChainPolicy (μ := μ) u w x initial
      hsep (fun r => (hb r).ordered)
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).initial
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le p t.toNNReal /
          (t : EReal)) atTop (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        (AdjacentBias.gain eta level g : EReal) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  let hS := CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx
  let j := PolicyInitialization.alignedLabel u w (fun r => (hb r).ordered) x initial
  have hj := PolicyInitialization.alignedLabel_spec u w (fun r => (hb r).ordered) x initial
  let tail := AdjacentPolicyControl.alignedPolicy S hS u w j hsep
    (fun r => (hb r).ordered) hj
  let m := PolicyInitialization.stepCount initial j
  let v := PolicyInitialization.walk initial j
  have h0 := PolicyInitialization.walk_zero initial j
  have hm := PolicyInitialization.walk_end initial j
  have hstep := PolicyInitialization.walk_changes initial j
  obtain ⟨hcount, htend, hgain⟩ := AdjacentPolicyControl.aligned_gain_eq
    hBF hBmeas hBcont hnull hF hx hc hb
    hsep j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun T => (PolicyInitializationGain.prepend_count_integrable_iff
      tail m v h0 hm hstep T).mpr (hcount T)
  · exact PolicyInitializationGain.average_prepend_tendsto S level (fun _ => 0) eta cost hc.le
      tail m v h0 hm hstep htend
  · exact (PolicyInitializationGain.gain_prepend S level (fun _ => 0) eta cost hc.le
      tail m v h0 hm hstep).trans hgain
  · have ha : ∀ᵐ ω ∂μ, ∀ n, tail.times (n + 1) ω < ⊤ →
        (tail.labels (n + 1) ω).val = (tail.labels n ω).val + 1 ∨
          (tail.labels n ω).val = (tail.labels (n + 1) ω).val + 1 := by
      apply ae_of_all
      intro ω n hn
      have h := AdjacentPolicyControl.alignedPolicy_adjacent S hS j hsep
        (fun r => (hb r).ordered) hj ω (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h
      exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
    have hp := PolicyInitializationGain.prepend_adjacent tail m v h0 hm hstep
      (fun n hn => PolicyInitialization.walk_adjacent initial j hn) ha
    filter_upwards [hp] with ω hω n hn hfinite
    have hf : (PolicyInitialization.prepend tail m v h0 hm hstep).times n ω < ⊤ := hfinite
    have h := hω (n - 1) (by simpa only [Nat.sub_add_cancel hn] using hf)
    rw [Nat.sub_add_cancel hn] at h
    exact h

/-- The named policy attains the full value, with integrable counts, convergence
of its expected average gain and adjacency of every finite intervention. -/
theorem optimal (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initial : Fin (N + 1)) :
    let p := PolicyInitialization.initializedChainPolicy (μ := μ) u w x initial
      hb.strict_separation hb.optimal.ordered
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).initial
    CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le p t.toNNReal /
          (t : EReal)) atTop (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  obtain ⟨hN, havg, hg, ha⟩ := calibrated hBF hBmeas hBcont hnull F x hF hx hc
    (hb.pairBand hF heta hc hnonneg hlevel) hb.strict_separation initial
  refine ⟨?_, hN, havg, ha⟩
  rw [AdjacentControl.value_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
    heta hc hnonneg hlevel hb initial]
  exact hg

end ItoPort.InitializedAdjacentOptimality
