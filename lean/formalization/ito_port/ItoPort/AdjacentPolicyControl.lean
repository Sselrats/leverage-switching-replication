import ItoPort.AdjacentStochasticCertificate
import ItoPort.PolicyInitialization
import ItoPort.CIRBiasIto
import ItoPort.SwitchingTelescoping
import ItoPort.CalibratedPolicyGain
import ItoPort.PolicyInitializationGain

/-!
# Actual calibrated adjacent policies

The policy is the recursive closed-exit finite-chain policy, with its
admissibility proved in `PolicyInitialization`. Closed initial alignment
allows a first switch at time zero. Its actual indexed jumps reach the
calibrated contacts, and its occupied regions give the actual assembled
Poisson equation. No expected-count, gain, or holding-identity premise is
introduced here.
-/

noncomputable section
namespace ItoPort.AdjacentPolicyControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

variable {N : ℕ} {F eta cost : ℝ}
variable {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}

/-- Nearest-neighbor continuation inequalities imply all the active
primitive branches in the finite-sum bias. -/
theorem activeAt_of_continuation {k : Fin (N + 1)} {x : ℝ}
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hx : FiniteChainHysteresis.ContinuationOpen u w k x) :
    AdjacentBias.ActiveAt u w k x := by
  constructor
  · intro r hr
    have hk : k ≠ 0 := by intro he; subst k; simp at hr
    obtain ⟨s, hs⟩ := Fin.exists_succ_eq_of_ne_zero hk
    have hxs : x < w s := hx.2 s hs.symm
    by_cases hrs : r = s
    · simpa only [hrs] using hxs
    · have hlt : r < s := by
        have hv := congrArg Fin.val hs
        have hn := Fin.val_ne_of_ne hrs
        simp only [Fin.val_succ] at hv
        change r.val < s.val
        omega
      exact hxs.trans ((hsep r s hlt).trans (hband r))
  · intro r hr
    let s : Fin N := ⟨k.val, lt_of_le_of_lt hr r.isLt⟩
    have hs : k = s.castSucc := Fin.ext rfl
    have hsx : u s < x := hx.1 s hs
    by_cases hrs : r = s
    · simpa only [hrs] using hsx
    · have hlt : s < r := by
        have hn := Fin.val_ne_of_ne hrs
        change k.val < r.val
        dsimp [s] at hn
        omega
      exact ((hband r).trans (hsep s r hlt)).trans hsx

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Every finite positive-index intervention of the actual aligned policy
has exactly its switching cost as the actual adjacent-bias jump. -/
theorem switchJump_eq_cost
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (i : Fin (N + 1)) {ω : Ω}
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i (X 0 ω))
    {n : ℕ} (hn : 1 ≤ n)
    (hfinite : FiniteChainHysteresis.times X u w (fun _ => i) n ω < ⊤) :
    SwitchingTelescoping.switchJump
      (FiniteChainHysteresis.times X u w (fun _ => i))
      (FiniteChainHysteresis.labels X u w (fun _ => i)) X
      (AdjacentBias.barBias F eta cost level g u w) n ω = cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime
      (FiniteChainHysteresis.times X u w (fun _ => i)) (m + 1) ω = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  rcases FiniteChainHysteresis.switch_adjacent u w (fun _ => i) hsep
    (fun r => (hb r).ordered) hcont hinit ht.symm with
    ⟨r, hbefore, hstate, hafter⟩ | ⟨r, hbefore, hstate, hafter⟩
  · simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one,
      hbefore, hafter, hstate] using AdjacentBiasGrowth.lower_contact_jump hb r
  · simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one,
      hbefore, hafter, hstate] using AdjacentBiasGrowth.upper_contact_jump hb r

/-- Holding calibration is an actual pathwise consequence of the recursive
policy's occupied region, including its endpoint-label conventions. -/
theorem holding_generator_eq (hF : 1 < F)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (i : Fin (N + 1)) {ω : Ω}
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i (X 0 ω))
    (t : ℝ≥0) (hx : 0 < X t ω) :
    GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w
      (FiniteChainHysteresis.process X u w (fun _ => i) t ω)) (X t ω) +
      GeneratorIdentity.reward eta
        (level (FiniteChainHysteresis.process X u w (fun _ => i) t ω)) (X t ω) =
      AdjacentBias.gain eta level g :=
  AdjacentBiasGrowth.continuation_generator_eq hF hb.roots hx
    (activeAt_of_continuation hsep (fun r => (hb r).ordered)
      (FiniteChainHysteresis.occupied_region u w (fun _ => i) hsep
        (fun r => (hb r).ordered) hcont hinit t))

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {x₀ : ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Use the actual finite-chain admissibility proof for any constructed
CIR solution adapted to the supplied filtration. -/
def alignedPolicy (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (hS : StronglyAdapted 𝓕 S.process) (u w : Fin N → ℝ) (i : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 i :=
  PolicyInitialization.alignedChainPolicy u w i hsep hband hS S.continuous
    (fun ω => by simpa only [S.initial] using hinit)

/-- A globally measurable zero-contact representative of the actual
adjacent generator. Values at the contacts do not affect CIR time integrals. -/
theorem generator_measurable (D : Finset ℝ) (f : ℝ → ℝ) :
    Measurable (CIRBiasIto.generator F f D) := by
  classical
  exact Measurable.ite D.measurableSet measurable_const
    (AdjacentHuberGenerator.generator_measurable F f)

/-- Every finite actual intervention changes the label by one adjacent
index. The statement includes any first intervention at time zero. -/
theorem alignedPolicy_adjacent
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (hS : StronglyAdapted 𝓕 S.process) (i : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    let q := alignedPolicy S hS u w i hsep hband hinit
    ∀ ω n, 1 ≤ n → q.times n ω < ⊤ →
      (q.labels n ω).val + 1 = (q.labels (n - 1) ω).val ∨
      (q.labels (n - 1) ω).val + 1 = (q.labels n ω).val := by
  intro q ω n hn hfinite
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hin : FiniteChainHysteresis.ContinuationClosed u w i (S.process 0 ω) := by
    simpa only [S.initial] using hinit
  rcases FiniteChainHysteresis.switch_adjacent (X := S.process) u w (fun _ => i)
    hsep hband S.continuous hin ht.symm with
      ⟨r, hbefore, _, hafter⟩ | ⟨r, hbefore, _, hafter⟩
  · right
    change (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m.succ - 1) ω).val + 1 =
      (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m + 1) ω).val
    simp only [Nat.succ_sub_one, hbefore, hafter, Fin.val_castSucc, Fin.val_succ]
  · left
    change (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m + 1) ω).val + 1 =
      (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m.succ - 1) ω).val
    simp only [Nat.succ_sub_one, hbefore, hafter, Fin.val_castSucc, Fin.val_succ]

/-- The actual aligned adjacent policy attains the assembled calibrated
value. All finite expected counts and the deterministic-time expected-gain
limit are consequences, not inputs. -/
theorem aligned_gain_eq
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r) (i : Fin (N + 1))
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    let q := alignedPolicy S
      (CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀)
      u w i hsep (fun r => (hb r).ordered) hinit
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le q =
        (AdjacentBias.gain eta level g : EReal) := by
  classical
  let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
  let hS := CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀
  let q := alignedPolicy S hS u w i hsep (fun r => (hb r).ordered) hinit
  let f := AdjacentBias.barBias F eta cost level g u w
  let D := (AdjacentBiasGrowth.finite_knots u w).toFinset
  have hD : (D : Set ℝ) = AdjacentBiasGrowth.knots u w := Set.Finite.coe_toFinset _
  have hnot {y : ℝ} (hy : y ∉ D) : y ∉ AdjacentBiasGrowth.knots u w := by
    simpa only [← hD, Finset.mem_coe] using hy
  let L := fun j : Fin (N + 1) => CIRBiasIto.generator F (f j) D
  obtain ⟨K, hK, hk⟩ := AdjacentBiasGrowth.uniform_bounds (cost := cost) hF hb.roots
  let C := AdjacentBiasGrowth.generatorGrowth eta level g
  have hC : 0 ≤ C := AdjacentBiasGrowth.generatorGrowth_nonneg eta level g
  have hf1 (j : Fin (N + 1)) : ContDiffOn ℝ 1 (f j) (Ioi 0) :=
    (AdjacentBias.barBias_C1 hF hb.roots cost j).contDiffOn
  have hf2 (j : Fin (N + 1)) : ContDiffOn ℝ 2 (f j) (Ioi 0 \ (D : Set ℝ)) := by
    intro y hy
    exact (AdjacentBiasGrowth.barBias_C2_away hF hb.roots (hnot hy.2) j).contDiffWithinAt
  have hslope (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) : |deriv (f j) y| ≤ K :=
    (hk j y hy.le).1
  have hgen (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) (hyD : y ∉ D) :
      |GeneratorIdentity.generator F (f j) y| ≤ C * (1 + y) :=
    AdjacentBiasGrowth.generator_abs_le hF hb.roots hy (hnot hyD) j
  have hLm (j : Fin (N + 1)) : Measurable (L j) := generator_measurable D (f j)
  have hLb (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) :
      |L j y| ≤ C * (1 + |y|) := by
    simpa only [abs_of_pos hy] using CIRBiasIto.generator_abs_le hC (hgen j) hy
  have hnoise : ∀ T : ℝ≥0, ∀ j : Fin (N + 1), ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous (fun t => M t ω)) ∧ Martingale M 𝓕 μ ∧
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f j (S.process t ω) = f j (S.process 0 ω) +
          (∫ s, L j (S.process s ω) ∂timeMeasure_T t) + M t ω := by
    intro T j
    obtain ⟨M, hMc, hMm, _, _, he⟩ := CIRBiasIto.exists_filtered_formula
      hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
      (hf1 j) hK (hslope j) D (hf2 j) hC (hgen j) T hBF hnull
    refine ⟨M, hMc, hMm, ?_⟩
    simpa only [S, CIRConstructedProcess.construct,
      CIRUnclippedPath.process_zero] using he
  choose M hMc hMm he using hnoise
  have hformula (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ j t, t ≤ T →
      f j (S.process t ω) = f j (S.process 0 ω) +
        (∫ s, L j (S.process s ω) ∂timeMeasure_T t) + M T j t ω :=
    ae_all_iff.mpr (he T)
  have hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → q.times n ω < ⊤ →
      SwitchingTelescoping.switchJump q.times q.labels S.process f n ω = cost := by
    apply ae_of_all
    intro ω n hn hfinite
    apply switchJump_eq_cost hb hsep S.continuous i _ hn hfinite
    simpa only [S.initial] using hinit
  have hholding (T : ℝ≥0) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (q.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level (fun _ => 0) eta q.process S.process z.1 z.2 =
          AdjacentBias.gain eta level g := by
    have havoid := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal hBm hBc
      F x₀ hF hx₀ T D.finite_toSet.countable
    filter_upwards [havoid] with z hz
    have hzD : S.process z.1 z.2 ∉ D := hz
    change CIRBiasIto.generator F (f (q.process z.1 z.2)) D (S.process z.1 z.2) + _ = _
    rw [CIRBiasIto.generator_eq hzD]
    have hin : FiniteChainHysteresis.ContinuationClosed u w i (S.process 0 z.2) := by
      simpa only [S.initial] using hinit
    have hh := holding_generator_eq (X := S.process) hF hb hsep S.continuous i hin z.1
      (S.positive z.1 z.2)
    have hqp : q.process = FiniteChainHysteresis.process S.process u w (fun _ => i) := rfl
    rw [hqp]
    dsimp only [f]
    convert hh using 1
    simp only [SwitchingRewardIntegrability.rewardRate, OccupationPremium.reward,
      GeneratorIdentity.reward, id_eq, sub_zero]
    ring
  exact CalibratedPolicyGain.gain_eq_of_modewise_formula S q f L
    (fun j => (AdjacentBias.barBias_C1 hF hb.roots cost j).continuous.measurable)
    (fun j y _ => (AdjacentBias.barBias_C1 hF hb.roots cost j).differentiable one_ne_zero y)
    (fun j => ⟨K, hK, hslope j⟩) hLm hLb M hMm hMc hformula
    level (fun _ => 0) eta (AdjacentBias.gain eta level g) cost hc hjump hholding

/-- Finite adjacent initialization removes the initial-alignment restriction
without changing the actual long-run gain or losing expected-count finiteness. -/
theorem exists_attaining_calibrated
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s < u r) (initial : Fin (N + 1)) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    ∃ q : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le q =
        (AdjacentBias.gain eta level g : EReal) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → q.times n ω < ⊤ →
        (q.labels n ω).val = (q.labels (n - 1) ω).val + 1 ∨
        (q.labels (n - 1) ω).val = (q.labels n ω).val + 1) := by
  classical
  let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
  let hS := CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀
  let hband := fun r => (hb r).ordered
  let j := PolicyInitialization.alignedLabel u w hband x₀ initial
  have hj : FiniteChainHysteresis.ContinuationClosed u w j x₀ :=
    PolicyInitialization.alignedLabel_spec u w hband x₀ initial
  let p := alignedPolicy S hS u w j hsep hband hj
  obtain ⟨hcount, htend, hgain⟩ := aligned_gain_eq hBF hBm hBc hnull hF hx₀ hc hb hsep j hj
  let m := PolicyInitialization.stepCount initial j
  let v := PolicyInitialization.walk initial j
  have h0 : v 0 = initial := PolicyInitialization.walk_zero initial j
  have hm : v m = j := PolicyInitialization.walk_end initial j
  have hstep : ∀ n < m, v (n + 1) ≠ v n := PolicyInitialization.walk_changes initial j
  let q := PolicyInitialization.prepend p m v h0 hm hstep
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact fun T => (PolicyInitializationGain.prepend_count_integrable_iff p m v h0 hm hstep T).mpr
      (hcount T)
  · exact PolicyInitializationGain.average_prepend_tendsto S level (fun _ => 0) eta cost hc.le
      p m v h0 hm hstep htend
  · exact (PolicyInitializationGain.gain_prepend S level (fun _ => 0) eta cost hc.le
      p m v h0 hm hstep).trans hgain
  · have hp : ∀ᵐ ω ∂μ, ∀ n, p.times (n + 1) ω < ⊤ →
        (p.labels (n + 1) ω).val = (p.labels n ω).val + 1 ∨
          (p.labels n ω).val = (p.labels (n + 1) ω).val + 1 := by
      apply ae_of_all
      intro ω n hn
      have h := alignedPolicy_adjacent S hS j hsep hband hj ω (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h
      exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
    have hw : ∀ n < m, (v (n + 1)).val = (v n).val + 1 ∨
        (v n).val = (v (n + 1)).val + 1 := by
      intro n hn
      exact PolicyInitialization.walk_adjacent initial j hn
    have hq := PolicyInitializationGain.prepend_adjacent p m v h0 hm hstep hw hp
    filter_upwards [hq] with ω hω n hn hfinite
    have h := hω (n - 1) (by simpa only [Nat.sub_add_cancel hn] using hfinite)
    simpa only [Nat.sub_add_cancel hn] using h

/-- The actual small-cost canonical bands yield an admissible adjacent
policy attaining exactly the paper's increment sum from every prescribed
initial label. Its full expected finite-horizon count is finite. -/
theorem exists_attaining_adjacent
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    {δ : Fin N → ℝ} (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initial : Fin (N + 1)) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    ∃ q : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le q =
        (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → q.times n ω < ⊤ →
        (q.labels n ω).val = (q.labels (n - 1) ω).val + 1 ∨
        (q.labels (n - 1) ω).val = (q.labels n ω).val + 1) :=
  exists_attaining_calibrated hBF hBm hBc hnull hF hx₀ hc
    (hb.pairBand hF heta hc hnonneg hlevel) hb.strict_separation initial

end ItoPort.AdjacentPolicyControl
