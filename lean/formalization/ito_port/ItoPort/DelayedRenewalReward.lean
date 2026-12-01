import ItoPort.RenewalMarkedSum

/-!
# Deterministic-horizon expected marked renewal rewards

The analytic intermediate results here expose the expected-count input.
The renewal specialization supplies that input from actual independent
cycle lengths. The unfinished-cycle estimate is derived by truncating the
variation mark, and never by exchanging an almost-sure reward limit with
expectation.
-/

noncomputable section
namespace ItoPort.DelayedRenewalReward
open MeasureTheory ProbabilityTheory Set Filter RenewalMarkedSum
open scoped Topology BigOperators ENNReal

def tail (K v : ℝ) : ℝ := if K < v then v else 0

theorem tail_measurable (K : ℝ) : Measurable (tail K) :=
  measurable_id.indicator measurableSet_Ioi

theorem tail_nonneg {K v : ℝ} (hK : 0 ≤ K) : 0 ≤ tail K v := by
  by_cases h : K < v
  · simp only [tail, ite_eq_left h]
    exact hK.trans h.le
  · simp [tail, h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tail_integrable {V : Ω → ℝ} (hVmeas : Measurable V)
    (hV : Integrable V μ) (K : ℝ) : Integrable (fun ω => tail K (V ω)) μ :=
  hV.indicator (hVmeas measurableSet_Ioi)

/-- Integrability of the variation mark makes its expected large-mark
tail vanish, by dominated convergence. -/
theorem integral_tail_tendsto {V : Ω → ℝ} (hVmeas : Measurable V)
    (hV : Integrable V μ) :
    Tendsto (fun k : ℕ => ∫ ω, tail (k : ℝ) (V ω) ∂μ) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
    (fun ω => ‖V ω‖)
    (fun k => ((tail_measurable (k : ℝ)).comp hVmeas).aestronglyMeasurable)
    hV.norm
    (fun k => ae_of_all _ fun ω => by
      by_cases h : (k : ℝ) < V ω <;> simp [tail, h])
    (ae_of_all _ fun ω => by
      have hev : ∀ᶠ k : ℕ in atTop, tail (k : ℝ) (V ω) = 0 := by
        filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ))
          atTop atTop).eventually (eventually_ge_atTop (V ω))] with k hk
        simp [tail, not_lt_of_ge hk]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
        (hev.mono fun _ h => h.symm))
  simpa only [integral_zero, Function.comp_def] using hh

def startedSum (S Y : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  ∑' n, started (S n) (Y n) T ω

omit [MeasurableSpace Ω] in
/-- A finite entry contribution and at most one unfinished mark imply
the usual truncation bound. No expectation or limit is a premise. -/
theorem remainder_truncation_bound (S V : ℕ → Ω → ℝ) (T K W e : ℝ) (ω : Ω)
    (hK : 0 ≤ K)
    (hs : Summable fun n => started (S n) (fun ω => tail K (V n ω)) T ω)
    (hrem : |e| ≤ W ∨ ∃ n, S n ω ≤ T ∧ |e| ≤ W + 2 * V n ω) :
    |e| ≤ W + 2 * K + 2 * startedSum S (fun n ω => tail K (V n ω)) T ω := by
  have hnonneg n : 0 ≤ started (S n) (fun ω => tail K (V n ω)) T ω := by
    by_cases h : S n ω ≤ T
    · simpa only [started, ite_eq_left h] using tail_nonneg (v := V n ω) hK
    · simp [started, h]
  have htotal : 0 ≤ startedSum S (fun n ω => tail K (V n ω)) T ω := tsum_nonneg hnonneg
  rcases hrem with hrem | ⟨n, hn, hrem⟩
  · linarith
  · by_cases hv : V n ω ≤ K
    · linarith
    · have hnle := hs.le_tsum n (fun m _ => hnonneg m)
      simp only [started, ite_eq_left hn, tail, ite_eq_left (lt_of_not_ge hv)] at hnle
      change V n ω ≤ startedSum S (fun n ω => tail K (V n ω)) T ω at hnle
      linarith

section ExpectedError
variable [IsProbabilityMeasure μ]
  {S Y V : ℕ → Ω → ℝ} {N W : Ω → ℝ} {T : ℝ}
  (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
  (hYind : ∀ n, IndepFun (S n) (Y n) μ)
  (hYid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
  (hVmeas : ∀ n, Measurable (V n)) (hV : Integrable (V 0) μ)
  (hVind : ∀ n, IndepFun (S n) (V n) μ)
  (hVid : ∀ n, IdentDistrib (V n) (V 0) μ μ)
  (hN : Integrable N μ)
  (hcount : ∀ᵐ ω ∂μ, HasSum (fun n => startWeight (S n) T ω) (N ω))
  (hW : Integrable W μ)

include hS hY hYind hYid hVmeas hV hVind hVid hN hcount hW

/-- Genuine finite-horizon integrability and the explicit expected
unfinished-cycle bound. The same start-count appears in both Wald factors. -/
theorem expected_error_bound {R : Ω → ℝ} (hRmeas : AEStronglyMeasurable R μ)
    (hrem : ∀ᵐ ω ∂μ, |R ω - startedSum S Y T ω| ≤ W ω ∨
      ∃ n, S n ω ≤ T ∧ |R ω - startedSum S Y T ω| ≤ W ω + 2 * V n ω)
    (K : ℝ) (hK : 0 ≤ K) :
    Integrable R μ ∧
      |(∫ ω, R ω ∂μ) - (∫ ω, Y 0 ω ∂μ) * ∫ ω, N ω ∂μ| ≤
        (∫ ω, W ω ∂μ) + 2 * K +
          2 * (∫ ω, tail K (V 0 ω) ∂μ) * ∫ ω, N ω ∂μ := by
  have hy := iid_integral_started_sum hS hY hYind hYid T hN hcount
  have htv := tail_integrable (hVmeas 0) hV K
  have hti n : IndepFun (S n) (fun ω => tail K (V n ω)) μ :=
    (hVind n).comp measurable_id (tail_measurable K)
  have htd n : IdentDistrib (fun ω => tail K (V n ω)) (fun ω => tail K (V 0 ω)) μ μ :=
    (hVid n).comp (tail_measurable K)
  have ht := iid_integral_started_sum hS htv hti htd T hN hcount
  have hts := iid_summable_started_sum hS htv hti htd T hN hcount
  have hb : ∀ᵐ ω ∂μ, |R ω - startedSum S Y T ω| ≤
      W ω + 2 * K + 2 * startedSum S (fun n ω => tail K (V n ω)) T ω := by
    filter_upwards [hts, hrem] with ω hs hr
    exact remainder_truncation_bound S V T K (W ω) (R ω - startedSum S Y T ω) ω hK hs hr
  have hib : Integrable (fun ω => W ω + 2 * K +
      2 * startedSum S (fun n ω => tail K (V n ω)) T ω) μ :=
    (hW.add (integrable_const (2 * K))).add (ht.1.const_mul 2)
  have hidiff : Integrable (fun ω => R ω - startedSum S Y T ω) μ :=
    hib.mono' (hRmeas.sub hy.1.aestronglyMeasurable) hb
  have hiR : Integrable R μ := (hidiff.add hy.1).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  refine ⟨hiR, ?_⟩
  calc
    |(∫ ω, R ω ∂μ) - (∫ ω, Y 0 ω ∂μ) * ∫ ω, N ω ∂μ| =
        |∫ ω, R ω - startedSum S Y T ω ∂μ| := by
      simp only [startedSum]
      rw [integral_sub hiR hy.1, hy.2]
    _ ≤ ∫ ω, |R ω - startedSum S Y T ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω => R ω - startedSum S Y T ω) (μ := μ)
    _ ≤ ∫ ω, W ω + 2 * K + 2 * startedSum S (fun n ω => tail K (V n ω)) T ω ∂μ :=
      integral_mono_ae hidiff.norm hib hb
    _ = (∫ ω, W ω ∂μ) + 2 * K +
        2 * (∫ ω, tail K (V 0 ω) ∂μ) * ∫ ω, N ω ∂μ := by
      simp only [startedSum]
      rw [integral_add (f := fun ω => W ω + 2 * K)
          (g := fun ω => 2 * ∑' n, started (S n) (fun ω => tail K (V n ω)) T ω)
          (hW.add (integrable_const (2 * K))) (ht.1.const_mul 2),
        integral_add (f := W) (g := fun _ => 2 * K) hW (integrable_const (2 * K))]
      simp_rw [integral_const_mul]
      rw [ht.2]
      simp only [integral_const, probReal_univ, one_smul]
      ring

end ExpectedError

private theorem tendsto_zero_of_vanishing_upper_bounds
    (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (l : ℕ → ℝ)
    (hf : ∀ T, 0 ≤ f T) (hb : ∀ k, ∀ᶠ T in atTop, f T ≤ b k T)
    (hbl : ∀ k, Tendsto (b k) atTop (𝓝 (l k))) (hl : Tendsto l atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun T => hc.trans_le (hf T)
  · intro c hc
    obtain ⟨k, hk⟩ := (hl.eventually (gt_mem_nhds hc)).exists
    filter_upwards [hb k, (hbl k).eventually (gt_mem_nhds hk)] with T hT hTc
    exact hT.trans_lt hTc

/-- Analytic intermediate theorem: an actual expected start-count limit,
independent marks, and a single unfinished-cycle variation bound imply
the deterministic-horizon expected reward limit. The concrete iid renewal
specialization discharges the displayed count-limit premise. -/
theorem expected_reward_tendsto_of_count [IsProbabilityMeasure μ]
    {S Y V : ℕ → Ω → ℝ} {N R : ℝ → Ω → ℝ} {W : Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hY : Integrable (Y 0) μ)
    (hYind : ∀ n, IndepFun (S n) (Y n) μ)
    (hYid : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hVmeas : ∀ n, Measurable (V n)) (hV : Integrable (V 0) μ)
    (hVind : ∀ n, IndepFun (S n) (V n) μ)
    (hVid : ∀ n, IdentDistrib (V n) (V 0) μ μ)
    (hN : ∀ T, 0 ≤ T → Integrable (N T) μ)
    (hcount : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ,
      HasSum (fun n => startWeight (S n) T ω) (N T ω))
    (hW : Integrable W μ) (hRmeas : ∀ T, 0 ≤ T → AEStronglyMeasurable (R T) μ)
    (hrem : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ,
      |R T ω - startedSum S Y T ω| ≤ W ω ∨
        ∃ n, S n ω ≤ T ∧ |R T ω - startedSum S Y T ω| ≤ W ω + 2 * V n ω)
    {m : ℝ} (hlim : Tendsto (fun T : ℝ => (∫ ω, N T ω ∂μ) / T) atTop (𝓝 m)) :
    (∀ T, 0 ≤ T → Integrable (R T) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, R T ω ∂μ) / T) atTop
        (𝓝 ((∫ ω, Y 0 ω ∂μ) * m)) := by
  have hest T hT K hK := expected_error_bound hS hY hYind hYid hVmeas hV hVind hVid
    (hN T hT) (hcount T hT) hW (hRmeas T hT) (hrem T hT) K hK
  refine ⟨fun T hT => (hest T hT 0 le_rfl).1, ?_⟩
  let E : ℝ → ℝ := fun T => ((∫ ω, R T ω ∂μ) -
    (∫ ω, Y 0 ω ∂μ) * ∫ ω, N T ω ∂μ) / T
  let b : ℕ → ℝ → ℝ := fun k T => ((∫ ω, W ω ∂μ) + 2 * (k : ℝ)) / T +
    (2 * ∫ ω, tail (k : ℝ) (V 0 ω) ∂μ) * ((∫ ω, N T ω ∂μ) / T)
  let l : ℕ → ℝ := fun k => (2 * ∫ ω, tail (k : ℝ) (V 0 ω) ∂μ) * m
  have hb k : ∀ᶠ T : ℝ in atTop, |E T| ≤ b k T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hh := (hest T hT.le (k : ℝ) (Nat.cast_nonneg k)).2
    calc
      |E T| = |(∫ ω, R T ω ∂μ) - (∫ ω, Y 0 ω ∂μ) * ∫ ω, N T ω ∂μ| / T := by
        simp only [E, abs_div, abs_of_pos hT]
      _ ≤ ((∫ ω, W ω ∂μ) + 2 * (k : ℝ) +
          2 * (∫ ω, tail (k : ℝ) (V 0 ω) ∂μ) * ∫ ω, N T ω ∂μ) / T :=
        div_le_div_of_nonneg_right hh hT.le
      _ = b k T := by dsimp [b]; ring
  have hbl k : Tendsto (b k) atTop (𝓝 (l k)) := by
    simpa only [b, l, zero_add, id_eq] using
      ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop
        ((∫ ω, W ω ∂μ) + 2 * (k : ℝ))).add
        (hlim.const_mul (2 * ∫ ω, tail (k : ℝ) (V 0 ω) ∂μ))
  have hl : Tendsto l atTop (𝓝 0) := by
    simpa only [l, mul_zero, zero_mul] using
      ((integral_tail_tendsto (hVmeas 0) hV).const_mul 2).mul_const m
  have heabs := tendsto_zero_of_vanishing_upper_bounds (fun T => |E T|) b l
    (fun T => abs_nonneg _) hb hbl hl
  have he : Tendsto E atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using heabs)
  have hh := he.add (hlim.const_mul (∫ ω, Y 0 ω ∂μ))
  simp only [zero_add] at hh
  convert hh using 1
  funext T
  dsimp [E]
  ring

end ItoPort.DelayedRenewalReward
