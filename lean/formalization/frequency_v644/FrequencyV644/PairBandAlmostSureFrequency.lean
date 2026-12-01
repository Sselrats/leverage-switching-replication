import FrequencyV644.AlmostSureCountRate
import ItoPort.CIRTwoPointCycles
import ItoPort.HysteresisPolicy

/-! # Almost-sure switching frequency of the two-threshold CIR policy

At the successive returns to the lower threshold the actual count is exactly
`2 n + 1`. The strong law applies to the independent full-cycle lengths after
the first hit. The two initial phases have interlacing switch times.
-/

noncomputable section
namespace ItoPort.PairBandAlmostSureFrequency
open Switching MeasureTheory ProbabilityTheory Filter
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction

section Opposite

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

private theorem phase_flip (b : Bool) (n : ℕ) :
    HysteresisPolicy.phase (!b) n = HysteresisPolicy.phase b (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Bool.not ih

/-- The same path under opposite initial labels reaches its nth target no later
than the other trajectory reaches that target as its (n+1)st switch. -/
theorem times_interlace (u w : ℝ) (b : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) (n : ℕ) :
    HysteresisPolicy.times X u w (!b) n ω ≤ HysteresisPolicy.times X u w b (n + 1) ω := by
  induction n with
  | zero => exact HysteresisPolicy.times_mono u w b ω (show 0 ≤ 1 by decide)
  | succ n ih =>
    have he : HysteresisPolicy.target u w (!b) n = HysteresisPolicy.target u w b (n + 1) :=
      congrArg (fun z : Bool => if z then w else u) (phase_flip b n)
    cases ht : HysteresisPolicy.times X u w b (n + 1 + 1) ω with
    | top => exact le_top
    | coe t =>
      apply (ThresholdHittingPolicy.hitAfterStopping_le_iff isClosed_singleton hcont _ t ω).mpr
      refine ⟨t, ih.trans ?_, le_rfl, ?_⟩
      · rw [← ht]
        exact HysteresisPolicy.times_mono u w b ω (by omega)
      · change X t ω = _
        rw [he]
        exact HysteresisPolicy.state_at_switch u w b hcont ht

/-- Changing the initial label costs at most one switch, on each finite
horizon, including a possible switch at time zero. -/
theorem count_le_opposite_add_one {u w : ℝ} (huw : u < w) (b : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.count (HysteresisPolicy.times X u w b) T ω ≤
      SwitchingCount.count (HysteresisPolicy.times X u w (!b)) T ω + 1 := by
  let N (s : Bool) := SwitchingCount.count (HysteresisPolicy.times X u w s) T ω
  have hprefix (s : Bool) :
      SwitchingCount.indices (HysteresisPolicy.times X u w s) T ω = Set.Ioc 0 (N s) :=
    SwitchingCount.indices_eq_Ioc
      (fun i j hij => HysteresisPolicy.times_mono u w s ω (Nat.add_le_add_right hij 1))
      (HysteresisPolicy.noAccumulation huw s hcont ω) T
  change N b ≤ N (!b) + 1
  by_contra! hn
  have hlast : N (!b) + 2 ∈ SwitchingCount.indices (HysteresisPolicy.times X u w b) T ω := by
    rw [hprefix]
    exact ⟨by omega, by omega⟩
  have hnext : N (!b) + 1 ∈ SwitchingCount.indices (HysteresisPolicy.times X u w (!b)) T ω :=
    ⟨by omega, (times_interlace u w b hcont ω (N (!b) + 1)).trans hlast.2⟩
  rw [hprefix] at hnext
  exact (Nat.not_succ_le_self _) hnext.2

end Opposite

/-- Counts that differ by at most one have the same limiting frequency. -/
theorem count_frequency_of_interlacing {N M : ℝ≥0 → ℕ} {v : ℝ}
    (hN : Tendsto (fun T : ℝ≥0 => (N T : ℝ) / T) atTop (𝓝 v))
    (hNM : ∀ T, N T ≤ M T + 1) (hMN : ∀ T, M T ≤ N T + 1) :
    Tendsto (fun T : ℝ≥0 => (M T : ℝ) / T) atTop (𝓝 v) := by
  have he : Tendsto (fun T : ℝ≥0 => (1 : ℝ) / T) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id) :
        Tendsto (fun T : ℝ≥0 => (T : ℝ)⁻¹) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun T : ℝ≥0 => (N T : ℝ) / T - 1 / T) atTop (𝓝 v) from
      (sub_zero v) ▸ hN.sub he)
    (show Tendsto (fun T : ℝ≥0 => (N T : ℝ) / T + 1 / T) atTop (𝓝 v) from
      (add_zero v) ▸ hN.add he)
  · apply Eventually.of_forall
    intro T
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ T.coe_nonneg
    have h : (N T : ℝ) ≤ (M T : ℝ) + 1 := by exact_mod_cast hNM T
    linarith
  · apply Eventually.of_forall
    intro T
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ T.coe_nonneg
    exact_mod_cast hMN T

private theorem target_false_eq (u w : ℝ) :
    HysteresisPolicy.target u w false = CIRTwoPointCycles.target u w := by
  have hp (n : ℕ) : HysteresisPolicy.phase false n = decide (n % 2 = 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        simp [ih, Nat.add_mod, h]
  funext n
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [HysteresisPolicy.target, hp, CIRTwoPointCycles.target, h]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

section Actual

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The return-time slope includes the finite first passage from the initial state. -/
theorem return_div_tendsto {u w : ℝ} (hu : 0 < u) (huw : u < w) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (CIRTwoPointCycles.startTime (S).process u w n ω : ℝ) / n)
      atTop (𝓝 (CycleNumerator.duration F u w)) := by
  let f : CIRFeller.State →ᵇ ℝ := 0
  let Y := CIRTwoPointCycles.cycles hBF hcont hnull F x hF hx u w f
  let L (n : ℕ) (ω : Ω) := (Y (n + 1) ω).1
  have hi : iIndepFun Y μ :=
    CIRTwoPointCycles.cycles_iIndepFun hBF hcont hnull F x hF hx hu huw f
  have hl : Integrable (L 0) μ :=
    (CIRTwoPointCycles.cycles_integrable hBF hcont hnull F x hF hx hu huw f 1).fst
  have hind : Pairwise (fun i j => IndepFun (L i) (L j) μ) := by
    intro i j hij
    exact (hi.indepFun (show i + 1 ≠ j + 1 by omega)).comp measurable_fst measurable_fst
  have hid (i : ℕ) : IdentDistrib (L i) (L 0) μ μ :=
    (CIRTwoPointCycles.cycles_identDistrib hBF hcont hnull F x hF hx hu huw f i).comp measurable_fst
  have hinc (ω : Ω) (n : ℕ) : L n ω =
      (CIRTwoPointCycles.startTime (S).process u w (n + 1) ω : ℝ) -
        CIRTwoPointCycles.startTime (S).process u w n ω := by
    dsimp only [L, Y]
    rw [CIRTwoPointCycles.cycles_eq_marks]
    rfl
  have hm : (∫ ω, L 0 ω ∂μ) = CycleNumerator.duration F u w :=
    CIRTwoPointCycles.mean_length hBF hcont hnull F x hF hx hu huw f
  rw [← hm]
  exact AlmostSureCountRate.ae_tendsto_return_div hl hind hid (ae_of_all μ hinc)

/-- On the actual CIR, the count of either binary hysteresis phase has the
almost-sure frequency of two switches per mean up/down cycle. -/
theorem count_div_tendsto {u w : ℝ} (hu : 0 < u) (huw : u < w) (initialHigh : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ≥0 =>
      (SwitchingCount.count (HysteresisPolicy.times (S).process u w initialHigh) T ω : ℝ) / T)
      atTop (𝓝 (2 / CycleNumerator.duration F u w)) := by
  have he : HysteresisPolicy.times (S).process u w false =
      ThresholdHittingPolicy.times (S).process (CIRTwoPointCycles.target u w) := by
    rw [HysteresisPolicy.times, target_false_eq]
  filter_upwards [return_div_tendsto hBF hcont hnull F x hF hx hu huw,
    CIRRegenerativeTimes.times_all_finite hBF hcont hnull F x hF hx
      (CIRTwoPointCycles.target u w) (CIRTwoPointCycles.target_pos hu huw)] with ω hreturn hfin
  have hswitch (n : ℕ) :
      HysteresisPolicy.times (S).process u w false (2 * n + 1) ω =
        (CIRTwoPointCycles.startTime (S).process u w n ω : WithTop ℝ≥0) := by
    rw [he, CIRTwoPointCycles.startTime]
    cases ht : ThresholdHittingPolicy.times (S).process (CIRTwoPointCycles.target u w)
      (2 * n + 1) ω with
    | top => exact (hfin _ ht).elim
    | coe t => rfl
  have hcount (n : ℕ) : (SwitchingCount.count (HysteresisPolicy.times (S).process u w false)
      (CIRTwoPointCycles.startTime (S).process u w n ω) ω : ℝ) = 2 * n + 1 := by
    exact_mod_cast HysteresisPolicy.count_at_switch huw false (S).continuous (hswitch n)
  have hfalse := AlmostSureCountRate.tendsto_count_div
    (CycleNumerator.duration_pos hF hu huw) hreturn
    (SwitchingCount.count_monotone (HysteresisPolicy.noAccumulation huw false (S).continuous ω))
    hcount
  cases initialHigh with
  | false => exact hfalse
  | true =>
    exact count_frequency_of_interlacing hfalse
      (fun T => count_le_opposite_add_one huw false (S).continuous T ω)
      (fun T => count_le_opposite_add_one huw true (S).continuous T ω)

end Actual

/-- The original and repaired continuous Brownian constructions have the same CIR
paths on one full-measure event, by their common Lamperti path representation. -/
theorem constructed_process_ae_eq (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    ∀ᵐ ω ∂μ, ∀ t,
      (CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx).process t ω =
      (ActualCIRControl.solution hBF (ae_of_all μ hBc) hnull F x hF hx).process t ω := by
  have hcont := ae_of_all μ hBc
  have hR := ActualCIRControl.driver_filtered hBF hcont hnull
  filter_upwards [CIRLampertiFunctional.constructed_pathMap hBF.toIsPreBrownianReal
    hBm hBc F x hF hx, CIRLampertiFunctional.constructed_pathMap hR.toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous F x hF hx,
    ActualCIRControl.driver_ae_eq hBF hcont] with ω hB hD heq t
  exact (hB t).trans ((congrArg (fun w => CIRLampertiFunctional.pathMap F x hF hx w t)
    (funext heq).symm).trans (hD t).symm)

/-- Whole-path equality preserves the actual binary count at every horizon. -/
theorem count_eq_of_path_eq {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (heq : ∀ t, X t ω = Y t ω)
    (u w : ℝ) (initialHigh : Bool) (T : ℝ≥0) :
    SwitchingCount.count (HysteresisPolicy.times X u w initialHigh) T ω =
    SwitchingCount.count (HysteresisPolicy.times Y u w initialHigh) T ω := by
  have ht (n : ℕ) : HysteresisPolicy.times X u w initialHigh n ω =
      HysteresisPolicy.times Y u w initialHigh n ω :=
    ThresholdCycleShift.timesFrom_congr heq _ (S := fun _ => 0) (T := fun _ => 0) rfl n
  unfold SwitchingCount.count
  apply congrArg Set.ncard
  ext n
  simp only [SwitchingCount.indices, Set.mem_ofPred_eq, ht]

/-- The same almost sure frequency on an already everywhere-continuous input driver. -/
theorem constructed_count_div_tendsto (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {u w : ℝ} (hu : 0 < u) (huw : u < w) (initialHigh : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ≥0 => (SwitchingCount.count (HysteresisPolicy.times
      (CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx).process
      u w initialHigh) T ω : ℝ) / T) atTop (𝓝 (2 / Switching.CycleNumerator.duration F u w)) := by
  filter_upwards [count_div_tendsto hBF (ae_of_all μ hBc) hnull F x hF hx hu huw initialHigh,
    constructed_process_ae_eq hBF hBm hBc hnull F x hF hx] with ω hω heq
  simpa only [count_eq_of_path_eq heq u w initialHigh] using hω

end ItoPort.PairBandAlmostSureFrequency
