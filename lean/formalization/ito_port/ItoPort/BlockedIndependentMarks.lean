import ItoPort.PairedIndependentMarks

/-! Consecutive finite blocks of a jointly independent marked sequence.

The entry mark is retained. Every later block contains exactly `m` successive
legs. Joint independence and a periodic marginal law imply iid full blocks;
components within each original mark need not be independent.
-/
noncomputable section
namespace ItoPort.BlockedIndependentMarks
open MeasureTheory ProbabilityTheory Set

variable {Ω E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]

def block (m : ℕ) (X : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => X 0
  | n+1 => fun ω => ∑ i : Fin m, X (m*n+i.val+1) ω

private def support (m : ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | n+1 => Icc (m*n+1) (m*(n+1))

private theorem comap_block_le (m : ℕ) (X : ℕ → Ω → E) (n : ℕ)
    (s : MeasurableSpace Ω)
    (h : ∀ k ∈ support m n, MeasurableSpace.comap (X k) inferInstance ≤ s) :
    MeasurableSpace.comap (block m X n) inferInstance ≤ s := by
  cases n with
  | zero => exact h 0 (by simp [support])
  | succ n =>
    apply Measurable.comap_le
    apply Finset.measurable_sum
    intro i _
    apply Measurable.of_comap_le
    apply h
    simp only [support, mem_Icc, Nat.mul_add, Nat.mul_one]
    have hi := i.isLt
    constructor <;> omega

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem block_measurable (m : ℕ) {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (block m X n) :=
  Measurable.of_comap_le (comap_block_le m X n mΩ fun k _ => (hX k).comap_le)

theorem block_iIndepFun [IsProbabilityMeasure μ] (m : ℕ) {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) :
    iIndepFun (block m X) μ := by
  have hmi := (iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).1 hi
  apply (iIndepFun_iff_iIndep (fun _ => inferInstance) (block m X) μ).2
  apply FilteredBrownianFuture.iIndep_of_indep_past
  intro n
  cases n with
  | zero => simpa using (indep_bot_right
      (MeasurableSpace.comap (block m X 0) inferInstance) (μ := μ))
  | succ n =>
    have hdis : Disjoint (support m (n+1)) (Iio (m*n+1)) := by
      rw [disjoint_left]
      intro k hk hk'
      simp only [support, mem_Icc] at hk
      exact not_lt_of_ge hk.1 hk'
    have hI := indep_iSup_of_disjoint (fun k => (hX k).comap_le) hmi hdis
    have hc : MeasurableSpace.comap (block m X (n+1)) inferInstance ≤
        ⨆ k ∈ support m (n+1), MeasurableSpace.comap (X k) inferInstance :=
      comap_block_le m X (n+1) _ fun k hk =>
        le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    have hp : (⨆ j < n+1, MeasurableSpace.comap (block m X j) inferInstance) ≤
        ⨆ k ∈ Iio (m*n+1), MeasurableSpace.comap (X k) inferInstance := by
      refine iSup_le fun j => iSup_le fun hj => comap_block_le m X j _ fun k hk => ?_
      have hk' : k ∈ Iio (m*n+1) := by
        cases j with
        | zero =>
          have he : k = 0 := hk
          rw [he]
          exact Nat.zero_lt_succ _
        | succ j =>
          have hk2 : k ≤ m*(j+1) := hk.2
          have hj' : j+1 ≤ n := by omega
          exact lt_of_le_of_lt (hk2.trans (Nat.mul_le_mul_left m hj')) (Nat.lt_succ_self _)
      exact le_iSup_of_le k (le_iSup_of_le hk' le_rfl)
    apply (Indep_iff _ _ μ).2
    intro s t hs ht
    exact (Indep_iff _ _ μ).1 hI s t (hc _ hs) (hp _ ht)

theorem block_identDistrib [IsProbabilityMeasure μ] (m : ℕ) {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hperiod : ∀ n (i : Fin m), IdentDistrib (X (m*n+i.val+1)) (X (i.val+1)) μ μ)
    (n : ℕ) : IdentDistrib (block m X (n+1)) (block m X 1) μ μ := by
  have hinj (n : ℕ) : Function.Injective (fun i : Fin m => m*n+i.val+1) := by
    intro i j he
    apply Fin.ext
    dsimp only at he
    omega
  have hvec : IdentDistrib
      (fun ω (i : Fin m) => X (m*n+i.val+1) ω)
      (fun ω (i : Fin m) => X (i.val+1) ω) μ μ := by
    refine ⟨(Measurable.of_eval fun _ => hX _).aemeasurable,
      (Measurable.of_eval fun _ => hX _).aemeasurable, ?_⟩
    have hn := (hi.precomp (hinj n)).map_fun_eq_pi_map (fun i => (hX _).aemeasurable)
    have hzero := (hi.precomp (hinj 0)).map_fun_eq_pi_map (fun i => (hX _).aemeasurable)
    simp only [mul_zero, zero_add] at hzero
    rw [hn, hzero]
    congr 1
    funext i
    exact (hperiod n i).map_eq
  have hs : Measurable (fun v : Fin m → E => ∑ i, v i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  simpa only [block, mul_zero, zero_add, Function.comp_def] using hvec.comp hs

end ItoPort.BlockedIndependentMarks
