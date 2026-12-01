import ItoPort.FilteredBrownianFuture
import Mathlib.Probability.IdentDistrib

/-!
# Pairing independent excursion marks into cycles

The entry mark is retained and successive pairs of later marks are added.
Disjoint blocks of the original jointly independent family remain jointly
independent. Identical odd-leg laws and identical even-leg laws give an iid
cycle law; the entry law need not agree with either leg law.
-/

noncomputable section
namespace ItoPort.PairedIndependentMarks
open MeasureTheory ProbabilityTheory Set

variable {Ω E : Type*} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]

def block (X : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => X 0
  | n + 1 => fun ω => X (2 * n + 1) ω + X (2 * n + 2) ω

private def support : ℕ → Set ℕ
  | 0 => {0}
  | n + 1 => {2 * n + 1, 2 * n + 2}

private theorem comap_block_le (X : ℕ → Ω → E) (n : ℕ) (m : MeasurableSpace Ω)
    (h : ∀ k ∈ support n, MeasurableSpace.comap (X k) inferInstance ≤ m) :
    MeasurableSpace.comap (block X n) inferInstance ≤ m := by
  have hm (k : ℕ) (hk : k ∈ support n) : Measurable[m] (X k) :=
    Measurable.of_comap_le (h k hk)
  cases n with
  | zero => exact h 0 (by simp [support])
  | succ n =>
    exact ((hm (2 * n + 1) (by simp [support])).add
      (hm (2 * n + 2) (by simp [support]))).comap_le

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem block_measurable {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (block X n) :=
  Measurable.of_comap_le (comap_block_le X n mΩ fun k _ => (hX k).comap_le)

/-- Joint independence of every cycle and the retained entry mark. This uses
full original joint independence, not only pairwise independence. -/
theorem block_iIndepFun [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) :
    iIndepFun (block X) μ := by
  have hmi := (iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).1 hi
  apply (iIndepFun_iff_iIndep (fun _ => inferInstance) (block X) μ).2
  apply FilteredBrownianFuture.iIndep_of_indep_past
  intro n
  cases n with
  | zero => simpa using (indep_bot_right
      (MeasurableSpace.comap (block X 0) inferInstance) (μ := μ))
  | succ n =>
    have hdis : Disjoint (support (n + 1)) (Iio (2 * n + 1)) := by
      rw [disjoint_left]
      intro k hk hk'
      simp only [support, mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp only [mem_Iio] at hk' <;> omega
    have hI := indep_iSup_of_disjoint (fun k => (hX k).comap_le) hmi hdis
    have hcurrent : MeasurableSpace.comap (block X (n + 1)) inferInstance ≤
        ⨆ k ∈ support (n + 1), MeasurableSpace.comap (X k) inferInstance :=
      comap_block_le X (n + 1) _ fun k hk =>
        le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    have hpast : (⨆ j < n + 1, MeasurableSpace.comap (block X j) inferInstance) ≤
        ⨆ k ∈ Iio (2 * n + 1), MeasurableSpace.comap (X k) inferInstance := by
      refine iSup_le fun j => iSup_le fun hj => comap_block_le X j _ fun k hk => ?_
      have hk' : k ∈ Iio (2 * n + 1) := by
        cases j with
        | zero => simpa only [support, mem_singleton_iff] using hk ▸ (show 0 < 2 * n + 1 by omega)
        | succ j =>
          simp only [support, mem_insert_iff, mem_singleton_iff] at hk
          rcases hk with rfl | rfl <;> simp only [mem_Iio] <;> omega
      exact le_iSup_of_le k (le_iSup_of_le hk' le_rfl)
    apply (Indep_iff _ _ μ).2
    intro s t hs ht
    exact (Indep_iff _ _ μ).1 hI s t (hcurrent _ hs) (hpast _ ht)

/-- The joint law of the two legs is the product of their proved marginal
laws; applying addition gives equality of full-cycle mark laws. -/
theorem block_identDistrib [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hodd : ∀ n, IdentDistrib (X (2 * n + 1)) (X 1) μ μ)
    (heven : ∀ n, IdentDistrib (X (2 * n + 2)) (X 2) μ μ) (n : ℕ) :
    IdentDistrib (block X (n + 1)) (block X 1) μ μ := by
  have hpair : IdentDistrib
      (fun ω => (X (2 * n + 1) ω, X (2 * n + 2) ω))
      (fun ω => (X 1 ω, X 2 ω)) μ μ := by
    refine ⟨((hX _).prodMk (hX _)).aemeasurable,
      ((hX 1).prodMk (hX 2)).aemeasurable, ?_⟩
    rw [(hi.indepFun (show 2 * n + 1 ≠ 2 * n + 2 by omega)).map_prod_eq_prod_map_map
        (hX _).aemeasurable (hX _).aemeasurable,
      (hi.indepFun (show (1 : ℕ) ≠ 2 by omega)).map_prod_eq_prod_map_map
        (hX 1).aemeasurable (hX 2).aemeasurable,
      (hodd n).map_eq, (heven n).map_eq]
  exact hpair.comp (measurable_fst.add measurable_snd)

end ItoPort.PairedIndependentMarks
