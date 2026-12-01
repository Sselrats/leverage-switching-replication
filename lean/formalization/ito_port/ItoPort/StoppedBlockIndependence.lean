import ItoPort.FilteredBrownianFuture

/-!
# Entire future marked blocks independent of a stopped past

An increasing sequence of past sigma-algebras contains each completed mark;
each new mark is independent of the past before it. The full future family,
and hence every finite block, is independent of the original whole past.
This is stronger than independence only from one chosen entry mark.
-/

noncomputable section
namespace ItoPort.StoppedBlockIndependence
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → E}

/-- Sequential actual independence implies independence of the entire future
mark sigma-algebra from all information available at the initial past. -/
theorem indep_future (hA : ∀ n, A n ≤ mΩ) (hmono : Monotone A)
    (hm : ∀ n, Measurable[A (n + 1)] (X n))
    (hi : ∀ n, Indep (A n) (MeasurableSpace.comap (X n) inferInstance) μ) :
    Indep (A 0) (⨆ n, MeasurableSpace.comap (X n) inferInstance) μ := by
  let S : ℕ → MeasurableSpace Ω
    | 0 => A 0
    | n + 1 => MeasurableSpace.comap (X n) inferInstance
  have hS : ∀ n, S n ≤ mΩ := by
    intro n
    cases n with
    | zero => exact hA 0
    | succ n => exact (hm n).comap_le.trans (hA (n + 1))
  have hI : iIndep S μ := by
    apply FilteredBrownianFuture.iIndep_of_indep_past
    intro n
    cases n with
    | zero => simpa using (indep_bot_right (S 0) (μ := μ))
    | succ n =>
      have hp : (⨆ j < n + 1, S j) ≤ A n := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        cases j with
        | zero => exact hmono (Nat.zero_le n)
        | succ j => exact (hm j).comap_le.trans (hmono (by omega))
      apply (Indep_iff _ _ μ).2
      intro s t hs ht
      exact (Indep_iff _ _ μ).1 (hi n).symm s t hs (hp _ ht)
  have hd : Disjoint ({0} : Set ℕ) (Ioi 0) := by
    rw [disjoint_left]
    intro k hk hk'
    have he : k = 0 := hk
    exact (not_lt_of_ge (he.le)) hk'
  have hJ := indep_iSup_of_disjoint hS hI hd
  have hleft : A 0 ≤ ⨆ k ∈ ({0} : Set ℕ), S k :=
    le_iSup_of_le 0 (le_iSup_of_le (mem_singleton 0) le_rfl)
  have hright : (⨆ n, MeasurableSpace.comap (X n) inferInstance) ≤
      ⨆ k ∈ Ioi (0 : ℕ), S k := by
    refine iSup_le fun n => ?_
    exact le_iSup_of_le (n + 1) (le_iSup_of_le (Nat.zero_lt_succ n) le_rfl)
  apply (Indep_iff _ _ μ).2
  intro s t hs ht
  exact (Indep_iff _ _ μ).1 hJ s t (hleft _ hs) (hright _ ht)

/-- Every measurable function of the whole future is independent of every
measurable observable of the original past. -/
theorem indepFun_future {D G : Type*} [MeasurableSpace D] [MeasurableSpace G]
    (hA : ∀ n, A n ≤ mΩ) (hmono : Monotone A)
    (hm : ∀ n, Measurable[A (n + 1)] (X n))
    (hi : ∀ n, Indep (A n) (MeasurableSpace.comap (X n) inferInstance) μ)
    {Z : Ω → D} (hZ : Measurable[A 0] Z)
    {Y : Ω → G} (hY : Measurable[⨆ n, MeasurableSpace.comap (X n) inferInstance] Y) :
    IndepFun Z Y μ := by
  apply (indepFun_iff_measure_inter_preimage_eq_mul).2
  intro s t hs ht
  exact (Indep_iff _ _ μ).1 (indep_future hA hmono hm hi)
    (Z ⁻¹' s) (Y ⁻¹' t) (hZ hs) (hY ht)

/-- A finite sum of the actual future marks is independent of the full
initial past, not merely of a previously specified entry random variable. -/
theorem indep_sum [AddCommMonoid E] [MeasurableAdd₂ E]
    (hA : ∀ n, A n ≤ mΩ) (hmono : Monotone A)
    (hm : ∀ n, Measurable[A (n + 1)] (X n))
    (hi : ∀ n, Indep (A n) (MeasurableSpace.comap (X n) inferInstance) μ) (m : ℕ) :
    Indep (A 0) (MeasurableSpace.comap (fun ω => ∑ i : Fin m, X i.val ω) inferInstance) μ := by
  have hs : Measurable[⨆ n, MeasurableSpace.comap (X n) inferInstance]
      (fun ω => ∑ i : Fin m, X i.val ω) :=
    Finset.measurable_sum _ fun i _ => Measurable.of_comap_le
      (le_iSup (fun n => MeasurableSpace.comap (X n) inferInstance) i.val)
  apply (Indep_iff _ _ μ).2
  intro s t hs' ht
  exact (Indep_iff _ _ μ).1 (indep_future hA hmono hm hi) s t hs' (hs.comap_le _ ht)

end ItoPort.StoppedBlockIndependence
