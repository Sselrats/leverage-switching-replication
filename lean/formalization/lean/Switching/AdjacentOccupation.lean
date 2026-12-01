import Switching.PairBandValue
import Switching.OccupationRestriction

/-!
# Actual occupation measures for separated adjacent bands

Nested high-label probabilities of the explicit pair bands define nonnegative
occupation densities for a finite menu. Switching measures are sums of the
actual pair atoms embedded only on adjacent edges. This construction concerns
the original compact-balanced measure problem; it asserts no stochastic
realization and no all-jump upper bound.
-/

noncomputable section
namespace Switching.AdjacentOccupation
open MeasureTheory Set Filter
open scoped BigOperators

variable {N : ℕ}

def probability (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) (x : ℝ) : ℝ :=
  PairBandOccupation.pHigh F (u r) (w r) x

def density (F : ℝ) (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : ℝ :=
  (if k = 0 then 1 else 0) +
    OccupationRestriction.zeroExtend (Fin.succEmb N) (fun r => probability F u w r x) k -
    OccupationRestriction.zeroExtend Fin.castSuccEmb (fun r => probability F u w r x) k

def occupation (F : ℝ) (u w : Fin N → ℝ) (k : Fin (N + 1)) : Measure ℝ :=
  (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (density F u w k x))

def pairInclusion (r : Fin N) : Fin 2 ↪ Fin (N + 1) where
  toFun := Fin.cases r.castSucc (fun _ => r.succ)
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have hv := congrArg Fin.val hab
      change r.val = r.val + 1 at hv
      omega
    · have hv := congrArg Fin.val hab
      change r.val + 1 = r.val at hv
      omega
    · rfl

@[simp] theorem pairInclusion_zero (r : Fin N) : pairInclusion r 0 = r.castSucc := rfl
@[simp] theorem pairInclusion_one (r : Fin N) : pairInclusion r 1 = r.succ := rfl

def pairOccupation (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) : Fin (N + 1) → Measure ℝ :=
  OccupationRestriction.extendOccupation (pairInclusion r) (PairBandOccupation.occupation F (u r) (w r))

def pairSwitching (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) :
    OccupationGap.Edge (Fin (N + 1)) → Measure ℝ :=
  OccupationRestriction.extendSwitching (pairInclusion r) (PairBandOccupation.switching F (u r) (w r))

def switching (F : ℝ) (u w : Fin N → ℝ) (e : OccupationGap.Edge (Fin (N + 1))) : Measure ℝ :=
  ∑ r, pairSwitching F u w r e

theorem probability_mem_Icc {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) (r : Fin N) (x : ℝ) :
    probability F u w r x ∈ Icc (0 : ℝ) 1 :=
  PairBandOccupation.pHigh_mem_Icc hF (hu r) (huw r) x

/-- Band separation gives the nesting needed for nonnegative densities. -/
theorem probability_antitone {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (x : ℝ) : Antitone (fun r => probability F u w r x) := by
  intro r s hrs
  change probability F u w s x ≤ probability F u w r x
  rcases hrs.eq_or_lt with rfl | hrs
  · exact le_rfl
  by_cases hx : x ≤ u r
  · rw [show probability F u w r x = 1 from PairBandOccupation.pHigh_of_le hF (hu r) (huw r) hx]
    exact (probability_mem_Icc hF u w hu huw s x).2
  · rw [show probability F u w s x = 0 from
      PairBandOccupation.pHigh_of_ge ((hsep r s hrs).trans (le_of_not_ge hx))]
    exact (probability_mem_Icc hF u w hu huw r x).1

theorem density_nonneg {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) (x : ℝ) :
    0 ≤ density F u w k x := by
  let p := fun r => probability F u w r x
  have hs : 0 ≤ OccupationRestriction.zeroExtend (Fin.succEmb N) p k := by
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact (probability_mem_Icc hF u w hu huw r x).1
    · exact le_rfl
  by_cases hk : k = 0
  · have hsource : OccupationRestriction.zeroExtend Fin.castSuccEmb p k ≤ 1 := by
      by_cases hmem : k ∈ range (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
      · obtain ⟨r, rfl⟩ := hmem
        rw [OccupationRestriction.zeroExtend_apply]
        exact (probability_mem_Icc hF u w hu huw r x).2
      · rw [OccupationRestriction.zeroExtend_eq_zero _ _ hmem]
        norm_num
    unfold density
    rw [ite_eq_left hk]
    change 0 ≤ 1 + OccupationRestriction.zeroExtend (Fin.succEmb N) p k -
      OccupationRestriction.zeroExtend Fin.castSuccEmb p k
    linarith
  · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    unfold density
    rw [ite_eq_right (Fin.succ_ne_zero r)]
    change 0 ≤ 0 + OccupationRestriction.zeroExtend (Fin.succEmb N) p ((Fin.succEmb N) r) - _
    rw [OccupationRestriction.zeroExtend_apply, zero_add]
    by_cases hmem : r.succ ∈ range (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
    · obtain ⟨s, hs⟩ := hmem
      rw [← hs, OccupationRestriction.zeroExtend_apply]
      have hrs : r ≤ s := by have hv := congrArg Fin.val hs; simp at hv; omega
      exact sub_nonneg.mpr (probability_antitone hF u w hu huw hsep x hrs)
    · rw [OccupationRestriction.zeroExtend_eq_zero _ _ hmem, sub_zero]
      exact (probability_mem_Icc hF u w hu huw r x).1

theorem sum_density (F : ℝ) (u w : Fin N → ℝ) (x : ℝ) :
    (∑ k, density F u w k x) = 1 := by
  simp only [density, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    OccupationRestriction.sum_zeroExtend]
  simp

theorem density_le_one {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) (x : ℝ) :
    density F u w k x ≤ 1 := by
  rw [← sum_density F u w x]
  exact Finset.single_le_sum (fun a _ => density_nonneg hF u w hu huw hsep a x) (Finset.mem_univ k)

theorem density_measurable {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ) (k : Fin (N + 1)) :
    Measurable (density F u w k) := by
  unfold density OccupationRestriction.zeroExtend
  apply Measurable.sub (Measurable.add measurable_const _) _
  all_goals
    apply Finset.measurable_sum
    intro r _
    split_ifs
    · exact PairBandOccupation.pHigh_measurable hF (u r) (w r)
    · exact measurable_const

theorem withDensity_finset_sum_real {Index : Type*} (s : Finset Index) (μ : Measure ℝ)
    (p : Index → ℝ → ℝ) (hp : ∀ i ∈ s, Measurable (p i)) (hn : ∀ i ∈ s, ∀ x, 0 ≤ p i x) :
    μ.withDensity (fun x => ENNReal.ofReal (∑ i ∈ s, p i x)) =
      ∑ i ∈ s, μ.withDensity (fun x => ENNReal.ofReal (p i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : (fun x => ENNReal.ofReal (p i x + ∑ j ∈ s, p j x)) =
        (fun x => ENNReal.ofReal (p i x)) + (fun x => ENNReal.ofReal (∑ j ∈ s, p j x)) := by
      funext x
      exact ENNReal.ofReal_add (hn i (Finset.mem_insert_self i s) x)
        (Finset.sum_nonneg fun j hj => hn j (Finset.mem_insert_of_mem hj) x)
    rw [hsum, withDensity_add_left (hp i (Finset.mem_insert_self i s)).ennreal_ofReal,
      ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        (fun j hj => hn j (Finset.mem_insert_of_mem hj))]

theorem occupation_sum {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    (∑ k, occupation F u w k) = GammaMeasure.law F := by
  unfold occupation
  rw [← withDensity_finset_sum_real Finset.univ _ _
    (fun k _ => density_measurable hF u w k) (fun k _ => density_nonneg hF u w hu huw hsep k)]
  simp only [sum_density, ENNReal.ofReal_one, withDensity_const, one_smul]

theorem occupation_finite {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) : IsFiniteMeasure (occupation F u w k) :=
  GammaOccupation.occupation_isFiniteMeasure hF _ (occupation_sum hF u w hu huw hsep) k

theorem occupation_positive (F : ℝ) (u w : Fin N → ℝ) (k : Fin (N + 1)) :
    ∀ᵐ x ∂occupation F u w k, 0 < x := by
  apply (withDensity_absolutelyContinuous (GammaMeasure.law F) _).ae_le
  change ∀ᵐ x ∂GammaMeasure.law F, 0 < x
  rw [ae_iff]
  simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F

theorem pair_feasible {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) (r : Fin N) :
    BalancedOccupation.Feasible F (pairOccupation F u w r) (pairSwitching F u w r) :=
  OccupationRestriction.feasible_extend (pairInclusion r) (PairBandOccupation.feasible hF (hu r) (huw r))

def pairDensity (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) (k : Fin (N + 1)) (x : ℝ) : ℝ :=
  (if r.castSucc = k then 1 - probability F u w r x else 0) +
    (if r.succ = k then probability F u w r x else 0)

def sourceDensity (k : Fin (N + 1)) : ℝ := ∑ r : Fin N, if r.castSucc = k then 1 else 0

def sourceOccupation (F : ℝ) (k : Fin (N + 1)) : Measure ℝ :=
  OccupationRestriction.zeroExtend Fin.castSuccEmb (fun _ : Fin N => GammaMeasure.law F) k

theorem pairDensity_measurable {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (r : Fin N) (k : Fin (N + 1)) : Measurable (pairDensity F u w r k) := by
  unfold pairDensity
  apply Measurable.add
  · split_ifs
    · exact measurable_const.sub (PairBandOccupation.pHigh_measurable hF (u r) (w r))
    · exact measurable_const
  · split_ifs
    · exact PairBandOccupation.pHigh_measurable hF (u r) (w r)
    · exact measurable_const

theorem pairDensity_nonneg {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (r : Fin N) (k : Fin (N + 1)) (x : ℝ) : 0 ≤ pairDensity F u w r k x := by
  have hp := probability_mem_Icc hF u w hu huw r x
  rcases hp with ⟨hp0, hp1⟩
  unfold pairDensity
  split_ifs <;> linarith

theorem sourceDensity_nonneg (k : Fin (N + 1)) : 0 ≤ sourceDensity k :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem withDensity_add_real (μ : Measure ℝ) (p q : ℝ → ℝ)
    (hp : Measurable p) (hnp : ∀ x, 0 ≤ p x) (hnq : ∀ x, 0 ≤ q x) :
    μ.withDensity (fun x => ENNReal.ofReal (p x + q x)) =
      μ.withDensity (fun x => ENNReal.ofReal (p x)) + μ.withDensity (fun x => ENNReal.ofReal (q x)) := by
  have heq : (fun x => ENNReal.ofReal (p x + q x)) =
      (fun x => ENNReal.ofReal (p x)) + (fun x => ENNReal.ofReal (q x)) :=
    funext fun x => ENNReal.ofReal_add (hnp x) (hnq x)
  rw [heq, withDensity_add_left hp.ennreal_ofReal]

theorem pairOccupation_withDensity {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) (r : Fin N) (k : Fin (N + 1)) :
    pairOccupation F u w r k =
      (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (pairDensity F u w r k x)) := by
  unfold pairOccupation OccupationRestriction.extendOccupation OccupationRestriction.zeroExtend
  rw [Fin.sum_univ_two]
  simp only [pairInclusion_zero, pairInclusion_one]
  rw [PairBandOccupation.occupation_zero_withDensity hF (hu r) (huw r),
    PairBandOccupation.occupation_one_withDensity hF (hu r) (huw r)]
  simp_rw [PairBandOccupation.pLow_eq_one_sub_pHigh hF (hu r) (huw r)]
  have hp := probability_mem_Icc hF u w hu huw r
  unfold pairDensity
  rw [withDensity_add_real _ _ _]
  · congr 1 <;> split_ifs with h <;>
      simp [h, probability, ENNReal.ofReal_zero, withDensity_const, zero_smul]
  · split_ifs
    · exact measurable_const.sub (PairBandOccupation.pHigh_measurable hF (u r) (w r))
    · exact measurable_const
  · intro x
    split_ifs
    · exact sub_nonneg.mpr (hp x).2
    · exact le_rfl
  · intro x
    split_ifs
    · exact (hp x).1
    · exact le_rfl

theorem sourceOccupation_withDensity (F : ℝ) (k : Fin (N + 1)) :
    sourceOccupation F k =
      (GammaMeasure.law F).withDensity (fun _ => ENNReal.ofReal (sourceDensity k)) := by
  unfold sourceOccupation sourceDensity OccupationRestriction.zeroExtend
  rw [withDensity_finset_sum_real Finset.univ _
    (fun r : Fin N => fun _ : ℝ => if r.castSucc = k then 1 else 0)
    (fun _ _ => measurable_const) (fun _ _ _ => by split_ifs <;> norm_num)]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Fin.coe_castSuccEmb]
  split_ifs with h <;> simp [h]

theorem anchor_withDensity (F : ℝ) (k : Fin (N + 1)) :
    StationaryAnchor.occupation N F k =
      (GammaMeasure.law F).withDensity (fun _ => ENNReal.ofReal (if k = 0 then 1 else 0)) := by
  unfold StationaryAnchor.occupation
  split_ifs <;> simp

theorem density_add_sources (F : ℝ) (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) :
    density F u w k x + sourceDensity k =
      (if k = 0 then 1 else 0) + ∑ r, pairDensity F u w r k x := by
  have heq (r : Fin N) : pairDensity F u w r k x =
      (if r.castSucc = k then 1 else 0) - (if r.castSucc = k then probability F u w r x else 0) +
      (if r.succ = k then probability F u w r x else 0) := by
    unfold pairDensity
    split_ifs <;> ring
  have hs : (∑ r, pairDensity F u w r k x) = sourceDensity k -
      OccupationRestriction.zeroExtend Fin.castSuccEmb (fun r => probability F u w r x) k +
      OccupationRestriction.zeroExtend (Fin.succEmb N) (fun r => probability F u w r x) k := by
    simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  rw [hs]
  unfold density
  ring

/-- A positive measure identity accounts for the stationary baselines,
without subtracting measures or treating a signed density as a measure. -/
theorem occupation_add_sources {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) :
    occupation F u w k + sourceOccupation F k =
      StationaryAnchor.occupation N F k + ∑ r, pairOccupation F u w r k := by
  rw [occupation, sourceOccupation_withDensity, anchor_withDensity]
  simp_rw [pairOccupation_withDensity hF u w hu huw]
  rw [← withDensity_finset_sum_real Finset.univ _ _
    (fun r _ => pairDensity_measurable hF u w r k)
    (fun r _ => pairDensity_nonneg hF u w hu huw r k)]
  rw [← withDensity_add_real _ _ _ (density_measurable hF u w k)
    (density_nonneg hF u w hu huw hsep k) (fun _ => sourceDensity_nonneg k)]
  rw [← withDensity_add_real _ _ _ measurable_const
    (fun _ => by split_ifs <;> norm_num)
    (fun x => Finset.sum_nonneg fun r _ => pairDensity_nonneg hF u w hu huw r k x)]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (density_add_sources F u w k x)

theorem sourceOccupation_finite {F : ℝ} (hF : 1 < F) (k : Fin (N + 1)) :
    IsFiniteMeasure (sourceOccupation F k) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  by_cases hk : k ∈ range (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
  · obtain ⟨r, rfl⟩ := hk
    simpa only [sourceOccupation, OccupationRestriction.zeroExtend_apply] using
      (inferInstance : IsFiniteMeasure (GammaMeasure.law F))
  · rw [show sourceOccupation F k = 0 from OccupationRestriction.zeroExtend_eq_zero _ _ hk]
    infer_instance

theorem switching_finite {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) (e : OccupationGap.Edge (Fin (N + 1))) :
    IsFiniteMeasure (switching F u w e) := by
  have : ∀ r, IsFiniteMeasure (pairSwitching F u w r e) :=
    fun r => (pair_feasible hF u w hu huw r).switching_finite e
  unfold switching
  infer_instance

theorem switching_positive {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) (e : OccupationGap.Edge (Fin (N + 1))) :
    ∀ᵐ x ∂switching F u w e, 0 < x := by
  rw [switching, ae_finsetSum_measure_iff]
  intro r _
  exact (pair_feasible hF u w hu huw r).switching_positive e

theorem sourceOccupation_le_law (F : ℝ) (k : Fin (N + 1)) :
    sourceOccupation F k ≤ GammaMeasure.law F := by
  by_cases hk : k ∈ range (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
  · obtain ⟨r, rfl⟩ := hk
    simp only [sourceOccupation, OccupationRestriction.zeroExtend_apply, le_refl]
  · rw [show sourceOccupation F k = 0 from OccupationRestriction.zeroExtend_eq_zero _ _ hk]
    exact bot_le

theorem integral_sourceOccupation (F : ℝ) (k : Fin (N + 1)) (f : ℝ → ℝ) :
    (∫ x, f x ∂sourceOccupation F k) =
      OccupationRestriction.zeroExtend Fin.castSuccEmb (fun _ : Fin N => ∫ x, f x ∂GammaMeasure.law F) k := by
  by_cases hk : k ∈ range (Fin.castSuccEmb : Fin N ↪ Fin (N + 1))
  · obtain ⟨r, rfl⟩ := hk
    simp only [sourceOccupation, OccupationRestriction.zeroExtend_apply]
  · rw [show sourceOccupation F k = 0 from OccupationRestriction.zeroExtend_eq_zero _ _ hk,
      OccupationRestriction.zeroExtend_eq_zero _ _ hk, integral_zero_measure]

theorem integral_occupation_add_sources {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1))
    (f : ℝ → ℝ) (hf : Integrable f (GammaMeasure.law F)) :
    (∫ x, f x ∂occupation F u w k) + (∫ x, f x ∂sourceOccupation F k) =
      (∫ x, f x ∂StationaryAnchor.occupation N F k) +
        ∑ r, ∫ x, f x ∂pairOccupation F u w r k := by
  have hm := occupation_sum hF u w hu huw hsep
  have ho := hf.mono_measure (GammaOccupation.occupation_le_law _ hm k)
  have hs := hf.mono_measure (sourceOccupation_le_law F k)
  have ha : Integrable f (StationaryAnchor.occupation N F k) := by
    unfold StationaryAnchor.occupation
    split_ifs
    · exact hf
    · exact integrable_zero_measure
  have hp : ∀ r, Integrable f (pairOccupation F u w r k) := fun r =>
    hf.mono_measure (GammaOccupation.occupation_le_law _ (pair_feasible hF u w hu huw r |>.marginal hF) k)
  have heq := congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ) (occupation_add_sources hF u w hu huw hsep k)
  rw [integral_add_measure ho hs, integral_add_measure ha (integrable_finsetSum_measure.mpr (fun r _ => hp r)),
    integral_finsetSum_measure (fun r _ => hp r)] at heq
  exact heq

theorem generator_integral_eq_sum {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) (φ : CompactBalance.TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂occupation F u w k) =
      ∑ r, ∫ x, GeneratorIdentity.generator F φ x ∂pairOccupation F u w r k := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hΓ := GammaStationarity.integral_generator_eq_zero hF φ.smooth φ.compact φ.positive
  have h := integral_occupation_add_sources hF u w hu huw hsep k
    (GeneratorIdentity.generator F φ) (φ.generator_integrable F _)
  rw [integral_sourceOccupation, hΓ] at h
  have hs : OccupationRestriction.zeroExtend Fin.castSuccEmb (fun _ : Fin N => (0 : ℝ)) k = 0 := by
    simp only [OccupationRestriction.zeroExtend, ite_self, Finset.sum_const_zero]
  have ha : (∫ x, GeneratorIdentity.generator F φ x ∂StationaryAnchor.occupation N F k) = 0 := by
    unfold StationaryAnchor.occupation
    split_ifs
    · exact hΓ
    · simp only [integral_zero_measure]
  simpa only [hs, ha, add_zero, zero_add] using h

theorem integral_switching {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (e : OccupationGap.Edge (Fin (N + 1))) (φ : CompactBalance.TestFunction) :
    (∫ x, φ x ∂switching F u w e) = ∑ r, ∫ x, φ x ∂pairSwitching F u w r e := by
  have : ∀ r, IsFiniteMeasure (pairSwitching F u w r e) :=
    fun r => (pair_feasible hF u w hu huw r).switching_finite e
  exact integral_finsetSum_measure (fun r _ => φ.integrable _)

theorem satisfies {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    CompactBalance.Satisfies F (occupation F u w) (switching F u w) := by
  intro k φ
  have hi : (∑ e : OccupationGap.Edge (Fin (N + 1)),
      if e.val.2 = k then ∑ r, ∫ x, φ x ∂pairSwitching F u w r e else 0) =
      ∑ r, ∑ e : OccupationGap.Edge (Fin (N + 1)),
        if e.val.2 = k then ∫ x, φ x ∂pairSwitching F u w r e else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  have ho : (∑ e : OccupationGap.Edge (Fin (N + 1)),
      if e.val.1 = k then ∑ r, ∫ x, φ x ∂pairSwitching F u w r e else 0) =
      ∑ r, ∑ e : OccupationGap.Edge (Fin (N + 1)),
        if e.val.1 = k then ∫ x, φ x ∂pairSwitching F u w r e else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  calc
    CompactBalance.labelBalance F (occupation F u w) (switching F u w) k φ =
        ∑ r, CompactBalance.labelBalance F (pairOccupation F u w r) (pairSwitching F u w r) k φ := by
      unfold CompactBalance.labelBalance
      rw [generator_integral_eq_sum hF u w hu huw hsep]
      simp_rw [integral_switching hF u w hu huw]
      rw [hi, ho, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun r _ => (pair_feasible hF u w hu huw r).balance k φ

/-- The vector is genuinely feasible in the original normalized compact-balanced class. -/
theorem feasible {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    BalancedOccupation.Feasible F (occupation F u w) (switching F u w) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  exact ⟨occupation_finite hF u w hu huw hsep, switching_finite hF u w hu huw,
    by rw [occupation_sum hF u w hu huw hsep]; exact measure_univ,
    occupation_positive F u w, switching_positive hF u w hu huw, satisfies hF u w hu huw hsep⟩

theorem switching_mass_eq_sum {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) :
    (∑ e, (switching F u w e).real univ) =
      ∑ r, ∑ e, (pairSwitching F u w r e).real univ := by
  have heq (e : OccupationGap.Edge (Fin (N + 1))) :
      (switching F u w e).real univ = ∑ r, (pairSwitching F u w r e).real univ := by
    have : ∀ r, IsFiniteMeasure (pairSwitching F u w r e) :=
      fun r => (pair_feasible hF u w hu huw r).switching_finite e
    have h := integral_finsetSum_measure (s := Finset.univ) (μ := fun r => pairSwitching F u w r e)
      (f := fun _ : ℝ => (1 : ℝ)) (fun _ _ => integrable_const 1)
    simpa only [switching, integral_const, smul_eq_mul, mul_one] using h
  simp_rw [heq]
  exact Finset.sum_comm

theorem total_switching_mass {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r) :
    (∑ e, (switching F u w e).real univ) =
      ∑ r, 2 / CycleNumerator.duration F (u r) (w r) := by
  rw [switching_mass_eq_sum hF u w hu huw]
  apply Finset.sum_congr rfl
  intro r _
  exact (OccupationRestriction.sum_map_zeroExtend
    (OccupationRestriction.edgeInclusion (pairInclusion r))
    (PairBandOccupation.switching F (u r) (w r))
    (fun _ (μ : Measure ℝ) => μ.real univ) (by intro e; simp)).trans
      (PairBandOccupation.switching_mass hF (hu r) (huw r))

theorem objective_eq_sum_pairs {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (R : Fin (N + 1) → ℝ → ℝ) (hR : ∀ k, Integrable (R k) (GammaMeasure.law F)) (cost : ℝ) :
    OccupationGap.objective (occupation F u w) (switching F u w) R cost =
      (∫ x, R 0 x ∂GammaMeasure.law F) +
        ∑ r, (OccupationGap.objective (pairOccupation F u w r) (pairSwitching F u w r) R cost -
          ∫ x, R r.castSucc x ∂GammaMeasure.law F) := by
  have hs : (∑ k, ∫ x, R k x ∂sourceOccupation F k) =
      ∑ r : Fin N, ∫ x, R r.castSucc x ∂GammaMeasure.law F :=
    OccupationRestriction.sum_map_zeroExtend Fin.castSuccEmb (fun _ => GammaMeasure.law F)
      (fun k μ => ∫ x, R k x ∂μ) (by intro k; simp)
  have ha : (∑ k, ∫ x, R k x ∂StationaryAnchor.occupation N F k) =
      ∫ x, R 0 x ∂GammaMeasure.law F := by
    have heq (k : Fin (N + 1)) : (∫ x, R k x ∂StationaryAnchor.occupation N F k) =
        if k = 0 then ∫ x, R 0 x ∂GammaMeasure.law F else 0 := by
      by_cases hk : k = 0
      · subst k
        simp only [StationaryAnchor.occupation, ite_true]
      · simp only [StationaryAnchor.occupation, ite_eq_right hk, integral_zero_measure]
    simp only [heq]
    simp
  have hrun : (∑ k, ∫ x, R k x ∂occupation F u w k) +
      (∑ r : Fin N, ∫ x, R r.castSucc x ∂GammaMeasure.law F) =
      (∫ x, R 0 x ∂GammaMeasure.law F) +
        ∑ r, ∑ k, ∫ x, R k x ∂pairOccupation F u w r k := by
    rw [← hs, ← ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ k, ((∫ x, R k x ∂StationaryAnchor.occupation N F k) +
          ∑ r, ∫ x, R k x ∂pairOccupation F u w r k) :=
        Finset.sum_congr rfl fun k _ => integral_occupation_add_sources hF u w hu huw hsep k (R k) (hR k)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  unfold OccupationGap.objective
  rw [switching_mass_eq_sum hF u w hu huw]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem pair_objective_eq (F eta cost : ℝ) (u w : Fin N → ℝ)
    (level : Fin (N + 1) → ℝ) (r : Fin N) :
    OccupationGap.objective (pairOccupation F u w r) (pairSwitching F u w r)
      (fun k => GeneratorIdentity.reward eta (level k)) cost =
      PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) (u r) (w r) := by
  rw [pairOccupation, pairSwitching, OccupationRestriction.objective_extend]
  have heq : (fun a : Fin 2 => GeneratorIdentity.reward eta (level (pairInclusion r a))) =
      (fun a => GeneratorIdentity.reward eta (PairBandValue.levels (level r.castSucc) (level r.succ) a)) := by
    funext a
    fin_cases a <;> rfl
  rw [heq]
  rfl

/-- The actual full-menu occupation objective is exactly the sum of its
actual pair-band increments, with a single stationary base reward. -/
theorem objective_eq {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (eta cost : ℝ) (level : Fin (N + 1) → ℝ) :
    OccupationGap.objective (occupation F u w) (switching F u w)
      (fun k => GeneratorIdentity.reward eta (level k)) cost =
      PairCost.meanReward eta (level 0) +
        ∑ r, (PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) (u r) (w r) -
          PairCost.meanReward eta (level r.castSucc)) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [objective_eq_sum_pairs hF u w hu huw hsep _
    (fun k => GeneratorIntegrability.reward_integrable (GammaMeasure.integrable_id_law hF) eta (level k))]
  simp only [StationaryAnchor.integral_reward_law hF, pair_objective_eq]

def policy {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) : BalancedPremium.Policy F N :=
  ⟨(occupation F u w, switching F u w), feasible hF u w hu huw hsep⟩

theorem gain_eq {F : ℝ} (hF : 1 < F) (u w : Fin N → ℝ)
    (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (eta cost : ℝ) (level : Fin (N + 1) → ℝ) :
    BalancedPremium.gain level (fun _ => 0) cost (policy hF u w hu huw hsep) eta =
      PairCost.meanReward eta (level 0) +
        ∑ r, (PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) (u r) (w r) -
          PairCost.meanReward eta (level r.castSucc)) := by
  have hR : OccupationPremium.reward level (fun _ => 0) id eta =
      fun k => GeneratorIdentity.reward eta (level k) := by
    funext k x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  unfold BalancedPremium.gain
  rw [hR]
  exact objective_eq hF u w hu huw hsep eta cost level

/-- This is a lower bound from a constructed feasible vector. It does not
assert the all-direct-switch upper bound of adjacent reduction. -/
theorem sum_pairs_le_value {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (u w : Fin N → ℝ) (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (eta : ℝ) (level : Fin (N + 1) → ℝ) :
    PairCost.meanReward eta (level 0) +
      (∑ r, (PairBandValue.objective F eta cost (level r.castSucc) (level r.succ) (u r) (w r) -
        PairCost.meanReward eta (level r.castSucc))) ≤
      BalancedPremium.value F N level (fun _ => 0) cost eta := by
  rw [← gain_eq hF u w hu huw hsep]
  exact BalancedPremium.gain_le_value hF level (fun _ => 0) hcost (policy hF u w hu huw hsep) eta

def upEdge (r : Fin N) : OccupationGap.Edge (Fin (N + 1)) :=
  OccupationRestriction.edgeInclusion (pairInclusion r) PairBandOccupation.upEdge

def downEdge (r : Fin N) : OccupationGap.Edge (Fin (N + 1)) :=
  OccupationRestriction.edgeInclusion (pairInclusion r) PairBandOccupation.downEdge

@[simp] theorem upEdge_source (r : Fin N) : (upEdge r).val.1 = r.castSucc := rfl
@[simp] theorem upEdge_target (r : Fin N) : (upEdge r).val.2 = r.succ := rfl
@[simp] theorem downEdge_source (r : Fin N) : (downEdge r).val.1 = r.succ := rfl
@[simp] theorem downEdge_target (r : Fin N) : (downEdge r).val.2 = r.castSucc := rfl

theorem upEdge_injective : Function.Injective (upEdge (N := N)) := by
  intro r s h
  have hv := congrArg (fun e : OccupationGap.Edge (Fin (N + 1)) => e.val.1.val) h
  exact Fin.ext hv

theorem downEdge_injective : Function.Injective (downEdge (N := N)) := by
  intro r s h
  have hv := congrArg (fun e : OccupationGap.Edge (Fin (N + 1)) => e.val.2.val) h
  exact Fin.ext hv

theorem upEdge_ne_downEdge (r s : Fin N) : upEdge r ≠ downEdge s := by
  intro h
  have hsrc := congrArg (fun e : OccupationGap.Edge (Fin (N + 1)) => e.val.1.val) h
  have hdst := congrArg (fun e : OccupationGap.Edge (Fin (N + 1)) => e.val.2.val) h
  change r.val = s.val + 1 at hsrc
  change r.val + 1 = s.val at hdst
  omega

theorem pairSwitching_eq_atoms (F : ℝ) (u w : Fin N → ℝ) (r : Fin N)
    (e : OccupationGap.Edge (Fin (N + 1))) :
    pairSwitching F u w r e =
      (if upEdge r = e then (ENNReal.ofReal (CycleNumerator.duration F (u r) (w r)))⁻¹ •
        Measure.dirac (u r) else 0) +
      (if downEdge r = e then (ENNReal.ofReal (CycleNumerator.duration F (u r) (w r)))⁻¹ •
        Measure.dirac (w r) else 0) := by
  have huniv : (Finset.univ : Finset (OccupationGap.Edge (Fin 2))) =
      {PairBandOccupation.upEdge, PairBandOccupation.downEdge} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact PairBandOccupation.edge_cases a
  unfold pairSwitching OccupationRestriction.extendSwitching OccupationRestriction.zeroExtend
  rw [huniv, Finset.sum_pair PairBandOccupation.upEdge_ne_downEdge,
    PairBandOccupation.switching_up, PairBandOccupation.switching_down]
  rfl

/-- Every upward adjacent switching measure is exactly its pair's normalized atom. -/
theorem switching_up (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) :
    switching F u w (upEdge r) =
      (ENNReal.ofReal (CycleNumerator.duration F (u r) (w r)))⁻¹ • Measure.dirac (u r) := by
  unfold switching
  simp_rw [pairSwitching_eq_atoms, upEdge_injective.eq_iff,
    fun s => (upEdge_ne_downEdge r s).symm]
  simp

/-- Every downward adjacent switching measure is exactly its pair's normalized atom. -/
theorem switching_down (F : ℝ) (u w : Fin N → ℝ) (r : Fin N) :
    switching F u w (downEdge r) =
      (ENNReal.ofReal (CycleNumerator.duration F (u r) (w r)))⁻¹ • Measure.dirac (w r) := by
  unfold switching
  simp_rw [pairSwitching_eq_atoms, downEdge_injective.eq_iff,
    fun s => upEdge_ne_downEdge s r]
  simp

theorem switching_zero_of_not_adjacent (F : ℝ) (u w : Fin N → ℝ)
    (e : OccupationGap.Edge (Fin (N + 1)))
    (he : e.val.1.val + 1 ≠ e.val.2.val ∧ e.val.2.val + 1 ≠ e.val.1.val) :
    switching F u w e = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  have hu : upEdge r ≠ e := by
    intro h
    subst e
    exact he.1 rfl
  have hd : downEdge r ≠ e := by
    intro h
    subst e
    exact he.2 rfl
  simp only [pairSwitching_eq_atoms, ite_eq_right hu, ite_eq_right hd, add_zero]

end Switching.AdjacentOccupation
end
