import ItoPort.LogSpreadBound
import Switching.ThreeLevelCertifiedNumerics

/-!
# The bounded-range example after Proposition 3.6

For F = 2 and eta = 61/50, the actual outer-pair cost has a certified
rational lower bound. An arbitrary finite ordered menu with lowest level 1,
second level at least 3/2, and highest level 3 therefore has no improving
path with four or more increasing edges. The numerical inequalities are
derived from the existing checked integral enclosure, not assumed. The full
finite-path threshold is attained by a one-, two-, or three-edge path and
equals the maximum of the existing enumeration filtered to these lengths.
-/

noncomputable section
namespace ItoPort.BoundedRangeExample

open Set Switching LogSpreadBound
open scoped BigOperators

theorem ceiling_eq : GeometricMenu.ceiling 2 (61 / 50) = (11163 / 5000 : ℝ) := by
  norm_num [GeometricMenu.ceiling]

/-- The actual pair integral, using its certified fifteen-digit enclosure. -/
theorem outer_cost_gt_third_ceiling :
    GeometricMenu.ceiling 2 (61 / 50) / 3 < PairCost.gammaCost 2 (61 / 50) 1 3 := by
  have h := ThreeLevelCertifiedNumerics.c02_bounds_precise.1
  change (863167420678216 / 1000000000000000 : ℝ) ≤
    PairCost.gammaCost 2 (61 / 50) 1 3 at h
  rw [ceiling_eq]
  linarith

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_ratio_pos : 0 < Real.log (89 / 14 : ℝ) := Real.log_pos (by norm_num)

/-- The numerical logarithmic comparison is exact: 89/14 < 2^3. -/
theorem log_ratio_lt_three_log_two : Real.log (89 / 14 : ℝ) < 3 * Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 89 / 14)
    (by norm_num : (89 / 14 : ℝ) < 2 ^ 3)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem log_binary_bound_lt_four : 1 + Real.log (89 / 14 : ℝ) / Real.log 2 < 4 := by
  have h := (div_lt_iff₀ log_two_pos).mpr log_ratio_lt_three_log_two
  linarith

/-- The inverse-hyperbolic comparison is derived from the exact tanh identity. -/
theorem twice_artanh_gt_log_two {c W : ℝ} (hW : 0 < W)
    (hc : W / 3 < c) (hcW : c < W) : Real.log 2 < 2 * Real.artanh (c / W) := by
  have hc0 : 0 < c := (div_pos hW (by norm_num)).trans hc
  have hr : c / W ∈ Ioo (-1) 1 :=
    ⟨by have := div_pos hc0 hW; linarith, (div_lt_one hW).mpr hcW⟩
  have hthird : (1 / 3 : ℝ) < c / W := (lt_div_iff₀ hW).mpr (by linarith)
  have ht : Real.tanh (Real.log 2 / 2) = (1 / 3 : ℝ) := by
    have h := tanh_half_log_ratio (x := 1) (y := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have h : Real.log 2 / 2 < Real.artanh (c / W) := by
    apply tanh_strictMono.lt_iff_lt.mp
    rw [ht, Real.tanh_artanh hr]
    exact hthird
  linarith

/-- Any strict log-spread length bound with these constants is below four. -/
theorem length_lt_binary_bound {K : ℕ} {c W U : ℝ}
    (hW : 0 < W) (hc : W / 3 < c) (hcW : c < W)
    (hU : U ≤ Real.log (89 / 14 : ℝ))
    (hlen : (K : ℝ) < 1 + U / (2 * Real.artanh (c / W))) :
    (K : ℝ) < 1 + Real.log (89 / 14 : ℝ) / Real.log 2 := by
  have hd := twice_artanh_gt_log_two hW hc hcW
  have hd0 := log_two_pos.trans hd
  have hu : U / (2 * Real.artanh (c / W)) ≤
      Real.log (89 / 14 : ℝ) / (2 * Real.artanh (c / W)) :=
    div_le_div_of_nonneg_right hU hd0.le
  have hquot := div_lt_div_of_pos_left log_ratio_pos log_two_pos hd
  linarith

section Menu

variable {level : ℕ → ℝ} {N : ℕ}
  (hN : 1 ≤ N)
  (horder : ∀ i j, i < j → j ≤ N → level i < level j)
  (hzero : level 0 = 1) (hfirst : (3 / 2 : ℝ) ≤ level 1) (hlast : level N = 3)

include hzero hfirst in
theorem premium_lt_first_midpoint : (61 / 50 : ℝ) < (level 0 + level 1) / 2 := by
  rw [hzero]
  linarith

include hfirst hlast in
/-- Allowing level one to exceed 3/2 only reduces the logarithmic spread. -/
theorem spread_le_log_ratio : logSpread (61 / 50) level N ≤ Real.log (89 / 14 : ℝ) := by
  unfold logSpread
  rw [hlast]
  have hd : 0 < level 1 - (61 / 50 : ℝ) := by linarith
  apply Real.log_le_log (div_pos (by norm_num) hd)
  apply (div_le_iff₀ hd).mpr
  nlinarith

include hzero hlast in
/-- The original outer pair remains in every such menu. -/
theorem outer_cost_le_anchorMax : PairCost.gammaCost 2 (61 / 50) 1 3 ≤
    anchorMax 2 (61 / 50) level N hN := by
  have h := anchorCost_le_anchorMax 2 (61 / 50) level N hN hN le_rfl
  simpa only [hzero, hlast] using h

include hzero hlast in
theorem anchorMax_gt_third_ceiling : GeometricMenu.ceiling 2 (61 / 50) / 3 <
    anchorMax 2 (61 / 50) level N hN :=
  outer_cost_gt_third_ceiling.trans_le (outer_cost_le_anchorMax hN hzero hlast)

include horder hzero hfirst hlast in
/-- The sharpened logarithmic bound printed in the example. -/
theorem improving_path_length_bound {K : ℕ} (hK : 2 ≤ K)
    (v : ℕ → ℕ) (hv0 : v 0 = 0)
    (hstep : ∀ i, i < K → v i < v (i + 1))
    (hbound : ∀ i, i ≤ K → v i ≤ N)
    (hscore : anchorMax 2 (61 / 50) level N hN <
      pathScore 2 (61 / 50) (fun i => level (v i)) K) :
    (K : ℝ) < 1 + Real.log (89 / 14 : ℝ) / Real.log 2 ∧
      1 + Real.log (89 / 14 : ℝ) / Real.log 2 < 4 := by
  have h := menu_path_length_lt hN hK (by norm_num) (by norm_num) horder
    (premium_lt_first_midpoint hzero hfirst) v hv0 hstep hbound hscore
  refine ⟨length_lt_binary_bound (by rw [ceiling_eq]; norm_num)
    (anchorMax_gt_third_ceiling hN hzero hlast) h.2.1
    (spread_le_log_ratio hfirst hlast) h.2.2, log_binary_bound_lt_four⟩

include horder hzero hfirst hlast in
/-- Regardless of menu cardinality, an improving path has at most three increasing edges. -/
theorem improving_path_length_le_three {K : ℕ}
    (v : ℕ → ℕ) (hv0 : v 0 = 0)
    (hstep : ∀ i, i < K → v i < v (i + 1))
    (hbound : ∀ i, i ≤ K → v i ≤ N)
    (hscore : anchorMax 2 (61 / 50) level N hN <
      pathScore 2 (61 / 50) (fun i => level (v i)) K) : K ≤ 3 := by
  by_cases hK : 2 ≤ K
  · have h := improving_path_length_bound hN horder hzero hfirst hlast hK v hv0 hstep hbound hscore
    have hlt : K < 4 := by exact_mod_cast h.1.trans h.2
    omega
  · omega

include horder hzero hfirst hlast in
/-- The same cutoff directly bounds the genuine cost paths enumerated by the threshold. -/
theorem improving_costPath_length_le_three {b K : ℕ} {s : ℝ}
    (hb : b ≤ N)
    (hp : PathCertificate.CostPath (FiniteMenuThreshold.costs 2 (61 / 50) level) b K s)
    (hscore : anchorMax 2 (61 / 50) level N hN < 2 * s / ((K : ℝ) + 1)) : K ≤ 3 := by
  obtain ⟨v, hv0, _, hstep, hbound, hsum⟩ := PathCycle.vertices_of_costPath hp
  apply improving_path_length_le_three hN horder hzero hfirst hlast v hv0 hstep
    (fun i hi => (hbound i hi).trans hb)
  unfold pathScore
  rw [← Finset.mul_sum]
  change anchorMax 2 (61 / 50) level N hN <
    2 * (∑ i ∈ Finset.range K, FiniteMenuThreshold.costs 2 (61 / 50) level (v i) (v (i + 1))) /
      ((K : ℝ) + 1)
  rwa [hsum]

include hN horder hzero hfirst hlast in
/-- The actual full-menu threshold is attained by a path of one, two, or three edges.
If no path beats the pair test, an attaining anchor edge supplies the witness. -/
theorem threshold_attained_by_short_path :
    ∃ b K s, b ≤ N ∧
      PathCertificate.CostPath (FiniteMenuThreshold.costs 2 (61 / 50) level) b K s ∧
      1 ≤ K ∧ K ≤ 3 ∧
      2 * s / ((K : ℝ) + 1) = FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level N := by
  have hc := anchorMax_pos hN (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 61 / 50) horder (premium_lt_first_midpoint hzero hfirst)
  have hle := anchorMax_le_gammaThreshold (F := 2) (eta := 61 / 50) (level := level) hN
  by_cases heq : FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level N =
      anchorMax 2 (61 / 50) level N hN
  · obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup'
      (show (Finset.Icc 1 N).Nonempty from ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩)
      (fun j => PairCost.gammaCost 2 (61 / 50) (level 0) (level j))
    have hj' := Finset.mem_Icc.mp hj
    have hp : PathCertificate.CostPath (FiniteMenuThreshold.costs 2 (61 / 50) level) j 1
        (FiniteMenuThreshold.costs 2 (61 / 50) level 0 j) := by
      simpa using PathCertificate.CostPath.step (c := FiniteMenuThreshold.costs 2 (61 / 50) level)
        (show 0 < j by omega) PathCertificate.CostPath.zero
    refine ⟨j, 1, _, hj'.2, hp, by omega, by omega, ?_⟩
    rw [heq]
    simp only [Nat.cast_one]
    change 2 * PairCost.gammaCost 2 (61 / 50) (level 0) (level j) / ((1 : ℝ) + 1) = _
    change anchorMax 2 (61 / 50) level N hN = _ at hjmax
    rw [hjmax]
    ring
  · have hgt : anchorMax 2 (61 / 50) level N hN <
        FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level N := lt_of_le_of_ne hle (Ne.symm heq)
    obtain ⟨b, K, s, hb, hp, hs⟩ :=
      FiniteMenuThreshold.threshold_attained (FiniteMenuThreshold.costs 2 (61 / 50) level) N
    have hscore : anchorMax 2 (61 / 50) level N hN < 2 * s / ((K : ℝ) + 1) := by
      rwa [hs]
    have hK := improving_costPath_length_le_three hN horder hzero hfirst hlast hb hp hscore
    refine ⟨b, K, s, hb, hp, ?_, hK, hs⟩
    cases hp with
    | zero => simp only [Nat.cast_zero, mul_zero, zero_add, zero_div] at hscore; linarith
    | step _ _ => omega

end Menu

/-- When the original level 3/2 is retained, the spread equals the printed value. -/
theorem spread_eq_log_ratio {level : ℕ → ℝ} {N : ℕ}
    (hfirst : level 1 = (3 / 2 : ℝ)) (hlast : level N = 3) :
    logSpread (61 / 50) level N = Real.log (89 / 14 : ℝ) := by
  norm_num [logSpread, hfirst, hlast]

/-- The existing enumeration restricted to at most three increasing edges. -/
def shortPaths (c : ℕ → ℕ → ℝ) (N : ℕ) : Finset (ℕ × ℕ × ℝ) :=
  (GeometricMenu.allPaths c N).filter (fun p => p.2.1 ≤ 3)

theorem shortPaths_nonempty (c : ℕ → ℕ → ℝ) (N : ℕ) : (shortPaths c N).Nonempty := by
  refine ⟨(0, 0, 0), Finset.mem_filter.mpr ⟨?_, by norm_num⟩⟩
  exact (GeometricMenu.mem_allPaths_iff c N 0 0 0).mpr ⟨Nat.zero_le N, PathCertificate.CostPath.zero⟩

/-- The genuinely finite maximum obtained by discarding all longer paths. -/
def shortThreshold (level : ℕ → ℝ) (N : ℕ) : ℝ :=
  (shortPaths (FiniteMenuThreshold.costs 2 (61 / 50) level) N).sup'
    (shortPaths_nonempty _ N) GeometricMenu.recordScore

/-- Computing only paths with at most three increasing edges preserves the full threshold. -/
theorem gammaThreshold_eq_shortThreshold {level : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hzero : level 0 = 1) (hfirst : (3 / 2 : ℝ) ≤ level 1) (hlast : level N = 3) :
    FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level N = shortThreshold level N := by
  apply le_antisymm
  · obtain ⟨b, K, s, hb, hp, _, hK, heq⟩ :=
      threshold_attained_by_short_path hN horder hzero hfirst hlast
    rw [← heq]
    exact Finset.le_sup' GeometricMenu.recordScore
      (Finset.mem_filter.mpr ⟨(GeometricMenu.mem_allPaths_iff _ N b K s).mpr ⟨hb, hp⟩, hK⟩)
  · apply Finset.sup'_le
    rintro ⟨b, K, s⟩ hmem
    have hm := (Finset.mem_filter.mp hmem).1
    obtain ⟨hb, hp⟩ := (GeometricMenu.mem_allPaths_iff _ N b K s).mp hm
    exact FiniteMenuThreshold.score_le_threshold hb hp

end ItoPort.BoundedRangeExample
