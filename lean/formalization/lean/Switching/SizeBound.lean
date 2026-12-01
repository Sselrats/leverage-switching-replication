import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted-path size bounds

This file formalizes the finite averaging argument in Theorem `thm:size`
of `paper_switching_frequency_v5.5.tex`.  It deliberately starts from
edge-ceiling hypotheses: the CIR analysis that supplies those hypotheses,
and the identification of the path maximum with the control threshold,
are not asserted here.

An edge weight corresponds to `2 * c_ab` in the manuscript.  Every path
has a first edge and a (possibly empty) list of later edges.  Thus paths
are nonempty by construction.  Finite-path maxima are actual maxima,
which is essential to the strict upper bound.
-/

noncomputable section

namespace Switching.SizeBound

structure WeightedPath where
  first : ℝ
  later : List ℝ

def WeightedPath.edgeCount (p : WeightedPath) : ℕ := p.later.length + 1

def WeightedPath.score (p : WeightedPath) : ℝ :=
  (p.first + p.later.sum) / ((p.edgeCount : ℝ) + 1)

def envelope (k : ℕ) (c W : ℝ) : ℝ :=
  (2 * c + ((k : ℝ) - 1) * W) / ((k : ℝ) + 1)

def sizeBound (n : ℕ) (c W : ℝ) : ℝ :=
  c + (((n : ℝ) - 1) / ((n : ℝ) + 1)) * max (W - c) 0

def uniformBound (k : ℕ) (W : ℝ) : ℝ :=
  (k : ℝ) * W / ((k : ℝ) + 1)

lemma edgeCount_pos (p : WeightedPath) : 1 ≤ p.edgeCount := by
  simp [WeightedPath.edgeCount]

lemma sum_le_length_mul (xs : List ℝ) (W : ℝ)
    (h : ∀ x ∈ xs, x ≤ W) : xs.sum ≤ (xs.length : ℝ) * W := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ W := h x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ W := fun y hy => h y (by simp [hy])
    have ht := ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma sum_lt_length_mul (xs : List ℝ) (W : ℝ) (hne : xs ≠ [])
    (h : ∀ x ∈ xs, x < W) : xs.sum < (xs.length : ℝ) * W := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have hx : x < W := h x (by simp)
    have ht := sum_le_length_mul xs W
      (fun y hy => le_of_lt (h y (by simp [hy])))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma score_le_envelope (p : WeightedPath) (c W : ℝ)
    (hfirst : p.first ≤ 2 * c) (hlater : ∀ x ∈ p.later, x ≤ W) :
    p.score ≤ envelope p.edgeCount c W := by
  have hs := sum_le_length_mul p.later W hlater
  have hd : 0 < (p.edgeCount : ℝ) + 1 := by positivity
  apply (div_le_div_iff_of_pos_right hd).2
  dsimp [WeightedPath.edgeCount]
  push_cast
  linarith

lemma score_lt_envelope (p : WeightedPath) (c W : ℝ)
    (hfirst : p.first ≤ 2 * c) (hlater : ∀ x ∈ p.later, x < W)
    (hlength : 2 ≤ p.edgeCount) :
    p.score < envelope p.edgeCount c W := by
  have hne : p.later ≠ [] := by
    intro he
    simp [WeightedPath.edgeCount, he] at hlength
  have hs := sum_lt_length_mul p.later W hne hlater
  have hd : 0 < (p.edgeCount : ℝ) + 1 := by positivity
  apply (div_lt_div_iff_of_pos_right hd).2
  dsimp [WeightedPath.edgeCount]
  push_cast
  linarith

lemma envelope_le_c (k : ℕ) (c W : ℝ) (hk : 1 ≤ k) (hc : W ≤ c) :
    envelope k c W ≤ c := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold envelope
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hc)]

lemma envelope_mono (k n : ℕ) (c W : ℝ) (hkn : k ≤ n) (hc : c ≤ W) :
    envelope k c W ≤ envelope n c W := by
  have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  unfold envelope
  apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hkn') (sub_nonneg.mpr hc)]

lemma envelope_strictMono (k n : ℕ) (c W : ℝ) (hkn : k < n) (hc : c < W) :
    envelope k c W < envelope n c W := by
  have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  unfold envelope
  apply (div_lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith [mul_pos (sub_pos.mpr hkn') (sub_pos.mpr hc)]

lemma envelope_one (c W : ℝ) : envelope 1 c W = c := by
  simp [envelope]
  ring

lemma sizeBound_of_W_le (n : ℕ) (c W : ℝ) (hc : W ≤ c) :
    sizeBound n c W = c := by
  simp [sizeBound, max_eq_right (sub_nonpos.mpr hc)]

lemma sizeBound_one (c W : ℝ) : sizeBound 1 c W = c := by
  simp [sizeBound]

lemma envelope_eq_sizeBound (n : ℕ) (c W : ℝ) (hc : c ≤ W) :
    envelope n c W = sizeBound n c W := by
  unfold envelope sizeBound
  rw [max_eq_left (sub_nonneg.mpr hc)]
  have hd : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

lemma score_le_sizeBound (p : WeightedPath) (n : ℕ) (c W : ℝ)
    (hlen : p.edgeCount ≤ n) (hfirst : p.first ≤ 2 * c)
    (hlater : ∀ x ∈ p.later, x ≤ W) :
    p.score ≤ sizeBound n c W := by
  have hp := score_le_envelope p c W hfirst hlater
  by_cases hc : W ≤ c
  · rw [sizeBound_of_W_le n c W hc]
    exact hp.trans (envelope_le_c p.edgeCount c W (edgeCount_pos p) hc)
  · have hc' : c ≤ W := le_of_lt (lt_of_not_ge hc)
    rw [← envelope_eq_sizeBound n c W hc']
    exact hp.trans (envelope_mono p.edgeCount n c W hlen hc')

lemma score_lt_sizeBound (p : WeightedPath) (n : ℕ) (c W : ℝ)
    (hn : 2 ≤ n) (hc : c < W) (hlen : p.edgeCount ≤ n)
    (hfirst : p.first ≤ 2 * c) (hlater : ∀ x ∈ p.later, x < W) :
    p.score < sizeBound n c W := by
  rw [← envelope_eq_sizeBound n c W (le_of_lt hc)]
  by_cases hp : 2 ≤ p.edgeCount
  · exact (score_lt_envelope p c W hfirst hlater hp).trans_le
      (envelope_mono p.edgeCount n c W hlen (le_of_lt hc))
  · have hp1 : p.edgeCount = 1 := by have := edgeCount_pos p; omega
    have hpn : p.edgeCount < n := by omega
    exact (score_le_envelope p c W hfirst (fun x hx => le_of_lt (hlater x hx))).trans_lt
      (envelope_strictMono p.edgeCount n c W hpn hc)

noncomputable def threshold (paths : Finset WeightedPath) (hne : paths.Nonempty) : ℝ :=
  paths.sup' hne WeightedPath.score

lemma score_le_threshold (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (p : WeightedPath) (hp : p ∈ paths) : p.score ≤ threshold paths hne := by
  exact Finset.le_sup' WeightedPath.score hp

lemma threshold_le_sizeBound (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (n : ℕ) (c W : ℝ)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ n)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ W) :
    threshold paths hne ≤ sizeBound n c W := by
  apply Finset.sup'_le hne WeightedPath.score
  intro p hp
  exact score_le_sizeBound p n c W (hlen p hp) (hfirst p hp) (hlater p hp)

lemma threshold_lt_sizeBound (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (n : ℕ) (c W : ℝ) (hn : 2 ≤ n) (hc : c < W)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ n)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x < W) :
    threshold paths hne < sizeBound n c W := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne WeightedPath.score
  change paths.sup' hne WeightedPath.score < _
  rw [hmax]
  exact score_lt_sizeBound p n c W hn hc (hlen p hp) (hfirst p hp) (hlater p hp)

lemma anchor_score (p : WeightedPath) (c : ℝ)
    (hfirst : p.first = 2 * c) (hlater : p.later = []) : p.score = c := by
  simp [WeightedPath.score, WeightedPath.edgeCount, hfirst, hlater]
  ring

lemma anchor_le_threshold (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (c : ℝ) (hanchor : ∃ p ∈ paths, p.first = 2 * c ∧ p.later = []) :
    c ≤ threshold paths hne := by
  obtain ⟨p, hp, hfirst, hlater⟩ := hanchor
  rw [← anchor_score p c hfirst hlater]
  exact score_le_threshold paths hne p hp

/-- The finite averaging part of the manuscript's sharp size bound. -/
theorem sharp_size_bound (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (n : ℕ) (c W : ℝ)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ n)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x < W)
    (hanchor : ∃ p ∈ paths, p.first = 2 * c ∧ p.later = []) :
    c ≤ threshold paths hne ∧ threshold paths hne ≤ sizeBound n c W := by
  exact ⟨anchor_le_threshold paths hne c hanchor,
    threshold_le_sizeBound paths hne n c W hlen hfirst
      (fun p hp x hx => le_of_lt (hlater p hp x hx))⟩

theorem threshold_eq_anchor_of_W_le (paths : Finset WeightedPath)
    (hne : paths.Nonempty) (n : ℕ) (c W : ℝ) (hc : W ≤ c)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ n)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ W)
    (hanchor : ∃ p ∈ paths, p.first = 2 * c ∧ p.later = []) :
    threshold paths hne = c := by
  apply le_antisymm
  · simpa [sizeBound_of_W_le n c W hc] using
      threshold_le_sizeBound paths hne n c W hlen hfirst hlater
  · exact anchor_le_threshold paths hne c hanchor

/-- With two menu levels every allowed path has one edge, so there is
no later-edge hypothesis at all. -/
theorem threshold_eq_anchor_at_one (paths : Finset WeightedPath)
    (hne : paths.Nonempty) (c : ℝ)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ 1)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hanchor : ∃ p ∈ paths, p.first = 2 * c ∧ p.later = []) :
    threshold paths hne = c := by
  have hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ (0 : ℝ) := by
    intro p hp x hx
    have hlenp := hlen p hp
    have hzero : p.later.length = 0 := by
      simp only [WeightedPath.edgeCount] at hlenp
      omega
    have hempty : p.later = [] := List.length_eq_zero_iff.mp hzero
    simp [hempty] at hx
  apply le_antisymm
  · simpa only [sizeBound_one] using
      threshold_le_sizeBound paths hne 1 c 0 hlen hfirst hlater
  · exact anchor_le_threshold paths hne c hanchor

lemma sizeBound_le_max (n : ℕ) (c W : ℝ) : sizeBound n c W ≤ max c W := by
  by_cases hc : W ≤ c
  · simp [sizeBound_of_W_le n c W hc, max_eq_left hc]
  · have hc' : c ≤ W := le_of_lt (lt_of_not_ge hc)
    rw [← envelope_eq_sizeBound n c W hc', max_eq_right hc']
    unfold envelope
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    nlinarith

/-- This is a bound on the path threshold; inactivity additionally requires
the analytic theorem identifying that threshold with inactivity. -/
theorem threshold_le_max (paths : Finset WeightedPath) (hne : paths.Nonempty)
    (n : ℕ) (c W : ℝ)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ n)
    (hfirst : ∀ p ∈ paths, p.first ≤ 2 * c)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ W) :
    threshold paths hne ≤ max c W := by
  exact (threshold_le_sizeBound paths hne n c W hlen hfirst hlater).trans
    (sizeBound_le_max n c W)

lemma uniformBound_mono (k n : ℕ) (W : ℝ) (hkn : k ≤ n) (hW : 0 ≤ W) :
    uniformBound k W ≤ uniformBound n W := by
  have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  unfold uniformBound
  apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hkn') hW]

lemma score_lt_uniformBound (p : WeightedPath) (W : ℝ)
    (hfirst : p.first < W) (hlater : ∀ x ∈ p.later, x ≤ W) :
    p.score < uniformBound p.edgeCount W := by
  have hs := sum_le_length_mul p.later W hlater
  have hd : 0 < (p.edgeCount : ℝ) + 1 := by positivity
  apply (div_lt_div_iff_of_pos_right hd).2
  dsimp [WeightedPath.edgeCount]
  push_cast
  nlinarith

/-- If every edge is strictly below the same ceiling, the finite maximum
has the strict `k W / (k+1)` bound used for proper submenus. -/
theorem threshold_lt_uniformBound (paths : Finset WeightedPath)
    (hne : paths.Nonempty) (k : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hlen : ∀ p ∈ paths, p.edgeCount ≤ k)
    (hfirst : ∀ p ∈ paths, p.first < W)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ W) :
    threshold paths hne < uniformBound k W := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne WeightedPath.score
  change paths.sup' hne WeightedPath.score < _
  rw [hmax]
  exact (score_lt_uniformBound p W (hfirst p hp) (hlater p hp)).trans_le
    (uniformBound_mono p.edgeCount k W (hlen p hp) hW)

/-- A full-path witness above the universal shorter-path bound beats every
shorter path.  No limiting argument about geometric menus is assumed proved. -/
theorem shorter_path_below_full (p full : WeightedPath) (n : ℕ) (W : ℝ)
    (hW : 0 ≤ W) (hlen : p.edgeCount < n)
    (hfirst : p.first < W) (hlater : ∀ x ∈ p.later, x ≤ W)
    (hfull : uniformBound (n - 1) W < full.score) : p.score < full.score := by
  have hlen' : p.edgeCount ≤ n - 1 := by omega
  exact (score_lt_uniformBound p W hfirst hlater).trans_le
    ((uniformBound_mono p.edgeCount (n - 1) W hlen' hW).trans (le_of_lt hfull))

/-- If the full path is the only path of maximal length, the preceding
strict separation makes it the unique maximizing path. -/
theorem unique_maximizer_of_full_gap (paths : Finset WeightedPath)
    (hne : paths.Nonempty) (full : WeightedPath) (n : ℕ) (W : ℝ)
    (hmem : full ∈ paths) (hW : 0 ≤ W)
    (hshort : ∀ p ∈ paths, p ≠ full → p.edgeCount < n)
    (hfirst : ∀ p ∈ paths, p.first < W)
    (hlater : ∀ p ∈ paths, ∀ x ∈ p.later, x ≤ W)
    (hfull : uniformBound (n - 1) W < full.score) :
    threshold paths hne = full.score ∧
      ∀ p ∈ paths, p.score = threshold paths hne → p = full := by
  classical
  have hlt : ∀ p ∈ paths, p ≠ full → p.score < full.score := by
    intro p hp hnep
    exact shorter_path_below_full p full n W hW (hshort p hp hnep)
      (hfirst p hp) (hlater p hp) hfull
  have heq : threshold paths hne = full.score := by
    apply le_antisymm
    · apply Finset.sup'_le hne WeightedPath.score
      intro p hp
      by_cases he : p = full
      · simp [he]
      · exact le_of_lt (hlt p hp he)
    · exact score_le_threshold paths hne full hmem
  refine ⟨heq, ?_⟩
  intro p hp hscore
  by_contra hnep
  have := hlt p hp hnep
  rw [hscore, heq] at this
  exact lt_irrefl _ this

/-! The following construction tests sharpness of the *abstract averaging
inequality*.  These edge weights are not claimed to come from CIR menus. -/

def constantTail (n : ℕ) (c W ε : ℝ) : WeightedPath where
  first := 2 * c
  later := List.replicate (n - 1) (W - ε)

/-- A concrete nonempty instance, including the one-edge boundary case. -/
lemma singleton_anchor_threshold (c W ε : ℝ) :
    threshold {constantTail 1 c W ε} (Finset.singleton_nonempty _) = c := by
  simp [threshold, WeightedPath.score, WeightedPath.edgeCount, constantTail]
  ring

lemma edgeCount_constantTail (n : ℕ) (c W ε : ℝ) (hn : 1 ≤ n) :
    (constantTail n c W ε).edgeCount = n := by
  simp only [WeightedPath.edgeCount, constantTail, List.length_replicate]
  omega

lemma score_constantTail (n : ℕ) (c W ε : ℝ) (hn : 1 ≤ n) :
    (constantTail n c W ε).score = envelope n c W -
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) * ε := by
  unfold WeightedPath.score
  rw [edgeCount_constantTail n c W ε hn]
  simp only [constantTail, List.sum_replicate, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]
  unfold envelope
  ring

lemma constantTail_strict_ceiling (n : ℕ) (c W ε : ℝ) (hε : 0 < ε) :
    ∀ x ∈ (constantTail n c W ε).later, x < W := by
  intro x hx
  have hx' : x = W - ε := List.eq_of_mem_replicate hx
  rw [hx']
  linarith

/-- Every proposed smaller numerical upper bound fails for some abstract
path satisfying all strict later-edge ceilings.  This also covers `n = 1`.
Realizability of these weights by a CIR menu is a separate analytic question. -/
theorem abstract_envelope_sharpness (n : ℕ) (c W L : ℝ) (hn : 1 ≤ n)
    (hL : L < envelope n c W) :
    ∃ p : WeightedPath, p.edgeCount = n ∧ p.first = 2 * c ∧
      (∀ x ∈ p.later, x < W) ∧ L < p.score := by
  let ε := (envelope n c W - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcoeff : (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    linarith
  refine ⟨constantTail n c W ε, edgeCount_constantTail n c W ε hn, rfl,
    constantTail_strict_ceiling n c W ε hε, ?_⟩
  rw [score_constantTail n c W ε hn]
  have hm := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hε)
  dsimp [ε] at hm ⊢
  nlinarith

/-- Optimality of `(n-1)/(n+1)` within the abstract weighted-path class,
not a claim that arbitrary such paths are realized by CIR pair costs. -/
theorem abstract_optimal_coefficient (n : ℕ) (c W K : ℝ) (hn : 1 ≤ n)
    (hc : c < W)
    (hbound : ∀ p : WeightedPath, p.edgeCount ≤ n → p.first ≤ 2 * c →
      (∀ x ∈ p.later, x < W) → p.score ≤ c + K * (W - c)) :
    (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ K := by
  by_contra hK
  have hL : c + K * (W - c) < envelope n c W := by
    rw [envelope_eq_sizeBound n c W (le_of_lt hc)]
    unfold sizeBound
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hc))]
    simpa only [add_comm] using add_lt_add_left
      (mul_lt_mul_of_pos_right (lt_of_not_ge hK) (sub_pos.mpr hc)) c
  obtain ⟨p, hlen, hfirst, hlater, hscore⟩ :=
    abstract_envelope_sharpness n c W (c + K * (W - c)) hn hL
  exact (not_lt_of_ge (hbound p (le_of_eq hlen) (le_of_eq hfirst) hlater)) hscore

/-- Strict later-edge ceilings can approach the envelope arbitrarily
closely in the abstract weighted-path class. -/
theorem constantTail_score_tendsto (n : ℕ) (c W : ℝ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun ε : ℝ => (constantTail n c W ε).score)
      (nhds 0) (nhds (envelope n c W)) := by
  have hf : (fun ε : ℝ => (constantTail n c W ε).score) =
      (fun ε : ℝ => envelope n c W - (((n : ℝ) - 1) / ((n : ℝ) + 1)) * ε) := by
    funext ε
    exact score_constantTail n c W ε hn
  rw [hf]
  have hcont : Continuous
      (fun ε : ℝ => envelope n c W - (((n : ℝ) - 1) / ((n : ℝ) + 1)) * ε) := by
    fun_prop
  simpa using hcont.tendsto (0 : ℝ)

end Switching.SizeBound
