import Switching.PairCost
import Switching.MenuCertificate

/-!
# Sharpness from actual geometric-menu pair integrals

The menu has levels `eta, eta+R, ..., eta+R^n`. All costs below are the
explicit Gamma-density integrals in `PairCost`, not freely assigned edge
weights. Increasing paths are represented by `PathCertificate.CostPath`.
Identifying any path threshold with a stochastic-control inactivity
threshold remains outside this analytic and finite-path development.
-/

noncomputable section

namespace Switching.GeometricMenu

open Filter Set
open scoped Topology

def level (eta R : ℝ) : ℕ → ℝ
  | 0 => eta
  | h + 1 => eta + R ^ (h + 1)

def ceiling (F eta : ℝ) : ℝ := (1 + 1 / F) * eta ^ 2

def pairCost (F eta R : ℝ) (a b : ℕ) : ℝ :=
  PairCost.gammaCost F eta (level eta R a) (level eta R b)

def edge (F eta R : ℝ) (a b : ℕ) : ℝ := 2 * pairCost F eta R a b

theorem level_ge (eta : ℝ) {R : ℝ} (hR : 0 < R) (a : ℕ) :
    eta ≤ level eta R a := by
  cases a with
  | zero => rfl
  | succ a =>
    change eta ≤ eta + R ^ (a + 1)
    have := (pow_pos hR (a + 1)).le
    linarith

theorem level_strictMono (eta : ℝ) {R : ℝ} (hR : 1 < R) :
    StrictMono (level eta R) := by
  intro a b hab
  cases b with
  | zero => omega
  | succ b =>
    cases a with
    | zero => simp only [level]; exact lt_add_of_pos_right _ (pow_pos (by linarith) _)
    | succ a =>
      simp only [level]
      simpa only [add_comm] using add_lt_add_left (pow_lt_pow_right₀ hR hab) eta

theorem ceiling_pos {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    0 < ceiling F eta := by
  unfold ceiling
  have : 0 < F := by linarith
  positivity

theorem edge_lt_ceiling {F eta R : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hR : 1 < R) {a b : ℕ} (hab : a < b) : edge F eta R a b < ceiling F eta :=
  PairCost.twice_gammaCost_lt_paperW hF heta (level_ge eta (by linarith) a)
    (level_strictMono eta hR hab)

private theorem midpoint_atTop (eta : ℝ) (a b : ℕ) (hb : 0 < b) :
    Tendsto (fun R : ℝ => (level eta R a + level eta R b) / 2) atTop atTop := by
  have hp : Tendsto (fun R : ℝ => eta + R ^ b / 2) atTop atTop := by
    simpa only [add_comm] using
      ((tendsto_pow_atTop (Nat.ne_of_gt hb)).atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
        (tendsto_const_nhds (x := eta))
  apply tendsto_atTop_mono' atTop _ hp
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have ha := level_ge eta hR a
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  change eta + R ^ (b + 1) / 2 ≤ (level eta R a + (eta + R ^ (b + 1))) / 2
  linarith

private theorem scaled_sigma_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    Tendsto (fun m : ℝ => 2 * (m - eta) * EdgeCeiling.sigma (ThetaKernel.theta F) eta m)
      atTop (𝓝 (ceiling F eta)) := by
  have hs := (CIRRatio.sigma_properties hF heta).2.2.2
  rw [CIRRatio.sigma_eq_theta hF eta, CIRRatio.ceiling_eq_paperW hF eta] at hs
  exact hs

private theorem edge_eq_scaled {F eta R : ℝ} (hF : 1 < F) (hR : 1 < R)
    {a b : ℕ} (hab : a < b) :
    edge F eta R a b =
      ((level eta R b - level eta R a) / (level eta R a + level eta R b - 2 * eta)) *
        (2 * ((level eta R a + level eta R b) / 2 - eta) *
          EdgeCeiling.sigma (ThetaKernel.theta F) eta ((level eta R a + level eta R b) / 2)) := by
  have ha := level_ge eta (by linarith : 0 < R) a
  have hab' := level_strictMono eta hR hab
  have hd : level eta R a + level eta R b - 2 * eta ≠ 0 := by linarith
  change 2 * PairCost.gammaCost F eta _ _ = _
  rw [PairCost.twice_gammaCost_eq_sigma hF hab' (by linarith)]
  field_simp

/-- Every anchor edge tends to the universal ceiling. -/
theorem anchor_edge_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (b : ℕ) (hb : 0 < b) :
    Tendsto (fun R : ℝ => edge F eta R 0 b) atTop (𝓝 (ceiling F eta)) := by
  have hs := (scaled_sigma_tendsto hF heta).comp (midpoint_atTop eta 0 b hb)
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  rw [edge_eq_scaled hF hR hb]
  have hab := level_strictMono eta hR hb
  have hd : level eta R b - eta ≠ 0 := by simpa only [level] using (sub_pos.mpr hab).ne'
  rw [show level eta R 0 = eta from rfl]
  have hden : eta + level eta R b - 2 * eta = level eta R b - eta := by ring
  rw [hden, div_self hd, one_mul]
  rfl

private theorem consecutive_ratio {eta R : ℝ} (hR : 1 < R) (h : ℕ) :
    (level eta R (h + 2) - level eta R (h + 1)) /
      (level eta R (h + 1) + level eta R (h + 2) - 2 * eta) = (R - 1) / (R + 1) := by
  have hden : level eta R (h + 1) + level eta R (h + 2) - 2 * eta ≠ 0 := by
    have ha := level_ge eta (by linarith : 0 < R) (h + 1)
    have hab := level_strictMono eta hR (show h + 1 < h + 2 by omega)
    linarith
  have hR1 : R + 1 ≠ 0 := by linarith
  apply (div_eq_div_iff hden hR1).2
  simp only [level, pow_succ]
  ring

private theorem ratio_tendsto :
    Tendsto (fun R : ℝ => (R - 1) / (R + 1)) atTop (𝓝 1) := by
  have hz : Tendsto (fun R : ℝ => 2 / (R + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hd : R + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- All consecutive actual Gamma-density edge integrals approach `W`. -/
theorem consecutive_edge_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) (h : ℕ) :
    Tendsto (fun R : ℝ => edge F eta R h (h + 1)) atTop (𝓝 (ceiling F eta)) := by
  cases h with
  | zero => exact anchor_edge_tendsto hF heta 1 (by omega)
  | succ h =>
    have hs := (scaled_sigma_tendsto hF heta).comp (midpoint_atTop eta (h + 1) (h + 2) (by omega))
    have ht := ratio_tendsto.mul hs
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [edge_eq_scaled hF hR (Nat.lt_succ_self _), consecutive_ratio hR h]
    rfl

def fullScore (F eta R : ℝ) (n : ℕ) : ℝ :=
  (∑ h ∈ Finset.range n, edge F eta R h (h + 1)) / ((n : ℝ) + 1)

/-- The path through all `n+1` levels attains the sharp limiting average. -/
theorem fullScore_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) (n : ℕ) :
    Tendsto (fun R : ℝ => fullScore F eta R n) atTop
      (𝓝 (SizeBound.uniformBound n (ceiling F eta))) := by
  have hs := tendsto_finsetSum (Finset.range n)
    (fun h _ => consecutive_edge_tendsto hF heta h)
  have ht := hs.div_const ((n : ℝ) + 1)
  simpa only [fullScore, SizeBound.uniformBound, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] using ht

def anchorMax (F eta R : ℝ) (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  (Finset.Icc 1 n).sup' ⟨1, by simp [hn]⟩ (fun b => pairCost F eta R 0 b)

theorem anchorMax_lt_half_ceiling {F eta R : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R) (n : ℕ) (hn : 1 ≤ n) :
    anchorMax F eta R n hn < ceiling F eta / 2 := by
  obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 1 n)
    ⟨1, by simp [hn]⟩ (fun b => pairCost F eta R 0 b)
  unfold anchorMax
  rw [heq]
  have hweight := edge_lt_ceiling hF heta hR (show 0 < b by
    have := (Finset.mem_Icc.mp hb).1; omega)
  unfold edge at hweight
  linarith

theorem anchorMax_pos {F eta R : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R) (n : ℕ) (hn : 1 ≤ n) :
    0 < anchorMax F eta R n hn := by
  have hab := level_strictMono eta hR (show 0 < 1 by omega)
  have hc : 0 < pairCost F eta R 0 1 :=
    PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta
      hab (by simpa only [level, Nat.zero_add, pow_one] using
        (show eta < (eta + (eta + R)) / 2 by linarith))
  exact hc.trans_le (Finset.le_sup' _ (by simp [hn]))

/-- The actual maximum of the finitely many anchor pair costs tends to `W/2`. -/
theorem anchorMax_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ => anchorMax F eta R n hn) atTop (𝓝 (ceiling F eta / 2)) := by
  have hfirst : Tendsto (fun R : ℝ => pairCost F eta R 0 1) atTop
      (𝓝 (ceiling F eta / 2)) := by
    have ht := (anchor_edge_tendsto hF heta 1 (by omega)).div_const 2
    simpa [edge] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hfirst tendsto_const_nhds
  · exact Eventually.of_forall fun _ => Finset.le_sup' _ (by simp [hn])
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    apply Finset.sup'_le
    intro b hb
    have hweight := edge_lt_ceiling hF heta hR (show 0 < b by
      have := (Finset.mem_Icc.mp hb).1; omega)
    unfold edge at hweight
    linarith

private theorem uniformBound_strictMono (W : ℝ) (hW : 0 < W) {k n : ℕ} (hkn : k < n) :
    SizeBound.uniformBound k W < SizeBound.uniformBound n W := by
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  unfold SizeBound.uniformBound
  apply (div_lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)
    (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith [mul_pos (sub_pos.mpr hkn') hW]

theorem eventually_fullScore_gap {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop, SizeBound.uniformBound (n - 1) (ceiling F eta) < fullScore F eta R n := by
  exact (tendsto_order.mp (fullScore_tendsto hF heta n)).1 _
    (uniformBound_strictMono _ (ceiling_pos hF heta) (by omega))

/-- The full consecutive path is a genuine anchored increasing `CostPath`. -/
theorem fullCostPath (F eta R : ℝ) (n : ℕ) :
    PathCertificate.CostPath (pairCost F eta R) n n
      (∑ h ∈ Finset.range n, pairCost F eta R h (h + 1)) := by
  induction n with
  | zero => simpa using PathCertificate.CostPath.zero (c := pairCost F eta R)
  | succ n ih =>
    simpa only [Finset.sum_range_succ] using
      PathCertificate.CostPath.step (Nat.lt_succ_self n) ih

theorem fullScore_eq (F eta R : ℝ) (n : ℕ) :
    fullScore F eta R n =
      2 * (∑ h ∈ Finset.range n, pairCost F eta R h (h + 1)) / ((n : ℝ) + 1) := by
  simp only [fullScore, edge, Finset.mul_sum]

theorem costPath_sum_le {F eta R : ℝ} (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    {b k : ℕ} {s : ℝ} (hp : PathCertificate.CostPath (pairCost F eta R) b k s) :
    2 * s ≤ (k : ℝ) * ceiling F eta := by
  induction hp with
  | zero => simp
  | @step a b k s hab hp ih =>
    have he := edge_lt_ceiling hF heta hR hab
    unfold edge at he
    push_cast
    linarith

theorem costPath_score_lt {F eta R : ℝ} (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    {b k : ℕ} {s : ℝ} (hp : PathCertificate.CostPath (pairCost F eta R) b k s)
    (hk : 0 < k) :
    2 * s / ((k : ℝ) + 1) < SizeBound.uniformBound k (ceiling F eta) := by
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (k : ℝ) + 1)).2
  cases hp with
  | zero => omega
  | @step a b k s hab hp =>
    have hs := costPath_sum_le hF heta hR hp
    have he := edge_lt_ceiling hF heta hR hab
    unfold edge at he
    push_cast
    linarith

/-- For all large `R`, the full actual path beats every shorter nonempty
increasing path, without any assumed finite enumeration of paths. -/
theorem eventually_shorter_paths_below_full {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop, ∀ b k s,
      PathCertificate.CostPath (pairCost F eta R) b k s → 0 < k → k < n →
      2 * s / ((k : ℝ) + 1) < fullScore F eta R n := by
  filter_upwards [eventually_fullScore_gap hF heta n hn, eventually_gt_atTop (1 : ℝ)]
    with R hgap hR
  intro b k s hp hk hkn
  exact (costPath_score_lt hF heta hR hp hk).trans_le
    ((SizeBound.uniformBound_mono k (n - 1) _ (by omega) (ceiling_pos hF heta).le).trans hgap.le)

/-- A path with endpoint equal to its edge count must visit every intervening
index; its cost sum is the consecutive sum. -/
theorem costPath_full_length {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hp : PathCertificate.CostPath c b k s) (hkb : k = b) :
    s = ∑ h ∈ Finset.range b, c h (h + 1) := by
  induction hp with
  | zero => simp
  | @step a b k s hab hp ih =>
    have hka := hp.length_le_end
    have hak : a = k := by omega
    subst a
    have hb : b = k + 1 := hkb.symm
    subst b
    rw [ih rfl, Finset.sum_range_succ]

/-! A finite enumeration is constructed next. Its maximum is a path
functional of the explicit costs; no control-value interpretation is assumed. -/

def endpointPaths (c : ℕ → ℕ → ℝ) : ℕ → Finset (ℕ × ℝ)
  | 0 => {(0, 0)}
  | b + 1 => Finset.univ.biUnion (fun a : Fin (b + 1) =>
      (endpointPaths c a.val).image (fun ks => (ks.1 + 1, ks.2 + c a.val (b + 1))))
termination_by b => b
decreasing_by exact a.isLt

theorem mem_endpointPaths_iff (c : ℕ → ℕ → ℝ) (b k : ℕ) (s : ℝ) :
    (k, s) ∈ endpointPaths c b ↔ PathCertificate.CostPath c b k s := by
  induction b using Nat.strong_induction_on generalizing k s with
  | h b ih =>
    cases b with
    | zero =>
      constructor
      · intro hm
        have he : (k, s) = (0, 0) := by simpa [endpointPaths] using hm
        cases he
        exact PathCertificate.CostPath.zero
      · intro hp
        cases hp with
        | zero => simp [endpointPaths]
        | step hab _ => omega
    | succ b =>
      rw [endpointPaths]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨k', s'⟩, hmem, heq⟩
        have hp := (ih a.val a.isLt k' s').1 hmem
        have hstep := PathCertificate.CostPath.step a.isLt hp
        cases heq
        exact hstep
      · intro hp
        cases hp with
        | @step a _ k' s' hab hp =>
          exact ⟨⟨a, hab⟩, (k', s'), (ih a hab k' s').2 hp, rfl⟩

def allPaths (c : ℕ → ℕ → ℝ) (n : ℕ) : Finset (ℕ × ℕ × ℝ) :=
  Finset.univ.biUnion (fun b : Fin (n + 1) =>
    (endpointPaths c b.val).image (fun ks => (b.val, ks)))

theorem mem_allPaths_iff (c : ℕ → ℕ → ℝ) (n b k : ℕ) (s : ℝ) :
    (b, k, s) ∈ allPaths c n ↔ b ≤ n ∧ PathCertificate.CostPath c b k s := by
  simp only [allPaths, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨b', ⟨k', s'⟩, hmem, heq⟩
    cases heq
    exact ⟨by omega, (mem_endpointPaths_iff c b' k s).1 hmem⟩
  · rintro ⟨hb, hp⟩
    exact ⟨⟨b, by omega⟩, (k, s), (mem_endpointPaths_iff c b k s).2 hp, rfl⟩

theorem allPaths_nonempty (c : ℕ → ℕ → ℝ) (n : ℕ) : (allPaths c n).Nonempty :=
  ⟨(0, 0, 0), (mem_allPaths_iff c n 0 0 0).2 ⟨Nat.zero_le n, PathCertificate.CostPath.zero⟩⟩

def recordScore (p : ℕ × ℕ × ℝ) : ℝ := 2 * p.2.2 / ((p.2.1 : ℝ) + 1)

/-- The actual finite maximum over all anchored increasing path records,
including the zero-edge path with value zero. -/
def pathThreshold (F eta R : ℝ) (n : ℕ) : ℝ :=
  (allPaths (pairCost F eta R) n).sup' (allPaths_nonempty _ n) recordScore

theorem costPath_score_le {F eta R : ℝ} (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    {b k : ℕ} {s : ℝ} (hp : PathCertificate.CostPath (pairCost F eta R) b k s) :
    2 * s / ((k : ℝ) + 1) ≤ SizeBound.uniformBound k (ceiling F eta) :=
  (div_le_div_iff_of_pos_right (by positivity : 0 < (k : ℝ) + 1)).2
    (costPath_sum_le hF heta hR hp)

theorem fullScore_le_pathThreshold (F eta R : ℝ) (n : ℕ) :
    fullScore F eta R n ≤ pathThreshold F eta R n := by
  rw [fullScore_eq]
  exact Finset.le_sup' recordScore ((mem_allPaths_iff _ n n n _).2
    ⟨le_rfl, fullCostPath F eta R n⟩)

theorem pathThreshold_le_uniformBound {F eta R : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R) (n : ℕ) :
    pathThreshold F eta R n ≤ SizeBound.uniformBound n (ceiling F eta) := by
  apply Finset.sup'_le
  rintro ⟨b, k, s⟩ hmem
  obtain ⟨hb, hp⟩ := (mem_allPaths_iff _ n b k s).1 hmem
  exact (costPath_score_le hF heta hR hp).trans
    (SizeBound.uniformBound_mono k n _ (hp.length_le_end.trans hb) (ceiling_pos hF heta).le)

/-- Sharpness is now proved for the actual finite path maximum of the
Gamma-density pair costs, with its path enumeration constructed above. -/
theorem pathThreshold_tendsto {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) (n : ℕ) :
    Tendsto (fun R : ℝ => pathThreshold F eta R n) atTop
      (𝓝 (SizeBound.uniformBound n (ceiling F eta))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (fullScore_tendsto hF heta n)
    tendsto_const_nhds (Eventually.of_forall fun R => fullScore_le_pathThreshold F eta R n)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  exact pathThreshold_le_uniformBound hF heta hR n

private theorem pathScore_eq_full_of_length {F eta R : ℝ} {n b k : ℕ} {s : ℝ}
    (hp : PathCertificate.CostPath (pairCost F eta R) b k s) (hb : b ≤ n) (hk : k = n) :
    2 * s / ((k : ℝ) + 1) = fullScore F eta R n := by
  have hlen := hp.length_le_end
  have hbn : b = n := by omega
  subst b
  subst k
  rw [costPath_full_length hp rfl, fullScore_eq]

theorem eventually_pathThreshold_eq_full {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop, pathThreshold F eta R n = fullScore F eta R n := by
  filter_upwards [eventually_fullScore_gap hF heta n hn, eventually_gt_atTop (1 : ℝ)]
    with R hgap hR
  apply le_antisymm _ (fullScore_le_pathThreshold F eta R n)
  apply Finset.sup'_le
  rintro ⟨b, k, s⟩ hmem
  obtain ⟨hb, hp⟩ := (mem_allPaths_iff _ n b k s).1 hmem
  by_cases hk : k = n
  · exact (pathScore_eq_full_of_length hp hb hk).le
  · have hkn : k ≤ n - 1 := by have := hp.length_le_end; omega
    exact (costPath_score_le hF heta hR hp).trans
      ((SizeBound.uniformBound_mono k (n - 1) _ hkn (ceiling_pos hF heta).le).trans hgap.le)

/-- Every maximizing path eventually has all `n` edges and the consecutive
sum. The maximal-length lemma forces all intermediate indices, rather than
assuming that the full path is the sole path with this length. -/
theorem eventually_unique_full_path {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop, ∀ b k s,
      b ≤ n → PathCertificate.CostPath (pairCost F eta R) b k s →
      (2 * s / ((k : ℝ) + 1) = pathThreshold F eta R n ↔
        b = n ∧ k = n ∧ s = ∑ h ∈ Finset.range n, pairCost F eta R h (h + 1)) := by
  filter_upwards [eventually_fullScore_gap hF heta n hn, eventually_gt_atTop (1 : ℝ),
    eventually_pathThreshold_eq_full hF heta n hn] with R hgap hR hthreshold
  intro b k s hb hp
  constructor
  · intro hscore
    have hlen := hp.length_le_end
    have hkn : k = n := by
      by_contra hne
      have hk : k ≤ n - 1 := by omega
      have hlt := (costPath_score_le hF heta hR hp).trans_lt
        ((SizeBound.uniformBound_mono k (n - 1) _ hk (ceiling_pos hF heta).le).trans_lt hgap)
      rw [hscore, hthreshold] at hlt
      exact (lt_irrefl _) hlt
    have hbn : b = n := by omega
    exact ⟨hbn, hkn, by simpa only [hbn] using costPath_full_length hp (by omega)⟩
  · rintro ⟨_, hk, _⟩
    rw [hthreshold]
    exact pathScore_eq_full_of_length hp hb hk

/-- No smaller coefficient can bound the actual geometric-menu family.
The premise concerns the explicitly enumerated path threshold, and makes
no identification with stochastic-control values. -/
theorem optimal_size_coefficient {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (n : ℕ) (hn : 1 ≤ n) (K : ℝ)
    (hbound : ∀ R : ℝ, 1 < R → pathThreshold F eta R n ≤
      anchorMax F eta R n hn + K * (ceiling F eta - anchorMax F eta R n hn)) :
    ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ K := by
  have hanchor := anchorMax_tendsto hF heta n hn
  have hright := hanchor.add ((tendsto_const_nhds (x := K)).mul
    ((tendsto_const_nhds (x := ceiling F eta)).sub hanchor))
  have hlim : SizeBound.uniformBound n (ceiling F eta) ≤
      ceiling F eta / 2 + K * (ceiling F eta - ceiling F eta / 2) := by
    apply le_of_tendsto_of_tendsto (pathThreshold_tendsto hF heta n) hright
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact hbound R hR
  have hW := ceiling_pos hF heta
  unfold SizeBound.uniformBound at hlim
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hm := (div_le_iff₀ hd).1 hlim
  apply (div_le_iff₀ hd).2
  nlinarith [mul_pos hW hd]

/-- The same optimal coefficient statement with exactly the positive-part
form used in the manuscript's size bound. -/
theorem optimal_size_coefficient_positivePart {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (n : ℕ) (hn : 1 ≤ n) (K : ℝ)
    (hbound : ∀ R : ℝ, 1 < R → pathThreshold F eta R n ≤
      anchorMax F eta R n hn + K * max (ceiling F eta - anchorMax F eta R n hn) 0) :
    ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ K := by
  apply optimal_size_coefficient hF heta n hn K
  intro R hR
  have hc := anchorMax_lt_half_ceiling hF heta hR n hn
  have hW := ceiling_pos hF heta
  have hnonneg : 0 ≤ ceiling F eta - anchorMax F eta R n hn := by linarith
  simpa only [max_eq_left hnonneg] using hbound R hR

end Switching.GeometricMenu
