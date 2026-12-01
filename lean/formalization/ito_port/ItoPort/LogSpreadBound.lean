import Switching.PathCycle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Logarithmic spread bounds for actual CIR pair-cost paths

The analytic inputs are the proved Gamma-normalized pair-cost identity and
the proved CIR sigma ceiling. Concavity of tanh is derived here from its
derivative; it is not an additional hypothesis. The menu theorems establish
strictly positive logarithm arguments from the low-premium assumption. The
edge count includes the first anchor edge. The final theorems prove the
finite-max envelope and the small-spread equality for the actual finite
Gamma-cost threshold. These are deterministic analytic threshold results.
-/

noncomputable section
namespace ItoPort.LogSpreadBound

open Set Filter Switching
open scoped BigOperators Topology

/-- The derivative needed for the concavity argument. -/
theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  simp only [← pow_two, Real.cosh_sq_sub_sinh_sq] at h
  convert h using 1
  ext t
  exact Real.tanh_eq_sinh_div_cosh t

theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

/-- Tanh is concave on the nonnegative half-line, including zero. -/
theorem tanh_concaveOn : ConcaveOn ℝ (Ici 0) Real.tanh := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_tanh x).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(hasDerivAt_tanh x).deriv, (hasDerivAt_tanh y).deriv]
  have hx0 : 0 ≤ x := interior_subset hx
  have hy0 : 0 ≤ y := interior_subset hy
  apply div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (Real.cosh_pos x))
  exact pow_le_pow_left₀ (Real.cosh_pos x).le
    (Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hx0, abs_of_nonneg hy0] using hxy)) 2

theorem tanh_eq_exp_two_mul (t : ℝ) :
    Real.tanh t = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  rw [Real.tanh_eq, show 2 * t = t + t by ring, Real.exp_add, Real.exp_neg]
  field_simp

/-- The log-coordinate form of the exact endpoint ratio. -/
theorem tanh_half_log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.tanh (Real.log (y / x) / 2) = (y - x) / (y + x) := by
  rw [tanh_eq_exp_two_mul, show 2 * (Real.log (y / x) / 2) = Real.log (y / x) by ring,
    Real.exp_log (div_pos hy hx)]
  field_simp

/-- A genuine pair-cost edge has the strict logarithmic ceiling. -/
theorem pair_edge_lt_log_ceiling {F eta x y : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hx : eta < x) (hxy : x < y) :
    2 * PairCost.gammaCost F eta x y <
      ((1 + 1 / F) * eta ^ 2) *
        Real.tanh (Real.log ((y - eta) / (x - eta)) / 2) := by
  have hm : eta < (x + y) / 2 := by linarith
  rw [PairCost.twice_gammaCost_eq_sigma hF hxy hm,
    tanh_half_log_ratio (sub_pos.mpr hx) (by linarith)]
  have hs := mul_lt_mul_of_pos_left (ThetaKernel.sigma_lt hF heta hm) (sub_pos.mpr hxy)
  refine hs.trans_eq ?_
  rw [← CIRRatio.ceiling_eq_paperW hF eta]
  have hk := (ThetaKernel.tangent_coefficient_pos hF).ne'
  have hd : (x + y) / 2 - eta ≠ 0 := (sub_pos.mpr hm).ne'
  have hsum : y - eta + (x - eta) ≠ 0 := by linarith
  field_simp
  ring_nf
  field_simp [show y + x - eta * 2 ≠ 0 by linarith]
  ring

/-- Finite Jensen, with the input sum bounded by a prescribed spread. -/
theorem sum_tanh_half_le {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) {U : ℝ} (hU : (∑ i, d i) ≤ U) :
    (∑ i, Real.tanh (d i / 2)) ≤ (n : ℝ) * Real.tanh (U / (2 * n)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj := tanh_concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun i => d i / 2)
    (fun _ _ => inv_nonneg.mpr hnR.le)
    (by simp [ne_of_gt hnR]) (fun i _ => div_nonneg (hd i) (by norm_num))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have havg : (n : ℝ)⁻¹ * (∑ i, d i / 2) ≤ U / (2 * n) := by
    rw [← Finset.sum_div]
    calc
      _ = (∑ i, d i) / (2 * n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hU (by positivity)
  have hj' := hj.trans (tanh_strictMono.monotone havg)
  have := mul_le_mul_of_nonneg_left hj' hnR.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] using this

/-- Consecutive logarithmic differences telescope exactly. -/
theorem sum_log_increments (z : ℕ → ℝ) (eta : ℝ) (n : ℕ) :
    (∑ i : Fin n, (Real.log (z (i.val + 1) - eta) - Real.log (z i.val - eta))) =
      Real.log (z n - eta) - Real.log (z 0 - eta) := by
  rw [show (∑ i : Fin n, (Real.log (z (i.val + 1) - eta) - Real.log (z i.val - eta))) =
      ∑ i ∈ Finset.range n, (Real.log (z (i + 1) - eta) - Real.log (z i - eta)) from
    Fin.sum_univ_eq_sum_range (fun i => Real.log (z (i + 1) - eta) - Real.log (z i - eta)) n]
  exact Finset.sum_range_sub (fun i => Real.log (z i - eta)) n

/-- All actual later-edge weights together obey the strict Jensen ceiling.
The endpoint bounds supply the full logarithmic spread, not an assumed sum bound. -/
theorem later_sum_lt_log_envelope {F eta a b : ℝ} {n : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hn : 0 < n)
    (z : ℕ → ℝ) (ha : eta < a)
    (hz : ∀ i, i ≤ n → a ≤ z i ∧ z i ≤ b)
    (hstep : ∀ i, i < n → z i < z (i + 1)) :
    (∑ i : Fin n, 2 * PairCost.gammaCost F eta (z i.val) (z (i.val + 1))) <
      (n : ℝ) * GeometricMenu.ceiling F eta *
        Real.tanh (Real.log ((b - eta) / (a - eta)) / (2 * n)) := by
  let d : Fin n → ℝ := fun i => Real.log (z (i.val + 1) - eta) -
    Real.log (z i.val - eta)
  have hp (i : ℕ) (hi : i ≤ n) : 0 < z i - eta := by
    have := (hz i hi).1
    linarith
  have hd (i : Fin n) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    exact Real.log_le_log (hp i.val i.isLt.le)
      (sub_le_sub_right (hstep i.val i.isLt).le eta)
  have hb : 0 < b - eta := (hp n le_rfl).trans_le (sub_le_sub_right (hz n le_rfl).2 eta)
  have hsum : (∑ i, d i) ≤ Real.log ((b - eta) / (a - eta)) := by
    rw [Real.log_div hb.ne' (sub_pos.mpr ha).ne']
    change (∑ i : Fin n, (Real.log (z (i.val + 1) - eta) - Real.log (z i.val - eta))) ≤ _
    rw [sum_log_increments]
    exact sub_le_sub (Real.log_le_log (hp n le_rfl) (sub_le_sub_right (hz n le_rfl).2 eta))
      (Real.log_le_log (sub_pos.mpr ha) (sub_le_sub_right (hz 0 (Nat.zero_le n)).1 eta))
  have he (i : Fin n) : 2 * PairCost.gammaCost F eta (z i.val) (z (i.val + 1)) <
      GeometricMenu.ceiling F eta * Real.tanh (d i / 2) := by
    have h := pair_edge_lt_log_ceiling hF heta (by linarith [hp i.val i.isLt.le])
      (hstep i.val i.isLt)
    rw [Real.log_div (hp (i.val + 1) (Nat.succ_le_of_lt i.isLt)).ne'
      (hp i.val i.isLt.le).ne'] at h
    exact h
  have hW : 0 ≤ GeometricMenu.ceiling F eta := by
    dsimp [GeometricMenu.ceiling]
    have : 0 < F := by linarith
    positivity
  calc
    _ < ∑ i : Fin n, GeometricMenu.ceiling F eta * Real.tanh (d i / 2) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => he i)
    _ = GeometricMenu.ceiling F eta * ∑ i : Fin n, Real.tanh (d i / 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ GeometricMenu.ceiling F eta *
        ((n : ℝ) * Real.tanh (Real.log ((b - eta) / (a - eta)) / (2 * n))) :=
      mul_le_mul_of_nonneg_left (sum_tanh_half_le hn d hd hsum) hW
    _ = _ := by ring

/-- The artanh rearrangement, with all positivity conditions obtained or explicit. -/
theorem length_lt_of_tanh_bound {n : ℕ} (hn : 0 < n) {c W U : ℝ}
    (hc : 0 < c) (hW : 0 < W)
    (hbound : (n : ℝ) * c < (n : ℝ) * W * Real.tanh (U / (2 * n))) :
    c < W ∧ (n : ℝ) + 1 < 1 + U / (2 * Real.artanh (c / W)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hct : c < W * Real.tanh (U / (2 * n)) := by nlinarith
  have hcw : c < W := hct.trans (by nlinarith [Real.tanh_lt_one (U / (2 * n))])
  have hratio : 0 < c / W := div_pos hc hW
  have hratio1 : c / W < 1 := (div_lt_one hW).mpr hcw
  have ha : 0 < Real.artanh (c / W) := Real.artanh_pos ⟨hratio, hratio1⟩
  have ht : Real.artanh (c / W) < U / (2 * n) := by
    apply tanh_strictMono.lt_iff_lt.mp
    rw [Real.tanh_artanh ⟨by linarith, hratio1⟩]
    exact (div_lt_iff₀ hW).mpr (by nlinarith)
  have hu := (lt_div_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp ht
  have hnlt : (n : ℝ) < U / (2 * Real.artanh (c / W)) :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  exact ⟨hcw, by linarith⟩

/-- The manuscript's score of a path with `K` increasing edges. -/
def pathScore (F eta : ℝ) (z : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ i ∈ Finset.range K, 2 * PairCost.gammaCost F eta (z i) (z (i + 1))) /
    ((K : ℝ) + 1)

/-- The strict path envelope, with `n` later edges and one anchor edge. -/
theorem pathScore_lt_log_envelope {F eta a b c : ℝ} {n : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hn : 0 < n)
    (z : ℕ → ℝ) (ha : eta < a)
    (hz : ∀ i, 1 ≤ i → i ≤ n + 1 → a ≤ z i ∧ z i ≤ b)
    (hstep : ∀ i, i < n + 1 → z i < z (i + 1))
    (hfirst : 2 * PairCost.gammaCost F eta (z 0) (z 1) ≤ 2 * c) :
    pathScore F eta z (n + 1) <
      (2 * c + (n : ℝ) * GeometricMenu.ceiling F eta *
        Real.tanh (Real.log ((b - eta) / (a - eta)) / (2 * n))) / ((n : ℝ) + 2) := by
  have ht := later_sum_lt_log_envelope hF heta hn (fun i => z (i + 1)) ha
    (fun i hi => hz (i + 1) (by omega) (by omega))
    (fun i hi => hstep (i + 1) (by omega))
  have hs := Fin.sum_univ_eq_sum_range
    (fun i => 2 * PairCost.gammaCost F eta (z (i + 1)) (z (i + 1 + 1))) n
  rw [hs] at ht
  unfold pathScore
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, zero_add]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 2)).mpr
  linarith

/-- A path above its anchor bound must satisfy the manuscript's strict length bound. -/
theorem path_length_lt {F eta a b c : ℝ} {n : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hn : 0 < n)
    (z : ℕ → ℝ) (ha : eta < a)
    (hz : ∀ i, 1 ≤ i → i ≤ n + 1 → a ≤ z i ∧ z i ≤ b)
    (hstep : ∀ i, i < n + 1 → z i < z (i + 1))
    (hfirst : 2 * PairCost.gammaCost F eta (z 0) (z 1) ≤ 2 * c)
    (hc : 0 < c) (hscore : c < pathScore F eta z (n + 1)) :
    c < GeometricMenu.ceiling F eta ∧
      (n : ℝ) + 1 < 1 + Real.log ((b - eta) / (a - eta)) /
        (2 * Real.artanh (c / GeometricMenu.ceiling F eta)) := by
  have h := hscore.trans (pathScore_lt_log_envelope hF heta hn z ha hz hstep hfirst)
  have hnum := (lt_div_iff₀ (show 0 < (n : ℝ) + 2 by positivity)).mp h
  have hW : 0 < GeometricMenu.ceiling F eta := by
    dsimp [GeometricMenu.ceiling]
    have : 0 < F := by linarith
    positivity
  exact length_lt_of_tanh_bound hn hc hW (by nlinarith)

/-- The actual maximum of anchor pair costs; the menu is nonempty above the anchor. -/
def anchorMax (F eta : ℝ) (level : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) : ℝ :=
  (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun j => PairCost.gammaCost F eta (level 0) (level j))

theorem anchorCost_le_anchorMax (F eta : ℝ) (level : ℕ → ℝ)
    (N : ℕ) (hN : 1 ≤ N) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    PairCost.gammaCost F eta (level 0) (level j) ≤ anchorMax F eta level N hN :=
  Finset.le_sup' (fun j => PairCost.gammaCost F eta (level 0) (level j))
    (Finset.mem_Icc.mpr ⟨hj, hjN⟩)

theorem anchorMax_pos {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) :
    0 < anchorMax F eta level N hN := by
  have hc : 0 < PairCost.gammaCost F eta (level 0) (level 1) :=
    PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      hF heta (horder 0 1 (by omega) hN) hpremium
  exact hc.trans_le (anchorCost_le_anchorMax F eta level N hN le_rfl hN)

/-- A strictly increasing finite vertex sequence is monotone within its bounds. -/
theorem vertex_mono {v : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ i, i < K → v i < v (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ K) : v i ≤ v j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (hstep j (by omega)).le

/-- The concrete menu hypotheses give the later-edge interval and the first-edge bound. -/
theorem menu_path_bounds {F eta : ℝ} {level : ℕ → ℝ} {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (v : ℕ → ℕ) (hv0 : v 0 = 0)
    (hstep : ∀ i, i < K → v i < v (i + 1))
    (hbound : ∀ i, i ≤ K → v i ≤ N) :
    eta < level 1 ∧
      (∀ i, 1 ≤ i → i ≤ K → level 1 ≤ level (v i) ∧ level (v i) ≤ level N) ∧
      (∀ i, i < K → level (v i) < level (v (i + 1))) ∧
      2 * PairCost.gammaCost F eta (level (v 0)) (level (v 1)) ≤
        2 * anchorMax F eta level N hN := by
  have h1 : 1 ≤ v 1 := by
    have h := hstep 0 (by omega)
    rw [zero_add, hv0] at h
    omega
  have hlev1 : eta < level 1 := by have := horder 0 1 (by omega) hN; linarith
  refine ⟨hlev1, ?_, ?_, ?_⟩
  · intro i hi hiK
    have hvi : 1 ≤ v i := h1.trans (vertex_mono hstep hi hiK)
    have hviN := hbound i hiK
    constructor
    · rcases eq_or_lt_of_le hvi with he | he
      · rw [← he]
      · exact (horder 1 (v i) he hviN).le
    · rcases eq_or_lt_of_le hviN with he | he
      · rw [he]
      · exact (horder (v i) N he le_rfl).le
  · intro i hi
    exact horder _ _ (hstep i hi) (hbound (i + 1) (by omega))
  · rw [hv0]
    exact mul_le_mul_of_nonneg_left
      (anchorCost_le_anchorMax F eta level N hN h1 (hbound 1 hK)) (by norm_num)

/-- Proposition `prop:logspread`: actual pair-cost paths in a bounded menu.
No edge ceiling, concavity, or logarithmic sum bound is assumed. -/
theorem menu_path_length_lt {F eta : ℝ} {level : ℕ → ℝ} {N K : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (v : ℕ → ℕ) (hv0 : v 0 = 0)
    (hstep : ∀ i, i < K → v i < v (i + 1))
    (hbound : ∀ i, i ≤ K → v i ≤ N)
    (hscore : anchorMax F eta level N hN < pathScore F eta (fun i => level (v i)) K) :
    0 < anchorMax F eta level N hN ∧
      anchorMax F eta level N hN < GeometricMenu.ceiling F eta ∧
      (K : ℝ) < 1 + Real.log ((level N - eta) / (level 1 - eta)) /
        (2 * Real.artanh (anchorMax F eta level N hN / GeometricMenu.ceiling F eta)) := by
  obtain ⟨ha, hz, hs, hf⟩ := menu_path_bounds (F := F) hN (by omega : 1 ≤ K)
    horder hpremium v hv0 hstep hbound
  have hc := anchorMax_pos hN hF heta horder hpremium
  have hKn : K - 1 + 1 = K := by omega
  have h := path_length_lt hF heta (show 0 < K - 1 by omega)
    (fun i => level (v i)) ha (by simpa only [hKn] using hz)
    (by simpa only [hKn] using hs) hf hc (by simpa only [hKn] using hscore)
  refine ⟨hc, h.1, ?_⟩
  simpa only [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one, sub_add_cancel] using h.2

/-- The menu's logarithmic spread starts at level one, after the anchor edge. -/
def logSpread (eta : ℝ) (level : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log ((level N - eta) / (level 1 - eta))

/-- The length-specific envelope in the supplement, used only for `K ≥ 2`. -/
def logEnvelope (K : ℕ) (c W U : ℝ) : ℝ :=
  (2 * c + ((K : ℝ) - 1) * W * Real.tanh (U / (2 * ((K : ℝ) - 1)))) /
    ((K : ℝ) + 1)

theorem menu_path_score_lt_logEnvelope {F eta : ℝ} {level : ℕ → ℝ} {N K : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (v : ℕ → ℕ) (hv0 : v 0 = 0)
    (hstep : ∀ i, i < K → v i < v (i + 1))
    (hbound : ∀ i, i ≤ K → v i ≤ N) :
    pathScore F eta (fun i => level (v i)) K <
      logEnvelope K (anchorMax F eta level N hN) (GeometricMenu.ceiling F eta)
        (logSpread eta level N) := by
  obtain ⟨ha, hz, hs, hf⟩ := menu_path_bounds (F := F) hN (by omega : 1 ≤ K)
    horder hpremium v hv0 hstep hbound
  have hKn : K - 1 + 1 = K := by omega
  have h := pathScore_lt_log_envelope hF heta (show 0 < K - 1 by omega)
    (fun i => level (v i)) ha (by simpa only [hKn] using hz)
    (by simpa only [hKn] using hs) hf
  simpa only [hKn, Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one,
    logEnvelope, logSpread, show (K : ℝ) - 1 + 2 = K + 1 by ring] using h

/-- Zero-edge and one-edge paths do not beat an anchor-cost upper bound. -/
theorem short_costPath_score_le {c : ℕ → ℕ → ℝ} {C : ℝ} {N b K : ℕ} {s : ℝ}
    (hC : 0 ≤ C) (hfirst : ∀ j, 1 ≤ j → j ≤ N → c 0 j ≤ C)
    (hb : b ≤ N) (hp : PathCertificate.CostPath c b K s) (hK : K ≤ 1) :
    2 * s / ((K : ℝ) + 1) ≤ C := by
  cases hp with
  | zero => simpa using hC
  | @step a b k s hab hp =>
    have hk : k = 0 := by omega
    subst k
    cases hp
    convert hfirst b (by omega) hb using 1
    norm_num

/-- The actual inductive cost-path record inherits the strict log envelope. -/
theorem costPath_score_lt_logEnvelope {F eta : ℝ} {level : ℕ → ℝ}
    {N b K : ℕ} {s : ℝ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hb : b ≤ N)
    (hp : PathCertificate.CostPath (FiniteMenuThreshold.costs F eta level) b K s) :
    2 * s / ((K : ℝ) + 1) <
      logEnvelope K (anchorMax F eta level N hN) (GeometricMenu.ceiling F eta)
        (logSpread eta level N) := by
  obtain ⟨v, hv0, _, hstep, hbound, hsum⟩ := PathCycle.vertices_of_costPath hp
  have h := menu_path_score_lt_logEnvelope hN hK hF heta horder hpremium v hv0 hstep
    (fun i hi => (hbound i hi).trans hb)
  have he : pathScore F eta (fun i => level (v i)) K = 2 * s / ((K : ℝ) + 1) := by
    unfold pathScore
    rw [← Finset.mul_sum]
    change 2 * (∑ i ∈ Finset.range K, FiniteMenuThreshold.costs F eta level (v i) (v (i + 1))) /
      ((K : ℝ) + 1) = _
    rw [hsum]
  rwa [he] at h

/-- The main strict length bound also applies directly to the finite threshold's path records. -/
theorem costPath_length_lt {F eta : ℝ} {level : ℕ → ℝ}
    {N b K : ℕ} {s : ℝ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hb : b ≤ N)
    (hp : PathCertificate.CostPath (FiniteMenuThreshold.costs F eta level) b K s)
    (hscore : anchorMax F eta level N hN < 2 * s / ((K : ℝ) + 1)) :
    0 < anchorMax F eta level N hN ∧
      anchorMax F eta level N hN < GeometricMenu.ceiling F eta ∧
      (K : ℝ) < 1 + logSpread eta level N /
        (2 * Real.artanh (anchorMax F eta level N hN / GeometricMenu.ceiling F eta)) := by
  obtain ⟨v, hv0, _, hstep, hbound, hsum⟩ := PathCycle.vertices_of_costPath hp
  apply menu_path_length_lt hN hK hF heta horder hpremium v hv0 hstep
    (fun i hi => (hbound i hi).trans hb)
  unfold pathScore
  rw [← Finset.mul_sum]
  change anchorMax F eta level N hN <
    2 * (∑ i ∈ Finset.range K, FiniteMenuThreshold.costs F eta level (v i) (v (i + 1))) /
      ((K : ℝ) + 1)
  rwa [hsum]

/-- A genuine finite maximum of the length-specific Jensen envelopes. -/
def finiteLogBound (N : ℕ) (hN : 2 ≤ N) (c W U : ℝ) : ℝ :=
  max c ((Finset.Icc 2 N).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun K => logEnvelope K c W U))

/-- The supplement's finite-menu log-spread upper bound for the actual threshold. -/
theorem gammaThreshold_le_finiteLogBound {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) :
    FiniteMenuThreshold.gammaThreshold F eta level N ≤
      finiteLogBound N hN (anchorMax F eta level N (by omega))
        (GeometricMenu.ceiling F eta) (logSpread eta level N) := by
  apply FiniteMenuThreshold.threshold_le_iff.mpr
  intro b K s hb hp
  rw [mul_comm ((K : ℝ) + 1)]
  apply (div_le_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp
  have hc := anchorMax_pos (show 1 ≤ N by omega) hF heta horder hpremium
  by_cases hK : K ≤ 1
  · exact (short_costPath_score_le hc.le
      (fun j hj hjN => anchorCost_le_anchorMax F eta level N (by omega) hj hjN)
      hb hp hK).trans (le_max_left _ _)
  · have hK2 : 2 ≤ K := by omega
    have hKN : K ≤ N := hp.length_le_end.trans hb
    exact (costPath_score_lt_logEnvelope (by omega) hK2 hF heta horder hpremium hb hp).le.trans
      ((Finset.le_sup' (fun K => logEnvelope K (anchorMax F eta level N (by omega))
        (GeometricMenu.ceiling F eta) (logSpread eta level N))
        (Finset.mem_Icc.mpr ⟨hK2, hKN⟩)).trans (le_max_right _ _))

/-- Every anchor cost is attained by its one-edge path. -/
theorem anchorMax_le_gammaThreshold {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) : anchorMax F eta level N hN ≤
      FiniteMenuThreshold.gammaThreshold F eta level N := by
  apply Finset.sup'_le
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hp : PathCertificate.CostPath (FiniteMenuThreshold.costs F eta level) j 1
      (FiniteMenuThreshold.costs F eta level 0 j) := by
    simpa using PathCertificate.CostPath.step (c := FiniteMenuThreshold.costs F eta level)
      (show 0 < j by omega) PathCertificate.CostPath.zero
  have h := FiniteMenuThreshold.score_le_threshold hj'.2 hp
  simp only [Nat.cast_one, FiniteMenuThreshold.costs] at h
  rw [show 2 * PairCost.gammaCost F eta (level 0) (level j) / ((1 : ℝ) + 1) =
    PairCost.gammaCost F eta (level 0) (level j) by ring] at h
  exact h

/-- Small spread makes the actual full-menu threshold equal the pair test.
The strict positive anchor cost is proved from the menu hypotheses. -/
theorem gammaThreshold_eq_anchorMax_of_smallSpread {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcW : anchorMax F eta level N hN < GeometricMenu.ceiling F eta)
    (hspread : logSpread eta level N ≤
      2 * Real.artanh (anchorMax F eta level N hN / GeometricMenu.ceiling F eta)) :
    FiniteMenuThreshold.gammaThreshold F eta level N = anchorMax F eta level N hN := by
  apply le_antisymm ?_ (anchorMax_le_gammaThreshold hN)
  apply FiniteMenuThreshold.threshold_le_iff.mpr
  intro b K s hb hp
  rw [mul_comm ((K : ℝ) + 1)]
  apply (div_le_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp
  have hc := anchorMax_pos hN hF heta horder hpremium
  by_cases hK : K ≤ 1
  · exact short_costPath_score_le hc.le
      (fun j hj hjN => anchorCost_le_anchorMax F eta level N hN hj hjN) hb hp hK
  · by_contra hnot
    have hlen := (costPath_length_lt hN (show 2 ≤ K by omega) hF heta horder hpremium hb hp
      (lt_of_not_ge hnot)).2.2
    have hW : 0 < GeometricMenu.ceiling F eta := hc.trans hcW
    have ha : 0 < Real.artanh (anchorMax F eta level N hN / GeometricMenu.ceiling F eta) :=
      Real.artanh_pos ⟨div_pos hc hW, (div_lt_one hW).mpr hcW⟩
    have hdiv := (div_le_one (show 0 < 2 * Real.artanh
      (anchorMax F eta level N hN / GeometricMenu.ceiling F eta) by positivity)).mpr hspread
    have hkR : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    linarith

end ItoPort.LogSpreadBound
