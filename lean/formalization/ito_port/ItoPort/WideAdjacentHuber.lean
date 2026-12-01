import ItoPort.AdjacentStochasticRegularity
import ItoPort.CIRBiasRegularity

/-!
# Wide quadratic interpolation of actual adjacent pair biases

Only the scalar smoothing parameter is doubled. The actual pair areas, costs,
roots and differences retain the original cost. On the proved global strip
the scalar interpolation is a polynomial, including the constant plateaus.
Thus only actual pair endpoints are excluded from C² regularity.
-/

noncomputable section
namespace ItoPort.WideAdjacentHuber
open Switching Set Filter MeasureTheory
open scoped BigOperators Topology

variable {N : ℕ}

/-- Wide interpolation: smoothing width is the actual switching cost. -/
def smoothMax (cost : ℝ) (lower upper : ℝ → ℝ) (x : ℝ) : ℝ :=
  lower x + HuberPositivePart.psi (2 * cost) (upper x - lower x) - cost

def pairDifference (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (r : Fin N) : ℝ → ℝ :=
  ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r)

def term (cost : ℝ) (d : Fin N → ℝ → ℝ) (k : Fin (N + 1)) (r : Fin N) (x : ℝ) : ℝ :=
  if k = r.castSucc then 0 else if k = r.succ then d r x else HuberPositivePart.psi (2 * cost) (d r x)

def family (cost : ℝ) (base : ℝ → ℝ) (d : Fin N → ℝ → ℝ) (k : Fin (N + 1)) (x : ℝ) : ℝ :=
  base x + ∑ r, term cost d k r x

def bias (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) : Fin (N + 1) → ℝ → ℝ :=
  family cost (AdjacentBias.barBias F eta cost level g u w 0) (pairDifference F eta cost level g u w)

def envelope (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (x : ℝ) : ℝ :=
  AdjacentBias.barBias F eta cost level g u w 0 x +
    ∑ r, HuberPositivePart.psi (2 * cost) (pairDifference F eta cost level g u w r x)

def GapAt (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : Prop :=
  (∀ r, r.val < k.val → x < u r) ∧ (∀ r, k.val ≤ r.val → w r < x)

def Bands (F eta cost : ℝ) (level : Fin (N + 1) → ℝ) (g u w : Fin N → ℝ) : Prop :=
  ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r)

variable {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}

theorem Bands.roots (hb : Bands F eta cost level g u w) : AdjacentBias.Roots F eta level g u w :=
  ⟨fun r => (hb r).lower_pos, fun r => (hb r).upper_pos,
    fun r => (hb r).lower_root, fun r => (hb r).upper_root⟩

theorem pairDifference_C1 (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w) (r : Fin N) :
    ContDiff ℝ 1 (pairDifference F eta cost level g u w r) :=
  (ActivePairBias.upperBias_C1 hF (hr.upper_pos r) (hr.upper_root r)).sub
    (ActivePairBias.lowerBias_C1 hF (hr.lower_pos r) (hr.lower_root r) cost)

theorem term_C1 {d : Fin N → ℝ → ℝ} (hcost : 0 < cost)
    (hd : ∀ r, ContDiff ℝ 1 (d r)) (k : Fin (N + 1)) (r : Fin N) :
    ContDiff ℝ 1 (term cost d k r) := by
  unfold term
  split_ifs
  · exact contDiff_const
  · exact hd r
  · exact (HuberPositivePart.psi_contDiff_one (by linarith : 0 < 2 * cost)).comp (hd r)

theorem family_C1 {base : ℝ → ℝ} {d : Fin N → ℝ → ℝ} (hcost : 0 < cost)
    (hb : ContDiff ℝ 1 base) (hd : ∀ r, ContDiff ℝ 1 (d r)) (k : Fin (N + 1)) :
    ContDiff ℝ 1 (family cost base d k) :=
  hb.add (ContDiff.sum fun r _ => term_C1 hcost hd k r)

theorem bias_C1 (hF : 1 < F) (hcost : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) (k : Fin (N + 1)) :
    ContDiff ℝ 1 (bias F eta cost level g u w k) :=
  family_C1 hcost (AdjacentBias.barBias_C1 hF hr cost 0) (pairDifference_C1 hF hr) k

theorem psi_cost (hcost : 0 < cost) : HuberPositivePart.psi (2 * cost) cost = cost :=
  HuberPositivePart.psi_of_ge (by linarith : 0 < 2 * cost) (by unfold HuberPositivePart.epsilon; linarith)

theorem psi_neg_cost (_hcost : 0 < cost) : HuberPositivePart.psi (2 * cost) (-cost) = 0 :=
  HuberPositivePart.psi_of_le_neg (by unfold HuberPositivePart.epsilon; linarith)

theorem pairDifference_eq_cost (hb : Bands F eta cost level g u w) (r : Fin N) {x : ℝ}
    (hx : x ≤ u r) : pairDifference F eta cost level g u w r x = cost :=
  ActivePairBias.difference_eq_cost_of_le (hb r).lower_pos (hb r).ordered.le hx

theorem pairDifference_eq_neg_cost (hb : Bands F eta cost level g u w) (r : Fin N) {x : ℝ}
    (hx : w r ≤ x) : pairDifference F eta cost level g u w r x = -cost := by
  rw [pairDifference, ActivePairBias.difference_eq_right_endpoint_of_ge (hb r).parameter
    (hb r).lower_pos (hb r).ordered (hb r).lower_root (hb r).upper_root hx,
    ActivePairBias.difference_right_endpoint (hb r).parameter (hb r).lower_pos (hb r).ordered
      (hb r).lower_root (hb r).upper_root (hb r).bandArea_eq]

theorem pairDifference_mem_Icc (hb : Bands F eta cost level g u w) (r : Fin N) (x : ℝ) :
    pairDifference F eta cost level g u w r x ∈ Icc (-cost) cost := by
  exact ActivePairBias.difference_mem_strip (hb r).parameter (hb r).premium (hb r).labels
    (hb r).midpoint (hb r).lower_pos (hb r).lower_lt_peak (hb r).peak_lt_upper
    (hb r).lower_root (hb r).upper_root (hb r).bandArea_eq x

theorem pairDifference_antitone (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (x : ℝ) :
    Antitone (fun r => pairDifference F eta cost level g u w r x) := by
  intro r s hrs
  change pairDifference F eta cost level g u w s x ≤ pairDifference F eta cost level g u w r x
  rcases hrs.eq_or_lt with rfl | hrs
  · exact le_rfl
  by_cases hx : x ≤ u r
  · rw [pairDifference_eq_cost hb r hx]
    exact (pairDifference_mem_Icc hb s x).2
  · rw [pairDifference_eq_neg_cost hb s ((hsep r s hrs).trans (le_of_not_ge hx))]
    exact (pairDifference_mem_Icc hb r x).1

theorem prefix_sum (k : Fin (N + 1)) (x : ℝ) :
    (∑ r : Fin N, if r.val < k.val then pairDifference F eta cost level g u w r x else 0) =
      AdjacentBias.barBias F eta cost level g u w k x -
        AdjacentBias.barBias F eta cost level g u w 0 x := by
  simpa only [AdjacentBias.adjacent_difference, pairDifference] using
    AdjacentBias.sum_adjacent_differences (fun j => AdjacentBias.barBias F eta cost level g u w j x) k

/-- The correction form makes the common strip transparent. -/
theorem family_eq_envelope_sub (base : ℝ → ℝ) (d : Fin N → ℝ → ℝ) (k : Fin (N + 1)) (x : ℝ) :
    family cost base d k x = base x + (∑ r, HuberPositivePart.psi (2 * cost) (d r x)) -
      (∑ r, if k = r.castSucc then HuberPositivePart.psi (2 * cost) (d r x) else 0) -
      (∑ r, if k = r.succ then HuberPositivePart.psi (2 * cost) (d r x) - d r x else 0) := by
  have ht (r : Fin N) : term cost d k r x = HuberPositivePart.psi (2 * cost) (d r x) -
      (if k = r.castSucc then HuberPositivePart.psi (2 * cost) (d r x) else 0) -
      (if k = r.succ then HuberPositivePart.psi (2 * cost) (d r x) - d r x else 0) := by
    have hne : r.castSucc ≠ r.succ := by intro h; have := congrArg Fin.val h; simp at this
    unfold term
    split_ifs <;> simp_all
  simp only [family, ht, Finset.sum_sub_distrib]
  ring

private theorem sum_cast (f : Fin N → ℝ) (r : Fin N) :
    (∑ s, if r.castSucc = s.castSucc then f s else 0) = f r := by
  simp [Fin.castSucc_inj]

private theorem sum_succ (f : Fin N → ℝ) (r : Fin N) :
    (∑ s, if r.succ = s.succ then f s else 0) = f r := by
  simp [Fin.succ_inj]

private theorem sum_cast_last (f : Fin N → ℝ) :
    (∑ s, if Fin.last N = s.castSucc then f s else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  have h : Fin.last N ≠ r.castSucc := by intro he; have := congrArg Fin.val he; simp at this; omega
  simp only [h, ite_false]

private theorem sum_succ_zero (f : Fin N → ℝ) :
    (∑ s, if (0 : Fin (N + 1)) = s.succ then f s else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  have h : (0 : Fin (N + 1)) ≠ r.succ := by intro he; have := congrArg Fin.val he; simp at this
  simp only [h, ite_false]

theorem psi_eq_quadratic {t : ℝ} (ht : t ∈ Icc (-cost) cost) :
    HuberPositivePart.psi (2 * cost) t = (t + cost)^2 / (4 * cost) := by
  have he : HuberPositivePart.epsilon (2 * cost) = cost := by
    unfold HuberPositivePart.epsilon; ring
  rw [HuberPositivePart.psi_of_mem (by simpa only [he] using ht), he]

theorem psi_le_chord {t : ℝ} (hcost : 0 < cost) (ht : t ∈ Icc (-cost) cost) :
    HuberPositivePart.psi (2 * cost) t ≤ (cost + t) / 2 := by
  rw [psi_eq_quadratic ht]
  apply (div_le_iff₀ (by positivity : 0 < 4 * cost)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ cost + t by linarith [ht.1])]

private theorem psi_nonneg (hcost : 0 < cost) (t : ℝ) : 0 ≤ HuberPositivePart.psi (2 * cost) t :=
  (le_max_right t 0).trans (HuberPositivePart.positivePart_le_psi (by linarith : 0 < 2 * cost) t)

private theorem psi_sub_nonneg (hcost : 0 < cost) (t : ℝ) : 0 ≤ HuberPositivePart.psi (2 * cost) t - t :=
  sub_nonneg.mpr ((le_max_left t 0).trans (HuberPositivePart.positivePart_le_psi (by linarith : 0 < 2 * cost) t))

private def correction (cost : ℝ) (d : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  (∑ r, if k = r.castSucc then HuberPositivePart.psi (2 * cost) (d r) else 0) +
    (∑ r, if k = r.succ then HuberPositivePart.psi (2 * cost) (d r) - d r else 0)

private theorem correction_nonneg (hcost : 0 < cost) (d : Fin N → ℝ) (k : Fin (N + 1)) :
    0 ≤ correction cost d k := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun r _ => by split_ifs; exact psi_nonneg hcost _; exact le_rfl
  · exact Finset.sum_nonneg fun r _ => by split_ifs; exact psi_sub_nonneg hcost _; exact le_rfl

private theorem correction_le_cost (hcost : 0 < cost) (d : Fin N → ℝ)
    (hd : ∀ r, d r ∈ Icc (-cost) cost) (hanti : Antitone d) (k : Fin (N + 1)) :
    correction cost d k ≤ cost := by
  by_cases hn : N = 0
  · subst N
    simp only [correction, Fin.sum_univ_zero, add_zero]
    exact hcost.le
  have hnpos : 0 < N := Nat.pos_of_ne_zero hn
  by_cases hk0 : k = 0
  · subst k
    let r : Fin N := ⟨0, hnpos⟩
    have hr : r.castSucc = (0 : Fin (N + 1)) := rfl
    have hc := sum_cast (fun r => HuberPositivePart.psi (2 * cost) (d r)) r
    rw [hr] at hc
    rw [correction, hc, sum_succ_zero, add_zero]
    have h := psi_le_chord hcost (hd r)
    linarith [(hd r).2]
  by_cases hkl : k = Fin.last N
  · subst k
    let r : Fin N := ⟨N - 1, by omega⟩
    have hr : r.succ = Fin.last N := by apply Fin.ext; dsimp [r]; omega
    have hc := sum_succ (fun r => HuberPositivePart.psi (2 * cost) (d r) - d r) r
    rw [hr] at hc
    rw [correction, sum_cast_last, hc, zero_add]
    have h := psi_le_chord hcost (hd r)
    linarith [(hd r).1]
  have hkpos : 0 < k.val := by
    have h : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    omega
  have hklt : k.val < N := by
    have h : k.val ≠ N := fun h => hkl (Fin.ext h)
    omega
  let r : Fin N := ⟨k.val - 1, by omega⟩
  let s : Fin N := ⟨k.val, hklt⟩
  have hr : r.succ = k := by apply Fin.ext; dsimp [r]; omega
  have hs : s.castSucc = k := rfl
  have hcL := sum_succ (fun r => HuberPositivePart.psi (2 * cost) (d r) - d r) r
  have hcR := sum_cast (fun r => HuberPositivePart.psi (2 * cost) (d r)) s
  rw [hr] at hcL
  rw [hs] at hcR
  rw [correction, hcL, hcR]
  have horder := hanti (show r ≤ s by change k.val - 1 ≤ k.val; omega)
  linarith [psi_le_chord hcost (hd r), psi_le_chord hcost (hd s)]

theorem family_mem_strip {base : ℝ → ℝ} {d : Fin N → ℝ → ℝ}
    (hcost : 0 < cost) (x : ℝ) (hd : ∀ r, d r x ∈ Icc (-cost) cost)
    (hanti : Antitone (fun r => d r x)) (k : Fin (N + 1)) :
    family cost base d k x ∈
      Icc (base x + (∑ r, HuberPositivePart.psi (2 * cost) (d r x)) - cost)
        (base x + (∑ r, HuberPositivePart.psi (2 * cost) (d r x))) := by
  rw [family_eq_envelope_sub]
  have hc0 := correction_nonneg hcost (fun r => d r x) k
  have hc1 := correction_le_cost hcost (fun r => d r x) hd hanti k
  unfold correction at hc0 hc1
  constructor <;> linarith

theorem bias_mem_strip (hcost : 0 < cost) (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k : Fin (N + 1)) (x : ℝ) :
    bias F eta cost level g u w k x ∈
      Icc (envelope F eta cost level g u w x - cost) (envelope F eta cost level g u w x) :=
  family_mem_strip hcost x (fun r => pairDifference_mem_Icc hb r x)
    (pairDifference_antitone hb hsep x) k

theorem all_jump_inequality (hcost : 0 < cost) (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (k l : Fin (N + 1)) (x : ℝ) :
    bias F eta cost level g u w l x - bias F eta cost level g u w k x ≤ cost := by
  have hk := bias_mem_strip hcost hb hsep k x
  have hl := bias_mem_strip hcost hb hsep l x
  linarith [hk.1, hl.2]

private theorem correction_eq_on_band (hcost : 0 < cost) (d : Fin N → ℝ) (r : Fin N)
    (hl : ∀ s, s < r → d s = cost) (hr : ∀ s, r < s → d s = -cost) (k : Fin (N + 1)) :
    correction cost d k = if k = r.castSucc then HuberPositivePart.psi (2 * cost) (d r)
      else if k = r.succ then HuberPositivePart.psi (2 * cost) (d r) - d r else cost := by
  have hzeroL (hk : k.val ≤ r.val) :
      (∑ s, if k = s.succ then HuberPositivePart.psi (2 * cost) (d s) - d s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with hs
    · have hsv : s.val < r.val := by have he := congrArg Fin.val hs; simp only [Fin.val_succ] at he; omega
      rw [hl s hsv, psi_cost hcost, sub_self]
    · rfl
  have hzeroR (hk : r.val < k.val) :
      (∑ s, if k = s.castSucc then HuberPositivePart.psi (2 * cost) (d s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with hs
    · have hsv : r.val < s.val := by have he := congrArg Fin.val hs; simp only [Fin.val_castSucc] at he; omega
      rw [hr s hsv, psi_neg_cost hcost]
    · rfl
  by_cases hk : k = r.castSucc
  · subst k
    rw [ite_eq_left rfl, correction, sum_cast, hzeroL (by simp), add_zero]
  by_cases hk' : k = r.succ
  · subst k
    rw [ite_eq_right hk, ite_eq_left rfl, correction, sum_succ, hzeroR (by simp), zero_add]
  rw [ite_eq_right hk, ite_eq_right hk']
  by_cases hkr : k.val < r.val
  · let s : Fin N := ⟨k.val, hkr.trans r.isLt⟩
    have hs : s.castSucc = k := rfl
    have hc := sum_cast (fun s => HuberPositivePart.psi (2 * cost) (d s)) s
    rw [hs] at hc
    rw [correction, hc, hzeroL hkr.le, add_zero, hl s hkr, psi_cost hcost]
  · have hkr' : r.val + 1 < k.val := by
      have hn : k.val ≠ r.val := fun h => hk (Fin.ext h)
      have hn' : k.val ≠ r.val + 1 := fun h => hk' (Fin.ext h)
      omega
    let s : Fin N := ⟨k.val - 1, by omega⟩
    have hs : s.succ = k := by apply Fin.ext; dsimp [s]; omega
    have hc := sum_succ (fun s => HuberPositivePart.psi (2 * cost) (d s) - d s) s
    rw [hs] at hc
    rw [correction, hc, hzeroR (by omega), zero_add,
      hr s (show r < s by change r.val < k.val - 1; omega), psi_neg_cost hcost]
    ring

theorem band_saturation (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ} (hx : x ∈ Icc (u r) (w r)) :
    (∀ s, s < r → pairDifference F eta cost level g u w s x = cost) ∧
    (∀ s, r < s → pairDifference F eta cost level g u w s x = -cost) := by
  exact ⟨fun s hs => pairDifference_eq_cost hb s (hx.2.trans (hsep s r hs)),
    fun s hs => pairDifference_eq_neg_cost hb s ((hsep r s hs).trans hx.1)⟩

theorem envelope_eq_on_band (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ} (hx : x ∈ Icc (u r) (w r)) :
    envelope F eta cost level g u w x = AdjacentBias.barBias F eta cost level g u w r.castSucc x +
      HuberPositivePart.psi (2 * cost) (pairDifference F eta cost level g u w r x) := by
  obtain ⟨hl, hr⟩ := band_saturation hb hsep r hx
  have ht (s : Fin N) : HuberPositivePart.psi (2 * cost) (pairDifference F eta cost level g u w s x) =
      (if s.val < r.castSucc.val then pairDifference F eta cost level g u w s x else 0) +
      (if r = s then HuberPositivePart.psi (2 * cost) (pairDifference F eta cost level g u w r x) else 0) := by
    rcases lt_trichotomy s r with hs | rfl | hs
    · simp only [Fin.val_castSucc, show s.val < r.val from hs, ite_true,
        show ¬r = s by exact (ne_of_lt hs).symm, ite_false, add_zero, hl s hs, psi_cost (hb r).cost_pos]
    · simp
    · simp only [Fin.val_castSucc, show ¬s.val < r.val by omega, ite_false,
        show ¬r = s from ne_of_lt hs, zero_add, hr s hs, psi_neg_cost (hb r).cost_pos]
  unfold envelope
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ (Finset.univ : Finset (Fin N))) => ht s),
    Finset.sum_add_distrib, prefix_sum]
  simp
  ring

theorem bias_eq_on_closed_band (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ} (hx : x ∈ Icc (u r) (w r))
    (k : Fin (N + 1)) :
    bias F eta cost level g u w k x =
      if k = r.castSucc then AdjacentBias.barBias F eta cost level g u w r.castSucc x
      else if k = r.succ then AdjacentBias.barBias F eta cost level g u w r.succ x
      else smoothMax cost (AdjacentBias.barBias F eta cost level g u w r.castSucc)
        (AdjacentBias.barBias F eta cost level g u w r.succ) x := by
  obtain ⟨hl, hr⟩ := band_saturation hb hsep r hx
  have hc := correction_eq_on_band (hb r).cost_pos
    (fun s => pairDifference F eta cost level g u w s x) r hl hr k
  have he : bias F eta cost level g u w k x = envelope F eta cost level g u w x -
      correction cost (fun s => pairDifference F eta cost level g u w s x) k := by
    rw [bias, family_eq_envelope_sub]
    unfold envelope correction
    ring
  rw [he, envelope_eq_on_band hb hsep r hx, hc]
  have hd : pairDifference F eta cost level g u w r x =
      AdjacentBias.barBias F eta cost level g u w r.succ x -
      AdjacentBias.barBias F eta cost level g u w r.castSucc x :=
    (AdjacentBias.adjacent_difference F eta cost level g u w r x).symm
  split_ifs <;> simp only [smoothMax, hd] <;> ring

theorem bias_eq_on_band (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ} (hx : x ∈ Ioo (u r) (w r))
    (k : Fin (N + 1)) :
    bias F eta cost level g u w k x =
      if k = r.castSucc then AdjacentBias.barBias F eta cost level g u w r.castSucc x
      else if k = r.succ then AdjacentBias.barBias F eta cost level g u w r.succ x
      else smoothMax cost (AdjacentBias.barBias F eta cost level g u w r.castSucc)
        (AdjacentBias.barBias F eta cost level g u w r.succ) x :=
  bias_eq_on_closed_band hb hsep r ⟨hx.1.le, hx.2.le⟩ k

private theorem correction_eq_on_gap (hcost : 0 < cost) (d : Fin N → ℝ) (j : Fin (N + 1))
    (hl : ∀ r, r.val < j.val → d r = cost) (hr : ∀ r, j.val ≤ r.val → d r = -cost)
    (k : Fin (N + 1)) : correction cost d k = if k = j then 0 else cost := by
  by_cases hn : N = 0
  · subst N
    have hk : k = j := by apply Fin.ext; have := k.isLt; have := j.isLt; omega
    simp [correction, hk]
  by_cases hj : j.val < N
  · let r : Fin N := ⟨j.val, hj⟩
    have he : r.castSucc = j := rfl
    have hc := correction_eq_on_band hcost d r (fun s hs => hl s hs)
      (fun s hs => hr s (show j.val ≤ s.val from hs.le)) k
    have hd : d r = -cost := hr r le_rfl
    rw [he, hd, psi_neg_cost hcost] at hc
    split_ifs at hc ⊢ <;> linarith
  · have hjlast : j = Fin.last N := by apply Fin.ext; simp only [Fin.val_last]; omega
    let r : Fin N := ⟨N - 1, by omega⟩
    have he : r.succ = j := by apply Fin.ext; dsimp [r]; omega
    have hc := correction_eq_on_band hcost d r (fun s _hs => hl s (by rw [hjlast]; exact s.isLt))
      (fun s hs => by have := s.isLt; change N - 1 < s.val at hs; omega) k
    have hd : d r = cost := hl r (by dsimp [r]; omega)
    rw [he, hd, psi_cost hcost, sub_self] at hc
    have hne : j ≠ r.castSucc := by
      intro h
      have := congrArg Fin.val h
      dsimp [r] at this
      omega
    split_ifs at hc ⊢ <;> simp_all

theorem gap_saturation (hb : Bands F eta cost level g u w) {j : Fin (N + 1)} {x : ℝ}
    (hx : GapAt u w j x) :
    (∀ r, r.val < j.val → pairDifference F eta cost level g u w r x = cost) ∧
    (∀ r, j.val ≤ r.val → pairDifference F eta cost level g u w r x = -cost) :=
  ⟨fun r hr => pairDifference_eq_cost hb r (hx.1 r hr).le,
    fun r hr => pairDifference_eq_neg_cost hb r (hx.2 r hr).le⟩

theorem envelope_eq_on_gap (hcost : 0 < cost) (hb : Bands F eta cost level g u w)
    {j : Fin (N + 1)} {x : ℝ} (hx : GapAt u w j x) :
    envelope F eta cost level g u w x = AdjacentBias.barBias F eta cost level g u w j x := by
  obtain ⟨hl, hr⟩ := gap_saturation hb hx
  have ht (r : Fin N) : HuberPositivePart.psi (2 * cost) (pairDifference F eta cost level g u w r x) =
      if r.val < j.val then pairDifference F eta cost level g u w r x else 0 := by
    by_cases h : r.val < j.val
    · rw [ite_eq_left h, hl r h, psi_cost hcost]
    · rw [ite_eq_right h, hr r (Nat.le_of_not_gt h), psi_neg_cost hcost]
  unfold envelope
  rw [Finset.sum_congr rfl (fun r (_ : r ∈ (Finset.univ : Finset (Fin N))) => ht r), prefix_sum]
  ring

theorem bias_eq_on_gap (hcost : 0 < cost) (hb : Bands F eta cost level g u w)
    {j : Fin (N + 1)} {x : ℝ} (hx : GapAt u w j x) (k : Fin (N + 1)) :
    bias F eta cost level g u w k x = AdjacentBias.barBias F eta cost level g u w j x -
      (if k = j then 0 else cost) := by
  obtain ⟨hl, hr⟩ := gap_saturation hb hx
  have hc := correction_eq_on_gap hcost (fun r => pairDifference F eta cost level g u w r x) j hl hr k
  have he : bias F eta cost level g u w k x = envelope F eta cost level g u w x -
      correction cost (fun r => pairDifference F eta cost level g u w r x) k := by
    rw [bias, family_eq_envelope_sub]
    unfold envelope correction
    ring
  rw [he, hc, envelope_eq_on_gap hcost hb hx]

/-- A one-label menu contains no pair increments or smoothing terms. -/
theorem bias_zero (F eta cost : ℝ) (level : Fin 1 → ℝ) (g u w : Fin 0 → ℝ)
    (k : Fin 1) (x : ℝ) : bias F eta cost level g u w k x = AdjacentBias.chi (level 0) x := by
  simp [bias, family, AdjacentBias.barBias]

theorem pairDifference_deriv_bounded (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    (r : Fin N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (pairDifference F eta cost level g u w r) x| ≤ K := by
  obtain ⟨L, hL, hl⟩ := ActivePairBias.lowerBias_bounds hF (hr.lower_pos r) (hr.lower_root r) cost
  obtain ⟨U, hU, hu⟩ := ActivePairBias.upperBias_bounds hF (hr.upper_pos r) (hr.upper_root r)
  refine ⟨U + L, add_nonneg hU hL, fun x hx => ?_⟩
  have hd : deriv (pairDifference F eta cost level g u w r) x =
      deriv (ActivePairBias.upperBias F eta (level r.castSucc) (level r.succ) (g r) (w r)) x -
      deriv (ActivePairBias.lowerBias F eta cost (level r.castSucc) (level r.succ) (g r) (u r)) x :=
    (((ActivePairBias.upperBias_C1 hF (hr.upper_pos r) (hr.upper_root r)).differentiable one_ne_zero x).hasDerivAt.sub
      (((ActivePairBias.lowerBias_C1 hF (hr.lower_pos r) (hr.lower_root r) cost).differentiable one_ne_zero x).hasDerivAt)).deriv
  rw [hd]
  exact (abs_sub _ _).trans (add_le_add (hu x hx).1 (hl x hx).1)

theorem term_deriv_abs_le {d : Fin N → ℝ → ℝ} {K : ℝ} (hcost : 0 < cost)
    (hd : ∀ r, ContDiff ℝ 1 (d r)) (k : Fin (N + 1)) (r : Fin N) (x : ℝ)
    (hK : 0 ≤ K) (hbound : |deriv (d r) x| ≤ K) : |deriv (term cost d k r) x| ≤ K := by
  unfold term
  split_ifs
  · simpa only [deriv_const, abs_zero] using hK
  · exact hbound
  · have he := ((HuberPositivePart.psi_hasDerivAt (by linarith : 0 < 2 * cost) (d r x)).comp x
      ((hd r).differentiable one_ne_zero x).hasDerivAt).deriv
    simp only [Function.comp_def] at he
    rw [he, abs_mul, abs_of_nonneg (HuberPositivePart.slope_nonneg _ _)]
    exact ((mul_le_mul_of_nonneg_right (HuberPositivePart.slope_le_one _ _) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hbound))

theorem bias_deriv (hF : 1 < F) (hcost : 0 < cost) (hr : AdjacentBias.Roots F eta level g u w)
    (k : Fin (N + 1)) :
    deriv (bias F eta cost level g u w k) = fun x =>
      deriv (AdjacentBias.barBias F eta cost level g u w 0) x +
        ∑ r, deriv (term cost (pairDifference F eta cost level g u w) k r) x := by
  funext x
  exact (((AdjacentBias.barBias_C1 hF hr cost 0).differentiable one_ne_zero x).hasDerivAt.add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
      ((term_C1 hcost (pairDifference_C1 hF hr) k r).differentiable one_ne_zero x).hasDerivAt))).deriv

theorem bias_deriv_bounded (hF : 1 < F) (hcost : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) (k : Fin (N + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |deriv (bias F eta cost level g u w k) x| ≤ K := by
  classical
  obtain ⟨B, hB, hb⟩ := AdjacentBias.barBias_bounds hF hr cost 0
  choose D hD hd using pairDifference_deriv_bounded (cost := cost) hF hr
  refine ⟨B + ∑ r, D r, add_nonneg hB (Finset.sum_nonneg fun r _ => hD r), fun x hx => ?_⟩
  rw [bias_deriv hF hcost hr]
  calc
    _ ≤ |deriv (AdjacentBias.barBias F eta cost level g u w 0) x| +
        ∑ r, |deriv (term cost (pairDifference F eta cost level g u w) k r) x| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ B + ∑ r, D r := add_le_add (hb x hx).1 (Finset.sum_le_sum fun r _ =>
      term_deriv_abs_le hcost (pairDifference_C1 hF hr) k r x (hD r) (hd r x hx))

/-- The derivative and growth bounds come from the actual finite-sum C1
formula, without assuming an integrability or balance conclusion. -/
theorem bias_bounds (hF : 1 < F) (hcost : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) (k : Fin (N + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (bias F eta cost level g u w k) x| ≤ K ∧
      |bias F eta cost level g u w k x| ≤ K * (1 + x) := by
  obtain ⟨D, hD, hd⟩ := bias_deriv_bounded hF hcost hr k
  refine ⟨D + |bias F eta cost level g u w k 0|, add_nonneg hD (abs_nonneg _), fun x hx => ?_⟩
  constructor
  · exact (hd x hx).trans (le_add_of_nonneg_right (abs_nonneg _))
  · have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := bias F eta cost level g u w k) (s := Ici 0)
      (fun y _ => (bias_C1 hF hcost hr k).differentiable one_ne_zero y)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hd y hy)
      (convex_Ici 0) (show (0 : ℝ) ∈ Ici 0 by norm_num) hx
    have he : |bias F eta cost level g u w k x - bias F eta cost level g u w k 0| ≤ D * x := by
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] using h
    calc
      _ ≤ |bias F eta cost level g u w k x - bias F eta cost level g u w k 0| +
          |bias F eta cost level g u w k 0| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (bias F eta cost level g u w k x) (bias F eta cost level g u w k 0) 0
      _ ≤ D * x + |bias F eta cost level g u w k 0| := add_le_add he le_rfl
      _ ≤ _ := by nlinarith [abs_nonneg (bias F eta cost level g u w k 0)]

theorem uniform_bounds (hF : 1 < F) (hcost : 0 < cost)
    (hr : AdjacentBias.Roots F eta level g u w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k x, 0 ≤ x →
      |deriv (bias F eta cost level g u w k) x| ≤ K ∧
      |bias F eta cost level g u w k x| ≤ K * (1 + x) := by
  classical
  choose C hC hc using bias_bounds hF hcost hr
  refine ⟨∑ k, C k, Finset.sum_nonneg (fun k _ => hC k), fun k x hx => ?_⟩
  have hk : C k ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ k)
  exact ⟨(hc k x hx).1.trans hk, (hc k x hx).2.trans
    (mul_le_mul_of_nonneg_right hk (by linarith))⟩


/-- The actual wide family retains the original cost in its pair primitives. -/
theorem bias_eq_family (k : Fin (N + 1)) :
    bias F eta cost level g u w k = AdjacentHuberFamily.family (2 * cost)
      (AdjacentBias.barBias F eta cost level g u w 0)
      (AdjacentHuberFamily.pairDifference F eta cost level g u w) k := rfl

theorem bias_C2 (hF : 1 < F) (hb : Bands F eta cost level g u w)
    {x : ℝ} (hx : x ∉ AdjacentBiasGrowth.knots u w) (k : Fin (N + 1)) :
    ContDiffAt ℝ 2 (bias F eta cost level g u w k) x := by
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hx
  apply (AdjacentBiasGrowth.barBias_C2_away (cost := cost) hF hb.roots hx 0).add
  apply ContDiffAt.sum
  intro r _
  have hd : ContDiffAt ℝ 2 (pairDifference F eta cost level g u w r) x :=
    AdjacentStochasticRegularity.pairDifference_C2 hF hb.roots r (hu r) (hw r)
  unfold term
  split_ifs
  · exact contDiffAt_const
  · exact hd
  · have he : (fun y => HuberPositivePart.psi (2 * cost)
        (pairDifference F eta cost level g u w r y)) =
        (fun y => (pairDifference F eta cost level g u w r y + cost)^2 / (4 * cost)) :=
      funext fun y => psi_eq_quadratic (pairDifference_mem_Icc hb r y)
    rw [he]
    exact ((hd.add contDiffAt_const).pow 2).div_const _

theorem pairDifference_mem_Ioo (hb : Bands F eta cost level g u w)
    (r : Fin N) {x : ℝ} (hx : x ∈ Ioo (u r) (w r)) :
    pairDifference F eta cost level g u w r x ∈ Ioo (-cost) cost := by
  have hs := ActivePairHuber.difference_strictAntiOn (hb r)
  have hl := hs (show u r ∈ Icc (u r) (w r) from ⟨le_rfl,(hb r).ordered.le⟩)
    ⟨hx.1.le,hx.2.le⟩ hx.1
  have hu := hs ⟨hx.1.le,hx.2.le⟩
    (show w r ∈ Icc (u r) (w r) from ⟨(hb r).ordered.le,le_rfl⟩) hx.2
  change pairDifference F eta cost level g u w r x <
    pairDifference F eta cost level g u w r (u r) at hl
  change pairDifference F eta cost level g u w r (w r) <
    pairDifference F eta cost level g u w r x at hu
  rw [pairDifference_eq_cost hb r le_rfl] at hl
  rw [pairDifference_eq_neg_cost hb r le_rfl] at hu
  exact ⟨hu,hl⟩

def localBias (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (r : Fin N) : ℝ → ℝ :=
  smoothMax cost (AdjacentBias.barBias F eta cost level g u w r.castSucc)
    (AdjacentBias.barBias F eta cost level g u w r.succ)

theorem generator_smoothMax (F cost : ℝ) (lower upper : ℝ → ℝ) (x : ℝ) :
    GeneratorIdentity.generator F (smoothMax cost lower upper) x =
      GeneratorIdentity.generator F (ActivePairHuber.smoothMaxBias (2 * cost) lower upper) x := by
  have he : smoothMax cost lower upper =
      fun y => ActivePairHuber.smoothMaxBias (2 * cost) lower upper y + cost := by
    funext y; unfold smoothMax ActivePairHuber.smoothMaxBias; ring
  rw [he]
  simp only [GeneratorIdentity.generator, deriv_add_const']

theorem bias_eventuallyEq_on_band (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (u r) (w r)) (k : Fin (N + 1)) :
    bias F eta cost level g u w k =ᶠ[𝓝 x]
      (fun y => if k = r.castSucc then AdjacentBias.barBias F eta cost level g u w r.castSucc y
        else if k = r.succ then AdjacentBias.barBias F eta cost level g u w r.succ y
        else localBias F eta cost level g u w r y) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact bias_eq_on_band hb hsep r hy k

theorem bias_eventuallyEq_on_gap (hc : 0 < cost) (hb : Bands F eta cost level g u w)
    {j : Fin (N + 1)} {x : ℝ} (hx : GapAt u w j x) (k : Fin (N + 1)) :
    bias F eta cost level g u w k =ᶠ[𝓝 x]
      (fun y => AdjacentBias.barBias F eta cost level g u w j y - if k = j then 0 else cost) := by
  filter_upwards [AdjacentHuberGenerator.gap_eventually hx] with y hy
  exact bias_eq_on_gap hc hb hy k

/-- The interpolation weight is the exact quadratic weight, not a coarse reward gap. -/
def weight (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (r : Fin N) (x : ℝ) : ℝ :=
  (pairDifference F eta cost level g u w r x + cost) / (2 * cost)

theorem generator_localBias (hb : Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (u r) (w r)) :
    GeneratorIdentity.generator F (localBias F eta cost level g u w r) x =
      (1 - weight F eta cost level g u w r x) *
        (AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.castSucc) x) +
      weight F eta cost level g u w r x *
        (AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.succ) x) +
      (x / F) / (2 * cost) * (deriv (pairDifference F eta cost level g u w r) x)^2 := by
  have hF := (hb r).parameter
  have hc : 0 < 2 * cost := by linarith [(hb r).cost_pos]
  have he : HuberPositivePart.epsilon (2 * cost) = cost := by
    unfold HuberPositivePart.epsilon; ring
  have hi := pairDifference_mem_Ioo hb r hx
  have hactive := AdjacentBias.activeAt_on_band (fun s => (hb s).ordered) hsep r hx.1 hx.2
  have hd k (ha : AdjacentBias.ActiveAt u w k x) :=
    AdjacentBias.barBias_twice_differentiable (cost := cost) hF hb.roots
      (AdjacentBias.component_twice_differentiable_of_active hF hb.roots
        ((hb r).lower_pos.trans hx.1) ha)
  have hl := AdjacentBias.generator_barBias_eq (cost := cost) hF hb.roots
    ((hb r).lower_pos.trans hx.1) hactive.1
  have hu := AdjacentBias.generator_barBias_eq (cost := cost) hF hb.roots
    ((hb r).lower_pos.trans hx.1) hactive.2
  have ht := ActivePairHuber.generator_smoothMaxBias (F := F) hc
    ((AdjacentBias.barBias_C1 hF hb.roots cost r.castSucc).differentiable one_ne_zero)
    ((AdjacentBias.barBias_C1 hF hb.roots cost r.succ).differentiable one_ne_zero)
    (hd _ hactive.1) (hd _ hactive.2)
    (by simpa only [AdjacentBias.adjacent_difference, he, pairDifference] using ne_of_gt hi.1)
    (by simpa only [AdjacentBias.adjacent_difference, he, pairDifference] using ne_of_lt hi.2)
  have hfirst : deriv (HuberPositivePart.psi (2 * cost))
      (pairDifference F eta cost level g u w r x) = weight F eta cost level g u w r x := by
    rw [HuberPositivePart.psi_deriv hc]
    unfold HuberPositivePart.slope weight
    rw [he]
    rw [max_eq_right (div_nonneg (by linarith [hi.1]) hc.le : 0 ≤ (pairDifference F eta cost level g u w r x + cost) / (2 * cost)),
      min_eq_right (by apply (div_le_iff₀ hc).mpr; linarith [hi.2])]
  have hsecond := HuberPositivePart.psi_second_deriv_middle hc (by simpa only [he] using hi)
  change deriv (deriv (HuberPositivePart.psi (2 * cost)))
    (pairDifference F eta cost level g u w r x) = _ at hsecond
  change GeneratorIdentity.generator F (smoothMax cost _ _) x = _
  rw [generator_smoothMax, ht]
  simp only [AdjacentBias.adjacent_difference,
    AdjacentHuberGenerator.adjacent_deriv_difference hF hb.roots] 
  change (1 - deriv (HuberPositivePart.psi (2 * cost)) (pairDifference F eta cost level g u w r x)) * _ +
    deriv (HuberPositivePart.psi (2 * cost)) (pairDifference F eta cost level g u w r x) * _ +
    (x / F) * deriv (deriv (HuberPositivePart.psi (2 * cost)))
      (pairDifference F eta cost level g u w r x) * _ = _
  rw [hfirst, hsecond]
  rw [show GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.castSucc) x =
    AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.castSucc) x by linarith,
    show GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.succ) x =
    AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.succ) x by linarith]
  dsimp only [pairDifference]
  ring

/-- Finite-cell arithmetic can check this literal weighted margin. No generator,
value, stochastic formula or regularity conclusion is an input. -/
def Margin (F eta cost : ℝ) (level : Fin (N + 1) → ℝ) (g u w : Fin N → ℝ) : Prop :=
  ∀ r x, x ∈ Ioo (u r) (w r) → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
    (x / F) / (2 * cost) * (deriv (pairDifference F eta cost level g u w r) x)^2 ≤
      (1 - weight F eta cost level g u w r x) * GeneratorIdentity.reward eta (level r.castSucc) x +
      weight F eta cost level g u w r x * GeneratorIdentity.reward eta (level r.succ) x -
      GeneratorIdentity.reward eta (level k) x

theorem generator_bias_le (hF : 1 < F) (hc : 0 < cost)
    (hb : Bands F eta cost level g u w) (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : Margin F eta cost level g u w) {x : ℝ} (hx : 0 < x)
    (hk : x ∉ AdjacentBiasGrowth.knots u w) (k : Fin (N + 1)) :
    GeneratorIdentity.generator F (bias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x ≤ AdjacentBias.gain eta level g := by
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hk
  rcases AdjacentHuberGenerator.band_or_gap (fun r => (hb r).ordered) hsep hu hw with
    ⟨r, hr⟩ | ⟨j, hj⟩
  · have he := bias_eventuallyEq_on_band hb hsep r hr k
    have ha := AdjacentBias.activeAt_on_band (fun s => (hb s).ordered) hsep r hr.1 hr.2
    by_cases hl : k = r.castSucc
    · subst k
      simp only [ite_true] at he
      rw [AdjacentHuberGenerator.generator_congr he F]
      exact (AdjacentBias.generator_barBias_eq hF hb.roots hx ha.1).le
    by_cases hh : k = r.succ
    · subst k
      simp only [ite_eq_right hl, ite_true] at he
      rw [AdjacentHuberGenerator.generator_congr he F]
      exact (AdjacentBias.generator_barBias_eq hF hb.roots hx ha.2).le
    simp only [ite_eq_right hl, ite_eq_right hh] at he
    rw [AdjacentHuberGenerator.generator_congr he F, generator_localBias hb hsep r hr]
    have hm' := hm r x hr k hl hh
    nlinarith
  · have he := bias_eventuallyEq_on_gap hc hb hj k
    rw [AdjacentHuberGenerator.generator_congr he F, AdjacentHuberGenerator.generator_sub_const]
    have ha := AdjacentHuberGenerator.gap_activeAt (fun r => (hb r).ordered) hj
    have hg := AdjacentBias.generator_barBias_eq (cost := cost) hF hb.roots hx ha
    have hr := AdjacentHuberGenerator.reward_max_on_gap hx.le hnonneg hlevel
      (fun r => (hb r).lower_lt_peak) (fun r => (hb r).peak_lt_upper) j hj k
    linarith

/-- A genuine two-sided growth bound, independent of the verification margin. -/
theorem uniform_generator_abs_bound (hF : 1 < F) (hc : 0 < cost)
    (hb : Bands F eta cost level g u w) (hsep : ∀ r s, r < s → w s ≤ u r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, 0 < x → x ∉ AdjacentBiasGrowth.knots u w →
      |GeneratorIdentity.generator F (bias F eta cost level g u w k) x| ≤ C * (1 + x) := by
  obtain ⟨D, hD, hd⟩ := AdjacentBiasGrowth.uniform_bounds (cost := cost) hF hb.roots
  let G := AdjacentBiasGrowth.generatorGrowth eta level g
  have hG : 0 ≤ G := AdjacentBiasGrowth.generatorGrowth_nonneg eta level g
  let H := 2 * G + (D + D)^2 / (F * (2 * cost))
  have hFp : 0 < F := lt_trans zero_lt_one hF
  have hE : 0 ≤ (D + D)^2 / (F * (2 * cost)) := by positivity
  have hGH : G ≤ H := by dsimp [H]; linarith
  refine ⟨H, by dsimp [H]; positivity, fun k x hx hk => ?_⟩
  have hbar (j : Fin (N + 1)) := AdjacentBiasGrowth.generator_abs_le (cost := cost) hF hb.roots hx hk j
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hk
  have htwice (j : Fin (N + 1)) :
      DifferentiableAt ℝ (deriv (AdjacentBias.barBias F eta cost level g u w j)) x :=
    ((AdjacentBiasGrowth.barBias_C2_away hF hb.roots hk j).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbig (j : Fin (N + 1)) :
      |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x| ≤ H * (1 + x) :=
    (hbar j).trans (mul_le_mul_of_nonneg_right hGH (by linarith))
  rcases AdjacentHuberGenerator.band_or_gap (fun r => (hb r).ordered) hsep hu hw with
    ⟨r, hr⟩ | ⟨j, hj⟩
  · have he := bias_eventuallyEq_on_band hb hsep r hr k
    by_cases hl : k = r.castSucc
    · simp only [ite_eq_left hl] at he
      rw [AdjacentHuberGenerator.generator_congr he F]
      exact hbig _
    by_cases hh : k = r.succ
    · simp only [ite_eq_right hl, ite_eq_left hh] at he
      rw [AdjacentHuberGenerator.generator_congr he F]
      exact hbig _
    simp only [ite_eq_right hl, ite_eq_right hh] at he
    rw [AdjacentHuberGenerator.generator_congr he F]
    change |GeneratorIdentity.generator F (smoothMax cost _ _) x| ≤ _
    rw [generator_smoothMax]
    have hi := pairDifference_mem_Ioo hb r hr
    have heps : HuberPositivePart.epsilon (2 * cost) = cost := by
      unfold HuberPositivePart.epsilon; ring
    have hs := AdjacentHuberGenerator.generator_smoothMax_abs_le hFp
      (by linarith : 0 < 2 * cost) hx.le
      ((AdjacentBias.barBias_C1 hF hb.roots cost r.castSucc).differentiable one_ne_zero)
      ((AdjacentBias.barBias_C1 hF hb.roots cost r.succ).differentiable one_ne_zero)
      (htwice _) (htwice _)
      (by simpa only [AdjacentBias.adjacent_difference, heps, pairDifference] using ne_of_gt hi.1)
      (by simpa only [AdjacentBias.adjacent_difference, heps, pairDifference] using ne_of_lt hi.2)
      (hd r.castSucc x hx.le).1 (hd r.succ x hx.le).1
    calc
      _ ≤ G * (1 + x) + G * (1 + x) + ((D + D)^2 / (F * (2 * cost))) * x :=
        hs.trans (add_le_add (add_le_add (hbar _) (hbar _)) le_rfl)
      _ ≤ H * (1 + x) := by dsimp [H]; nlinarith
  · rw [AdjacentHuberGenerator.generator_congr (bias_eventuallyEq_on_gap hc hb hj k) F,
      AdjacentHuberGenerator.generator_sub_const]
    exact hbig _

/-- Positive compact second-derivative bounds follow from the genuine
absolute generator growth and the proved global slope bounds. -/
theorem compact_second_bound (hF : 1 < F) (hc : 0 < cost)
    (hb : Bands F eta cost level g u w) (hsep : ∀ r s, r < s → w s ≤ u r)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ L : ℝ, ∀ k x, x ∈ Icc a b → x ∉ AdjacentBiasGrowth.knots u w →
      |deriv (deriv (bias F eta cost level g u w k)) x| ≤ L := by
  obtain ⟨K, _, hK⟩ := uniform_bounds hF hc hb.roots
  obtain ⟨C, hC, hgen⟩ := uniform_generator_abs_bound hF hc hb hsep
  refine ⟨((C + K) * (1 + b)) / (a / F), fun k x hx hk => ?_⟩
  exact CIRBiasRegularity.second_deriv_abs_le (lt_trans zero_lt_one hF) ha hx hC
    (hK k x (ha.le.trans hx.1)).1 (hgen k x (ha.trans_le hx.1) hk)

end ItoPort.WideAdjacentHuber
