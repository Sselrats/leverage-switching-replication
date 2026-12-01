import ItoPort.TaylorPartition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Taylor bounds across finitely many nonsmooth second derivatives

The finite-exception mean-value inequality below is proved by splitting at
each exceptional point and adding interval lengths. Differentiability is
required only off the finite set, and continuity is retained at the knots.
Applied to the first derivative of a `C¹`, piecewise `C²` function, it gives
the Lipschitz estimate needed for a uniform quadratic Taylor bound.
-/

noncomputable section

namespace ItoPort.PiecewiseTaylor

open Set Filter
open scoped BigOperators Topology NNReal

/-- The mean-value inequality with finitely many exceptional interior points.
There is no differentiability hypothesis at the exceptional points. -/
theorem abs_sub_le_mul_of_deriv_bound_off_finset
    (S : Finset ℝ) {g : ℝ → ℝ} {K a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, x ∉ S → DifferentiableAt ℝ g x)
    (hbound : ∀ x ∈ Ioo a b, x ∉ S → |deriv g x| ≤ K) :
    |g b - g a| ≤ K * (b - a) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hab
    · simp
    · obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope g hab hcont
        (fun x hx => (hdiff x hx (by simp)).differentiableWithinAt)
      have hb := hbound c hc (by simp)
      rw [heq, abs_div, abs_of_pos (sub_pos.mpr hab)] at hb
      exact (div_le_iff₀ (sub_pos.mpr hab)).1 hb
  | @insert c S hc ih =>
    by_cases hcinside : c ∈ Ioo a b
    · have hleft : |g c - g a| ≤ K * (c - a) := by
        apply ih hcinside.1.le
          (hcont.mono (Icc_subset_Icc le_rfl hcinside.2.le))
        · intro x hx hxS
          apply hdiff x ⟨hx.1, hx.2.trans hcinside.2⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt hx.2, hxS⟩
        · intro x hx hxS
          apply hbound x ⟨hx.1, hx.2.trans hcinside.2⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt hx.2, hxS⟩
      have hright : |g b - g c| ≤ K * (b - c) := by
        apply ih hcinside.2.le
          (hcont.mono (Icc_subset_Icc hcinside.1.le le_rfl))
        · intro x hx hxS
          apply hdiff x ⟨hcinside.1.trans hx.1, hx.2⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_gt hx.1, hxS⟩
        · intro x hx hxS
          apply hbound x ⟨hcinside.1.trans hx.1, hx.2⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_gt hx.1, hxS⟩
      calc
        |g b - g a| ≤ |g b - g c| + |g c - g a| := abs_sub_le _ _ _
        _ ≤ K * (b - c) + K * (c - a) := add_le_add hright hleft
        _ = K * (b - a) := by ring
    · apply ih hab hcont
      · intro x hx hxS
        apply hdiff x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hcinside (h ▸ hx), hxS⟩
      · intro x hx hxS
        apply hbound x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hcinside (h ▸ hx), hxS⟩

/-- A continuous function with bounded derivative off a finite set is
Lipschitz on the closed interval, including its exceptional points. -/
theorem lipschitzOnWith_of_deriv_bound_off_finset
    (S : Finset ℝ) {g : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, x ∉ S → DifferentiableAt ℝ g x)
    (hbound : ∀ x ∈ Ioo a b, x ∉ S → |deriv g x| ≤ K) :
    LipschitzOnWith K g (Icc a b) := by
  have hpair (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
      (hxy : x ≤ y) : |g y - g x| ≤ (K : ℝ) * (y - x) := by
    apply abs_sub_le_mul_of_deriv_bound_off_finset S hxy
      (hcont.mono (Icc_subset_Icc hx.1 hy.2))
    · intro z hz hzS
      exact hdiff z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩ hzS
    · intro z hz hzS
      exact hbound z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩ hzS
  apply lipschitzOnWith_iff_dist_le_mul.2
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · simpa only [Real.dist_eq, abs_sub_comm (g x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr hxy)] using hpair x hx y hy hxy
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] using
      hpair y hy x hx hyx

/-- `C¹` on an open neighborhood, `C²` off finitely many knots, and a
bounded second derivative off those knots imply a genuinely Lipschitz
first derivative. -/
theorem deriv_lipschitzOnWith
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ x ∈ Icc a b, x ∉ S → |iteratedDeriv 2 f x| ≤ K) :
    LipschitzOnWith K (deriv f) (Icc a b) := by
  have hopen : IsOpen (U \ (S : Set ℝ)) := hU.sdiff S.isClosed
  apply lipschitzOnWith_of_deriv_bound_off_finset S
    ((hf1.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hsub)
  · intro x hx hxS
    have hmem : x ∈ U \ (S : Set ℝ) := ⟨hsub (Ioo_subset_Icc_self hx), hxS⟩
    exact ((hf2.deriv_of_isOpen hopen (m := 1) (by norm_num)).contDiffAt
      (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
  · intro x hx hxS
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hbound x (Ioo_subset_Icc_self hx) hxS

/-- A Lipschitz first derivative gives a uniform quadratic bound on the
actual first-order Taylor error. The constant `K` is sufficient here;
no second derivative is required at the expansion point. -/
theorem abs_firstOrderRemainder_le_of_deriv_lipschitz
    {f : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ f z)
    (hlip : LipschitzOnWith K (deriv f) (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x - deriv f x * (y - x)| ≤ (K : ℝ) * (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun z => f z - deriv f x * z
  have hseg : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hg (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivWithinAt g (deriv f z - deriv f x) (uIcc x y) z := by
    simpa only [g, Pi.sub_def, id_eq, mul_one] using
      ((hdiff z (hseg hz)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul (deriv f x))).hasDerivWithinAt
  have hgb (z : ℝ) (hz : z ∈ uIcc x y) :
      ‖deriv f z - deriv f x‖ ≤ (K : ℝ) * |y - x| := by
    have hb := hlip.dist_le_mul z (hseg hz) x hx
    rw [Real.dist_eq, Real.dist_eq] at hb
    simpa only [Real.norm_eq_abs] using hb.trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) K.coe_nonneg)
  have hb := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hgb left_mem_uIcc right_mem_uIcc
  have hid : g y - g x = f y - f x - deriv f x * (y - x) := by dsimp [g]; ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  calc
    _ ≤ (K : ℝ) * |y - x| * |y - x| := hb
    _ = (K : ℝ) * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The first-order Taylor estimate under the actual piecewise-`C²`
assumptions; Lipschitz continuity is a conclusion proved above. -/
theorem abs_firstOrderRemainder_le
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x - deriv f x * (y - x)| ≤ (K : ℝ) * (y - x) ^ 2 :=
  abs_firstOrderRemainder_le_of_deriv_lipschitz
    (fun z hz => (hf1.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num))
    (deriv_lipschitzOnWith hU hf1 S hf2 hsub hbound) hx hy

/-- A second-derivative representative with the explicit value zero at
the knots. This does not assert twice differentiability at a knot. -/
def secondDerivative (f : ℝ → ℝ) (S : Finset ℝ) (x : ℝ) : ℝ :=
  if x ∈ S then 0 else iteratedDeriv 2 f x

theorem abs_secondDerivative_le
    (f : ℝ → ℝ) (S : Finset ℝ) {a b : ℝ} {K : ℝ≥0}
    (hbound : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |secondDerivative f S x| ≤ K := by
  unfold secondDerivative
  split_ifs with h
  · simp
  · exact hbound x hx h

/-- Uniform quadratic control across knots, with the explicit second
derivative representative above. -/
theorem abs_secondOrderRemainder_le
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x - deriv f x * (y - x) -
      (1 / 2 : ℝ) * secondDerivative f S x * (y - x) ^ 2| ≤
        (3 / 2 : ℝ) * K * (y - x) ^ 2 := by
  have hfirst := abs_firstOrderRemainder_le hU hf1 S hf2 hsub hbound hx hy
  have hsecond := abs_secondDerivative_le f S hbound hx
  have hmul := mul_le_mul_of_nonneg_right hsecond (sq_nonneg (y - x))
  calc
    _ ≤ |f y - f x - deriv f x * (y - x)| +
        |(1 / 2 : ℝ) * secondDerivative f S x * (y - x) ^ 2| := abs_sub _ _
    _ ≤ (3 / 2 : ℝ) * K * (y - x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (y - x))]
      nlinarith

/-- Uniform `o((y-x)²)` away from a fixed neighborhood of the knots.
Only the expansion point is required to be `ρ` away; the small increment
forces the entire connecting segment to stay `ρ/2` away.

The uniform modulus comes from compactness and the genuine second
derivative, rather than an assumed Taylor remainder estimate. -/
theorem exists_uniform_quadraticRemainder_bound_away
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ρ / 2 ∧
      ∀ x ∈ Icc a b, (∀ c ∈ S, ρ ≤ |x - c|) →
      ∀ y ∈ Icc a b, |y - x| ≤ δ →
        |TaylorPartition.quadraticRemainder f x y| ≤ (ε / 2) * (y - x) ^ 2 := by
  let C : Set ℝ := Icc a b ∩ {x | ∀ c ∈ S, ρ / 2 ≤ |x - c|}
  have hclosed : IsClosed {x : ℝ | ∀ c ∈ S, ρ / 2 ≤ |x - c|} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  have hC : IsCompact C := isCompact_Icc.inter_right hclosed
  have hopen : IsOpen (U \ (S : Set ℝ)) := hU.sdiff S.isClosed
  have hCU : C ⊆ U \ (S : Set ℝ) := by
    intro x hx
    refine ⟨hsub hx.1, ?_⟩
    intro hxS
    have hb := hx.2 x hxS
    simp only [sub_self, abs_zero] at hb
    linarith
  have hcont : ContinuousOn (iteratedDeriv 2 f) C := by
    have hc := hf2.continuousOn_iteratedDerivWithin (m := 2) (by norm_num)
      hopen.uniqueDiffOn
    apply (hc.mono hCU).congr
    intro x hx
    exact (iteratedDerivWithin_eq_iteratedDeriv hopen.uniqueDiffOn
      (hf2.contDiffAt (hopen.mem_nhds (hCU hx))) (hCU hx)).symm
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    (hC.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨min r (ρ / 2), lt_min hr (by positivity), min_le_right _ _, ?_⟩
  intro x hx haway y hy hxy
  have hsegC : uIcc x y ⊆ C := by
    intro z hz
    refine ⟨uIcc_subset_Icc hx hy hz, ?_⟩
    intro c hc
    have hzx : |z - x| ≤ ρ / 2 :=
      (abs_sub_left_of_mem_uIcc hz).trans (hxy.trans (min_le_right _ _))
    have htri := abs_sub_le x z c
    rw [abs_sub_comm x z] at htri
    have hxc := haway c hc
    linarith
  by_cases heq : x = y
  · subst y
    simp
  obtain ⟨z, hz, hrem⟩ := TaylorPartition.quadraticRemainder_eq_second_deriv_sub
    hopen hf2 heq (hsegC.trans hCU)
  have hzseg : z ∈ uIcc x y := Ioo_subset_Icc_self hz
  have hzx : dist z x ≤ r := by
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hzseg).trans (hxy.trans (min_le_left _ _))
  have hos := huc z (hsegC hzseg) x (hsegC left_mem_uIcc) hzx
  rw [Real.dist_eq] at hos
  rw [hrem, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg (y - x))]
  nlinarith [mul_le_mul_of_nonneg_right hos (sq_nonneg (y - x))]

end ItoPort.PiecewiseTaylor
