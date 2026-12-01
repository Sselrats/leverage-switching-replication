import Switching.ActivePairBias

/-!
# The actual unmasked adjacent-pair bias family

Finite sums of the actual extended pair biases give the manuscript's `bar U`.
Adjacent differences are the actual pair differences. On the continuation
region of a label, the derivative-based generator telescopes to the sum of
pair gains. Global C1 regularity and second differentiability away from the
finite collection of pair contacts are proved from the actual primitives.

This family is not yet the all-jump common-strip certificate: inactive
labels still require the separate smoothing and gluing construction.
-/

noncomputable section
namespace Switching.AdjacentBias
open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ}

def chi (label x : ℝ) : ℝ := -(label ^ 2 / 2) * x

def component (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (k : Fin (N + 1)) (r : Fin N) (x : ℝ) : ℝ :=
  if r.val < k.val then
    ActivePairBias.upperBias F eta (level r.castSucc) (level r.succ) (g r) (w r) x
  else
    ActivePairBias.lowerBias F eta cost (level r.castSucc) (level r.succ) (g r) (u r) x

def barBias (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : ℝ :=
  chi (level 0) x + ∑ r, (component F eta cost level g u w k r x - chi (level r.castSucc) x)

def gain (eta : ℝ) (level : Fin (N + 1) → ℝ) (g : Fin N → ℝ) : ℝ :=
  PairCost.meanReward eta (level 0) + ∑ r, (g r - PairCost.meanReward eta (level r.castSucc))

/-- Only the actual positive root equations are needed for regularity. -/
structure Roots (F eta : ℝ) (level : Fin (N + 1) → ℝ) (g u w : Fin N → ℝ) : Prop where
  lower_pos : ∀ r, 0 < u r
  upper_pos : ∀ r, 0 < w r
  lower_root : ∀ r, PairArea.curve F eta (level r.castSucc) (level r.succ) (u r) = g r
  upper_root : ∀ r, PairArea.curve F eta (level r.castSucc) (level r.succ) (w r) = g r

/-- The selected pair primitive is on its exact equation branch at `x`. -/
def ActiveAt (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : Prop :=
  (∀ r, r.val < k.val → x < w r) ∧ (∀ r, k.val ≤ r.val → u r < x)

theorem switch_sum_adjacent (lo hi : Fin N → ℝ) (r : Fin N) :
    (∑ s, if s.val < r.succ.val then hi s else lo s) -
      (∑ s, if s.val < r.castSucc.val then hi s else lo s) = hi r - lo r := by
  classical
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
    by_cases hlt : s.val < r.val
    · simp only [Fin.val_succ, Fin.val_castSucc, hlt,
        show s.val < r.val + 1 by omega, ite_eq_left, sub_self]
    · simp only [Fin.val_succ, Fin.val_castSucc, hlt,
        show ¬s.val < r.val + 1 by omega, sub_self]
  · simp

theorem adjacent_difference (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (r : Fin N) (x : ℝ) :
    barBias F eta cost level g u w r.succ x - barBias F eta cost level g u w r.castSucc x =
      ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
        (g r) (u r) (w r) x := by
  have h := switch_sum_adjacent
    (fun s => ActivePairBias.lowerBias F eta cost (level s.castSucc) (level s.succ) (g s) (u s) x)
    (fun s => ActivePairBias.upperBias F eta (level s.castSucc) (level s.succ) (g s) (w s) x) r
  simp only [barBias, Finset.sum_sub_distrib, component, ActivePairBias.difference]
  linarith

theorem sum_adjacent_differences (f : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (∑ r : Fin N, if r.val < k.val then f r.succ - f r.castSucc else 0) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ r ih =>
    have h := switch_sum_adjacent (fun _ => 0) (fun s => f s.succ - f s.castSucc) r
    rw [ih] at h
    linarith

theorem chi_hasDerivAt (label x : ℝ) : HasDerivAt (chi label) (-(label ^ 2 / 2)) x := by
  change HasDerivAt (fun y : ℝ => -(label ^ 2 / 2) * y) _ x
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-(label ^ 2 / 2))

theorem chi_deriv (label : ℝ) : deriv (chi label) = fun _ => -(label ^ 2 / 2) :=
  funext (fun x => (chi_hasDerivAt label x).deriv)

theorem chi_C1 (label : ℝ) : ContDiff ℝ 1 (chi label) := contDiff_const.mul contDiff_id

theorem chi_second_differentiable (label x : ℝ) : DifferentiableAt ℝ (deriv (chi label)) x := by
  rw [chi_deriv]
  exact differentiableAt_const _

theorem generator_chi (F eta label x : ℝ) :
    GeneratorIdentity.generator F (chi label) x =
      PairCost.meanReward eta label - GeneratorIdentity.reward eta label x := by
  simp only [GeneratorIdentity.generator, chi_deriv, deriv_const, mul_zero, add_zero,
    PairCost.meanReward, GeneratorIdentity.reward]
  ring

theorem generator_add {f h : ℝ → ℝ} (F x : ℝ) (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) (hdf : DifferentiableAt ℝ (deriv f) x)
    (hdh : DifferentiableAt ℝ (deriv h) x) :
    GeneratorIdentity.generator F (fun y => f y + h y) x =
      GeneratorIdentity.generator F f x + GeneratorIdentity.generator F h x := by
  have hd : deriv (fun y => f y + h y) = fun y => deriv f y + deriv h y :=
    funext fun y => deriv_add (hf y) (hh y)
  simp only [GeneratorIdentity.generator, hd, deriv_fun_add hdf hdh]
  ring

theorem generator_sub {f h : ℝ → ℝ} (F x : ℝ) (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) (hdf : DifferentiableAt ℝ (deriv f) x)
    (hdh : DifferentiableAt ℝ (deriv h) x) :
    GeneratorIdentity.generator F (fun y => f y - h y) x =
      GeneratorIdentity.generator F f x - GeneratorIdentity.generator F h x := by
  have hd : deriv (fun y => f y - h y) = fun y => deriv f y - deriv h y :=
    funext fun y => deriv_sub (hf y) (hh y)
  simp only [GeneratorIdentity.generator, hd, deriv_fun_sub hdf hdh]
  ring

theorem generator_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (F x : ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (hdf : ∀ i, DifferentiableAt ℝ (deriv (f i)) x) :
    GeneratorIdentity.generator F (fun y => ∑ i, f i y) x =
      ∑ i, GeneratorIdentity.generator F (f i) x := by
  have hd : deriv (fun y => ∑ i, f i y) = fun y => ∑ i, deriv (f i) y :=
    funext fun y => deriv_fun_sum (fun i _ => hf i y)
  simp only [GeneratorIdentity.generator, hd, deriv_fun_sum (fun i _ => hdf i),
    Finset.mul_sum, Finset.sum_add_distrib]

theorem component_C1 {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (cost : ℝ) (k : Fin (N + 1)) (r : Fin N) :
    ContDiff ℝ 1 (component F eta cost level g u w k r) := by
  unfold component
  split_ifs
  · exact ActivePairBias.upperBias_C1 hF (hr.upper_pos r) (hr.upper_root r)
  · exact ActivePairBias.lowerBias_C1 hF (hr.lower_pos r) (hr.lower_root r) cost

theorem barBias_C1 {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (cost : ℝ) (k : Fin (N + 1)) :
    ContDiff ℝ 1 (barBias F eta cost level g u w k) :=
  (chi_C1 _).add (ContDiff.sum (fun r _ => (component_C1 hF hr cost k r).sub (chi_C1 _)))

theorem barBias_deriv {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (cost : ℝ) (k : Fin (N + 1)) :
    deriv (barBias F eta cost level g u w k) = fun x =>
      deriv (chi (level 0)) x +
        ∑ r, (deriv (component F eta cost level g u w k r) x - deriv (chi (level r.castSucc)) x) := by
  funext x
  exact (((chi_C1 (level 0)).differentiable one_ne_zero x).hasDerivAt.add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
      ((component_C1 hF hr cost k r).differentiable one_ne_zero x).hasDerivAt.sub
        ((chi_C1 (level r.castSucc)).differentiable one_ne_zero x).hasDerivAt))).deriv

theorem component_twice_differentiable_of_active {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (ha : ActiveAt u w k x) (r : Fin N) :
    DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x := by
  unfold component
  by_cases h : r.val < k.val
  · simp only [ite_eq_left h, ActivePairBias.upperBias]
    exact (ActivePairBias.primitive_second_hasDerivAt_of_lt hF (hr.upper_pos r)
      (hr.upper_root r) hx (ha.1 r h)).differentiableAt
  · simp only [ite_eq_right h, ActivePairBias.lowerBias, deriv_const_add']
    exact (ActivePairBias.primitive_second_hasDerivAt_of_gt hF (hr.lower_pos r)
      (hr.lower_root r) (ha.2 r (Nat.le_of_not_gt h))).differentiableAt

theorem component_generator_of_active {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (ha : ActiveAt u w k x) (r : Fin N) :
    GeneratorIdentity.generator F (component F eta cost level g u w k r) x =
      g r - (if r.val < k.val then GeneratorIdentity.reward eta (level r.succ) x
        else GeneratorIdentity.reward eta (level r.castSucc) x) := by
  unfold component
  by_cases h : r.val < k.val
  · simp only [ite_eq_left h, ActivePairBias.upperBias]
    exact ActivePairBias.generator_primitive_of_lt hF (hr.upper_pos r)
      (hr.upper_root r) hx (ha.1 r h)
  · simp only [ite_eq_right h, ActivePairBias.generator_lowerBias]
    exact ActivePairBias.generator_primitive_of_gt hF (hr.lower_pos r)
      (hr.lower_root r) (ha.2 r (Nat.le_of_not_gt h))

theorem barBias_twice_differentiable {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w)
    (hd : ∀ r, DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x) :
    DifferentiableAt ℝ (deriv (barBias F eta cost level g u w k)) x := by
  rw [barBias_deriv hF hr]
  exact (chi_second_differentiable _ x).add
    (DifferentiableAt.fun_sum (fun r _ => (hd r).sub (chi_second_differentiable _ x)))

theorem barBias_generator_sum {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w)
    (hd : ∀ r, DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x) :
    GeneratorIdentity.generator F (barBias F eta cost level g u w k) x =
      GeneratorIdentity.generator F (chi (level 0)) x +
        ∑ r, (GeneratorIdentity.generator F (component F eta cost level g u w k r) x -
          GeneratorIdentity.generator F (chi (level r.castSucc)) x) := by
  let f r y := component F eta cost level g u w k r y - chi (level r.castSucc) y
  have hf r : Differentiable ℝ (f r) :=
    ((component_C1 hF hr cost k r).sub (chi_C1 _)).differentiable one_ne_zero
  have hdf r : DifferentiableAt ℝ (deriv (f r)) x := by
    have he : deriv (f r) = fun y => deriv (component F eta cost level g u w k r) y -
        deriv (chi (level r.castSucc)) y := funext fun y =>
      deriv_fun_sub ((component_C1 hF hr cost k r).differentiable one_ne_zero y)
        ((chi_C1 _).differentiable one_ne_zero y)
    rw [he]
    exact (hd r).sub (chi_second_differentiable _ x)
  have hs : DifferentiableAt ℝ (deriv (fun y => ∑ r, f r y)) x := by
    have he : deriv (fun y => ∑ r, f r y) = fun y => ∑ r, deriv (f r) y :=
      funext fun y => deriv_fun_sum (fun r _ => hf r y)
    rw [he]
    exact DifferentiableAt.fun_sum (fun r _ => hdf r)
  change GeneratorIdentity.generator F (fun y => chi (level 0) y + ∑ r, f r y) x = _
  rw [generator_add F x ((chi_C1 _).differentiable one_ne_zero)
    (Differentiable.fun_sum (fun r _ => hf r)) (chi_second_differentiable _ x) hs,
    generator_sum f F x hf hdf]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact generator_sub F x ((component_C1 hF hr cost k r).differentiable one_ne_zero)
    ((chi_C1 _).differentiable one_ne_zero) (hd r) (chi_second_differentiable _ x)

/-- The actual generator telescopes; its equality is a conclusion, not an
assumption about the assembled family. -/
theorem generator_barBias_eq {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (ha : ActiveAt u w k x) :
    GeneratorIdentity.generator F (barBias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x = gain eta level g := by
  rw [barBias_generator_sum hF hr (component_twice_differentiable_of_active hF hr hx ha)]
  simp only [generator_chi F eta, component_generator_of_active hF hr hx ha]
  have htel := sum_adjacent_differences (fun k => GeneratorIdentity.reward eta (level k) x) k
  have hterm : ∀ r : Fin N,
      g r - (if r.val < k.val then GeneratorIdentity.reward eta (level r.succ) x
        else GeneratorIdentity.reward eta (level r.castSucc) x) -
          (PairCost.meanReward eta (level r.castSucc) - GeneratorIdentity.reward eta (level r.castSucc) x) =
      (g r - PairCost.meanReward eta (level r.castSucc)) -
        (if r.val < k.val then GeneratorIdentity.reward eta (level r.succ) x -
          GeneratorIdentity.reward eta (level r.castSucc) x else 0) := by
    intro r
    split_ifs <;> ring
  simp only [hterm, Finset.sum_sub_distrib]
  unfold gain
  rw [Finset.sum_sub_distrib]
  linarith

theorem component_twice_differentiable_ae {μ : Measure ℝ} {F eta : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} (hF : 1 < F)
    (hr : Roots F eta level g u w) (hμ : μ ≪ volume.restrict (Ioi 0))
    (cost : ℝ) (k : Fin (N + 1)) (r : Fin N) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x := by
  unfold component
  split_ifs
  · exact ActivePairBias.upperBias_twice_differentiable_ae hF (hr.upper_pos r) (hr.upper_root r) hμ
  · exact ActivePairBias.lowerBias_twice_differentiable_ae hF (hr.lower_pos r) (hr.lower_root r) hμ

theorem barBias_twice_differentiable_ae {μ : Measure ℝ} {F eta : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} (hF : 1 < F)
    (hr : Roots F eta level g u w) (hμ : μ ≪ volume.restrict (Ioi 0))
    (cost : ℝ) (k : Fin (N + 1)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (barBias F eta cost level g u w k)) x := by
  have hd : ∀ᵐ x ∂μ, ∀ r, DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x :=
    ae_all_iff.mpr (component_twice_differentiable_ae hF hr hμ cost k)
  exact hd.mono fun _ hx => barBias_twice_differentiable hF hr hx

theorem activeAt_on_band {u w : Fin N → ℝ} (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) {x : ℝ}
    (hux : u r < x) (hxw : x < w r) :
    ActiveAt u w r.castSucc x ∧ ActiveAt u w r.succ x := by
  have hleft : ∀ s : Fin N, s < r → x < w s := by
    intro s hsr
    exact hxw.trans_le ((hsep s r hsr).trans (huw s).le)
  have hright : ∀ s : Fin N, r < s → u s < x := by
    intro s hrs
    exact ((huw s).trans_le (hsep r s hrs)).trans hux
  constructor
  · constructor
    · intro s hs
      exact hleft s hs
    · intro s hs
      by_cases hsr : s = r
      · simpa only [hsr] using hux
      · exact hright s (show r < s by
          change r.val < s.val
          change r.val ≤ s.val at hs
          have := Fin.val_ne_of_ne hsr
          omega)
  · constructor
    · intro s hs
      by_cases hsr : s = r
      · simpa only [hsr] using hxw
      · exact hleft s (show s < r by
          change s.val < r.val
          have := Fin.val_ne_of_ne hsr
          change s.val < r.val + 1 at hs
          omega)
    · intro s hs
      exact hright s (show r < s by change r.val < s.val; change r.val + 1 ≤ s.val at hs; omega)

/-- Inside a separated pair band, both labels of that pair satisfy the
same assembled generator equation. Only the contact endpoints are excluded. -/
theorem generator_barBias_on_band {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N)
    (hux : u r < x) (hxw : x < w r) :
    (GeneratorIdentity.generator F (barBias F eta cost level g u w r.castSucc) x +
      GeneratorIdentity.reward eta (level r.castSucc) x = gain eta level g) ∧
    (GeneratorIdentity.generator F (barBias F eta cost level g u w r.succ) x +
      GeneratorIdentity.reward eta (level r.succ) x = gain eta level g) := by
  obtain ⟨hl, hh⟩ := activeAt_on_band huw hsep r hux hxw
  exact ⟨generator_barBias_eq hF hr ((hr.lower_pos r).trans hux) hl,
    generator_barBias_eq hF hr ((hr.lower_pos r).trans hux) hh⟩

theorem reward_difference (eta a b x : ℝ) :
    GeneratorIdentity.reward eta b x - GeneratorIdentity.reward eta a x =
      (b - a) * (eta - (a + b) / 2 * x) := by
  unfold GeneratorIdentity.reward
  ring

/-- Concavity of the quadratic reward locates every instantaneous maximizing
label relative to all adjacent crossings. No optimal-control input is used. -/
theorem activeAt_of_reward_max {eta x : ℝ} {level : Fin (N + 1) → ℝ}
    {u w : Fin N → ℝ} {k : Fin (N + 1)} (hx : 0 ≤ x)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hup : ∀ r, u r < PairArea.peak eta (level r.castSucc) (level r.succ))
    (hpw : ∀ r, PairArea.peak eta (level r.castSucc) (level r.succ) < w r)
    (hbest : ∀ j, GeneratorIdentity.reward eta (level j) x ≤ GeneratorIdentity.reward eta (level k) x) :
    ActiveAt u w k x := by
  have hm (r : Fin N) : 0 < (level r.castSucc + level r.succ) / 2 := by
    have ha := hnonneg r.castSucc
    have hb := hlevel (show r.castSucc < r.succ by change r.val < r.val + 1; omega)
    linarith
  constructor
  · intro r hr
    have hak : level r.castSucc < level k := hlevel hr
    have hbk : level r.succ ≤ level k := hlevel.monotone (show r.succ ≤ k by
      change r.val + 1 ≤ k.val; omega)
    have hprod : 0 ≤ (level k - level r.castSucc) *
        (eta - (level r.castSucc + level k) / 2 * x) := by
      rw [← reward_difference]
      exact sub_nonneg.mpr (hbest r.castSucc)
    have hf := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hak)
    have hp : x ≤ PairArea.peak eta (level r.castSucc) (level r.succ) := by
      apply (le_div_iff₀ (hm r)).mpr
      have hmultiply := mul_nonneg (sub_nonneg.mpr hbk) hx
      nlinarith
    exact hp.trans_lt (hpw r)
  · intro r hr
    have hka : level k ≤ level r.castSucc := hlevel.monotone hr
    have hkb : level k < level r.succ := hlevel (show k < r.succ by
      change k.val < r.val + 1; omega)
    have hprod : (level r.succ - level k) *
        (eta - (level k + level r.succ) / 2 * x) ≤ 0 := by
      rw [← reward_difference]
      exact sub_nonpos.mpr (hbest r.succ)
    have hf := nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hkb)
    have hp : PairArea.peak eta (level r.castSucc) (level r.succ) ≤ x := by
      apply (div_le_iff₀ (hm r)).mpr
      have hmultiply := mul_nonneg (sub_nonneg.mpr hka) hx
      nlinarith
    exact (hup r).trans_le hp

/-- In particular the instantaneous best label satisfies the exact equation
outside the bands (and wherever it remains best inside one). -/
theorem generator_barBias_of_reward_max {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {k : Fin (N + 1)}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hup : ∀ r, u r < PairArea.peak eta (level r.castSucc) (level r.succ))
    (hpw : ∀ r, PairArea.peak eta (level r.castSucc) (level r.succ) < w r)
    (hbest : ∀ j, GeneratorIdentity.reward eta (level j) x ≤ GeneratorIdentity.reward eta (level k) x) :
    GeneratorIdentity.generator F (barBias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x = gain eta level g :=
  generator_barBias_eq hF hr hx (activeAt_of_reward_max hx.le hnonneg hlevel hup hpw hbest)

theorem component_twice_differentiable_away {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (k : Fin (N + 1)) (r : Fin N) (hxu : x ≠ u r) (hxw : x ≠ w r) :
    DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x := by
  unfold component
  split_ifs
  · change DifferentiableAt ℝ (deriv (ActivePairBias.primitive F eta
      (level r.castSucc) (level r.succ) (g r) (w r))) x
    rcases lt_or_gt_of_ne hxw with h | h
    · exact (ActivePairBias.primitive_second_hasDerivAt_of_lt hF (hr.upper_pos r)
        (hr.upper_root r) hx h).differentiableAt
    · exact (ActivePairBias.primitive_second_hasDerivAt_of_gt hF (hr.upper_pos r)
        (hr.upper_root r) h).differentiableAt
  · simp only [ActivePairBias.lowerBias, deriv_const_add']
    rcases lt_or_gt_of_ne hxu with h | h
    · exact (ActivePairBias.primitive_second_hasDerivAt_of_lt hF (hr.lower_pos r)
        (hr.lower_root r) hx h).differentiableAt
    · exact (ActivePairBias.primitive_second_hasDerivAt_of_gt hF (hr.lower_pos r)
        (hr.lower_root r) h).differentiableAt

theorem barBias_twice_differentiable_away {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (hx : 0 < x)
    (hxu : ∀ r, x ≠ u r) (hxw : ∀ r, x ≠ w r) (k : Fin (N + 1)) :
    DifferentiableAt ℝ (deriv (barBias F eta cost level g u w k)) x :=
  barBias_twice_differentiable hF hr (fun r =>
    component_twice_differentiable_away hF hr hx k r (hxu r) (hxw r))

theorem generator_chi_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun x : ℝ => x) μ) (F eta label : ℝ) :
    Integrable (GeneratorIdentity.generator F (chi label)) μ := by
  have he : GeneratorIdentity.generator F (chi label) =
      fun x => PairCost.meanReward eta label - GeneratorIdentity.reward eta label x :=
    funext (generator_chi F eta label)
  rw [he]
  exact (integrable_const (PairCost.meanReward eta label)).sub
    (GeneratorIntegrability.reward_integrable hid eta label)

theorem component_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0))
    (cost : ℝ) (k : Fin (N + 1)) (r : Fin N) :
    Integrable (GeneratorIdentity.generator F (component F eta cost level g u w k r)) μ := by
  unfold component
  split_ifs
  · exact ActivePairBias.generator_upperBias_integrable hF (hr.upper_pos r) (hr.upper_root r) hid hμ
  · exact ActivePairBias.generator_lowerBias_integrable hF (hr.lower_pos r) (hr.lower_root r) hid hμ

/-- Integrability uses the proved affine branches of the actual pair
generators and finite-sum calculus, with no generator-integrability premise. -/
theorem barBias_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0))
    (cost : ℝ) (k : Fin (N + 1)) :
    Integrable (GeneratorIdentity.generator F (barBias F eta cost level g u w k)) μ := by
  have hi := (generator_chi_integrable hid F eta (level 0)).add
    (integrable_finsetSum' Finset.univ (fun r _ =>
      (component_generator_integrable hF hr hid hμ cost k r).sub
        (generator_chi_integrable hid F eta (level r.castSucc))))
  apply hi.congr
  have hd : ∀ᵐ x ∂μ, ∀ r, DifferentiableAt ℝ (deriv (component F eta cost level g u w k r)) x :=
    ae_all_iff.mpr (component_twice_differentiable_ae hF hr hμ cost k)
  exact hd.mono fun x hx => by
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply] using
      (barBias_generator_sum hF hr hx).symm

theorem component_bounds {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (cost : ℝ) (k : Fin (N + 1)) (r : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (component F eta cost level g u w k r) x| ≤ K ∧
      |component F eta cost level g u w k r x| ≤ K * (1 + x) := by
  unfold component
  split_ifs
  · exact ActivePairBias.upperBias_bounds hF (hr.upper_pos r) (hr.upper_root r)
  · exact ActivePairBias.lowerBias_bounds hF (hr.lower_pos r) (hr.lower_root r) cost

theorem chi_bounds (label x : ℝ) (hx : 0 ≤ x) :
    |deriv (chi label) x| ≤ |label ^ 2 / 2| ∧
    |chi label x| ≤ |label ^ 2 / 2| * (1 + x) := by
  constructor
  · simp only [chi_deriv, abs_neg, le_refl]
  · simp only [chi, abs_mul, abs_neg, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- The genuine finite-sum biases have bounded first derivative and at most
linear growth on the nonnegative half-line, including every contact point. -/
theorem barBias_bounds {F eta : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : Roots F eta level g u w) (cost : ℝ) (k : Fin (N + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (barBias F eta cost level g u w k) x| ≤ K ∧
      |barBias F eta cost level g u w k x| ≤ K * (1 + x) := by
  classical
  choose C hC hc using component_bounds hF hr cost k
  let D (r : Fin N) := C r + |level r.castSucc ^ 2 / 2|
  refine ⟨|level 0 ^ 2 / 2| + ∑ r, D r,
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun r _ => add_nonneg (hC r) (abs_nonneg _))), ?_⟩
  intro x hx
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
  constructor
  · rw [barBias_deriv hF hr]
    calc
      _ ≤ |deriv (chi (level 0)) x| +
          ∑ r, |deriv (component F eta cost level g u w k r) x - deriv (chi (level r.castSucc)) x| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ |level 0 ^ 2 / 2| + ∑ r, D r := add_le_add (chi_bounds _ x hx).1
        (Finset.sum_le_sum (fun r _ => (hsub _ _).trans (add_le_add (hc r x hx).1 (chi_bounds _ x hx).1)))
  · unfold barBias
    calc
      _ ≤ |chi (level 0) x| +
          ∑ r, |component F eta cost level g u w k r x - chi (level r.castSucc) x| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ |level 0 ^ 2 / 2| * (1 + x) + ∑ r, D r * (1 + x) := by
        apply add_le_add (chi_bounds _ x hx).2
        apply Finset.sum_le_sum
        intro r _
        calc
          _ ≤ |component F eta cost level g u w k r x| + |chi (level r.castSucc) x| := hsub _ _
          _ ≤ C r * (1 + x) + |level r.castSucc ^ 2 / 2| * (1 + x) :=
            add_le_add (hc r x hx).2 (chi_bounds _ x hx).2
          _ = D r * (1 + x) := by dsimp [D]; ring
      _ = (|level 0 ^ 2 / 2| + ∑ r, D r) * (1 + x) := by rw [← Finset.sum_mul]; ring

end Switching.AdjacentBias
end
