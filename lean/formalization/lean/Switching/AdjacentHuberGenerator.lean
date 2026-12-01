import Switching.AdjacentBias
import Switching.ActivePairHuber
import Switching.AdjacentHuberFamily
import Switching.SmallCostAdjacentCriteria
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Generator bounds for Huber interpolation of the assembled adjacent biases

The interpolation is applied to the assembled `bar U`, retaining the common
state-dependent shift from all other pairs. Its generator is computed by
the actual chain rule and the proved telescoping generator equations.

The actual global finite-sum family is then identified locally with these
branches. Finite contact and knot sets give almost-everywhere second
differentiability; finite first moments give generator integrability. The
proved small-cost band criteria supply the final global generator inequality.
Extending compact C2 balance to this C1 family is a separate step, not an
assumption or a conclusion of this module.
-/

noncomputable section
namespace Switching.AdjacentHuberGenerator
open Set Filter MeasureTheory
open scoped BigOperators Topology

variable {N : ℕ}

def localBias (F eta cost : ℝ) (level : Fin (N + 1) → ℝ)
    (g u w : Fin N → ℝ) (r : Fin N) : ℝ → ℝ :=
  ActivePairHuber.smoothMaxBias cost (AdjacentBias.barBias F eta cost level g u w r.castSucc)
    (AdjacentBias.barBias F eta cost level g u w r.succ)

theorem roots_of_bands {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r)) :
    AdjacentBias.Roots F eta level g u w :=
  ⟨fun r => (hb r).lower_pos, fun r => (hb r).upper_pos,
    fun r => (hb r).lower_root, fun r => (hb r).upper_root⟩

theorem localBias_C1 {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hr : AdjacentBias.Roots F eta level g u w) (r : Fin N) :
    ContDiff ℝ 1 (localBias F eta cost level g u w r) :=
  ActivePairHuber.smoothMaxBias_C1 hcost (AdjacentBias.barBias_C1 hF hr cost r.castSucc)
    (AdjacentBias.barBias_C1 hF hr cost r.succ)

theorem adjacent_deriv_difference {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w) (r : Fin N) (x : ℝ) :
    deriv (AdjacentBias.barBias F eta cost level g u w r.succ) x -
      deriv (AdjacentBias.barBias F eta cost level g u w r.castSucc) x =
    deriv (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r)) x := by
  have he : (fun y => AdjacentBias.barBias F eta cost level g u w r.succ y -
      AdjacentBias.barBias F eta cost level g u w r.castSucc y) =
    ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r) :=
    funext (AdjacentBias.adjacent_difference F eta cost level g u w r)
  rw [← he, deriv_fun_sub ((AdjacentBias.barBias_C1 hF hr cost r.succ).differentiable one_ne_zero x)
    ((AdjacentBias.barBias_C1 hF hr cost r.castSucc).differentiable one_ne_zero x)]

theorem generator_localBias_on_band {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) (hx : x ∈ Ioo (u r) (w r))
    (hl : ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ -HuberPositivePart.epsilon cost)
    (hh : ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ HuberPositivePart.epsilon cost) :
    GeneratorIdentity.generator F (localBias F eta cost level g u w r) x =
      (1 - deriv (HuberPositivePart.psi cost)
        (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r) x)) *
          (AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.castSucc) x) +
      deriv (HuberPositivePart.psi cost)
        (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r) x) *
          (AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.succ) x) +
      (x / F) * deriv (deriv (HuberPositivePart.psi cost))
        (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r) x) *
      (deriv (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
        (g r) (u r) (w r)) x) ^ 2 := by
  let hr := roots_of_bands hb
  have hF := (hb r).parameter
  have hxpos := (hb r).lower_pos.trans hx.1
  have hactive := AdjacentBias.activeAt_on_band (fun s => (hb s).ordered) hsep r hx.1 hx.2
  have hd k (ha : AdjacentBias.ActiveAt u w k x) := AdjacentBias.barBias_twice_differentiable (cost := cost) hF hr
    (AdjacentBias.component_twice_differentiable_of_active hF hr hxpos ha)
  have hleft : GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.castSucc) x =
      AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.castSucc) x := by
    linarith [AdjacentBias.generator_barBias_eq hF hr hxpos hactive.1 (cost := cost)]
  have hright : GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w r.succ) x =
      AdjacentBias.gain eta level g - GeneratorIdentity.reward eta (level r.succ) x := by
    linarith [AdjacentBias.generator_barBias_eq hF hr hxpos hactive.2 (cost := cost)]
  have ht := ActivePairHuber.generator_smoothMaxBias (F := F) (hb r).cost_pos
    ((AdjacentBias.barBias_C1 hF hr cost r.castSucc).differentiable one_ne_zero)
    ((AdjacentBias.barBias_C1 hF hr cost r.succ).differentiable one_ne_zero)
    (hd r.castSucc hactive.1) (hd r.succ hactive.2)
    (by simpa only [AdjacentBias.adjacent_difference] using hl)
    (by simpa only [AdjacentBias.adjacent_difference] using hh)
  simpa only [localBias, AdjacentBias.adjacent_difference, adjacent_deriv_difference hF hr,
    hleft, hright] using ht

/-- The common shift changes the pair gain to the assembled gain. The
positive smoothing error still depends only on the actual pair deficit. -/
theorem generator_localBias_residual_le {F eta cost x δ : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) (k : Fin (N + 1))
    (hx : x ∈ Ioo (u r) (w r))
    (hl : ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ -HuberPositivePart.epsilon cost)
    (hh : ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ HuberPositivePart.epsilon cost)
    (hgap_i : GeneratorIdentity.reward eta (level k) x + δ ≤ GeneratorIdentity.reward eta (level r.castSucc) x)
    (hgap_j : GeneratorIdentity.reward eta (level k) x + δ ≤ GeneratorIdentity.reward eta (level r.succ) x) :
    GeneratorIdentity.generator F (localBias F eta cost level g u w r) x +
        GeneratorIdentity.reward eta (level k) x - AdjacentBias.gain eta level g ≤
      -δ + (x / F) / cost *
        ((PairArea.curve F eta (level r.castSucc) (level r.succ)
          (PairArea.peak eta (level r.castSucc) (level r.succ)) - g r) / GreenPoisson.flux F x) ^ 2 := by
  have hp := HuberPositivePart.psi_deriv_mem_Icc (hb r).cost_pos
    (ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r) x)
  have hs := HuberPositivePart.psi_second_deriv_mem_Icc_of_ne (hb r).cost_pos hl hh
  have hderiv := ActivePairHuber.difference_deriv_abs_le (hb r) ⟨hx.1.le, hx.2.le⟩
  have hbnd0 : 0 ≤ (PairArea.curve F eta (level r.castSucc) (level r.succ)
      (PairArea.peak eta (level r.castSucc) (level r.succ)) - g r) / GreenPoisson.flux F x :=
    (abs_nonneg _).trans hderiv
  have hsq := (sq_le_sq₀ (abs_nonneg _) hbnd0).mpr hderiv
  rw [sq_abs] at hsq
  have hxF : 0 ≤ x / F := div_nonneg ((hb r).lower_pos.trans hx.1).le
    (ThetaKernel.parameter_pos (hb r).parameter).le
  have herror := mul_le_mul_of_nonneg_left
    (mul_le_mul hs.2 hsq (sq_nonneg _) (div_nonneg zero_le_one (hb r).cost_pos.le)) hxF
  have hgapL := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hgap_i)
  have hgapU := mul_nonneg hp.1 (sub_nonneg.mpr hgap_j)
  rw [generator_localBias_on_band hb hsep r hx hl hh]
  have hnorm (B : ℝ) : (x / F) * (1 / cost * B ^ 2) = (x / F) / cost * B ^ 2 := by ring
  rw [hnorm] at herror
  nlinarith

theorem localBias_twice_differentiable_ae {μ : Measure ℝ} {F eta cost : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hμ : μ ≪ volume.restrict (Ioi 0)) (r : Fin N) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (localBias F eta cost level g u w r)) x := by
  let hr := roots_of_bands hb
  have hF := (hb r).parameter
  filter_upwards [AdjacentBias.barBias_twice_differentiable_ae hF hr hμ cost r.castSucc,
    AdjacentBias.barBias_twice_differentiable_ae hF hr hμ cost r.succ,
    ActivePairHuber.knots_ae_avoid (hb r) hμ] with x hl2 hu2 hk
  exact ActivePairHuber.smoothMaxBias_twice_differentiableAt (hb r).cost_pos
    ((AdjacentBias.barBias_C1 hF hr cost r.castSucc).differentiable one_ne_zero)
    ((AdjacentBias.barBias_C1 hF hr cost r.succ).differentiable one_ne_zero) hl2 hu2
    (by simpa only [AdjacentBias.adjacent_difference] using hk.1)
    (by simpa only [AdjacentBias.adjacent_difference] using hk.2)

/-- Local equality transports the actual first and second derivatives, even
when the functions have exceptional non-C2 points elsewhere. -/
theorem generator_congr {f h : ℝ → ℝ} {x : ℝ} (he : f =ᶠ[𝓝 x] h) (F : ℝ) :
    GeneratorIdentity.generator F f x = GeneratorIdentity.generator F h x := by
  simp only [GeneratorIdentity.generator, he.deriv_eq, he.deriv.deriv_eq]

/-- A finite separated family has a gap label whenever the state lies on
one of the two strict sides of each band. The construction also covers N=0. -/
theorem exists_gap_of_outside {u w : Fin N → ℝ} {x : ℝ}
    (huw : ∀ r, u r < w r) (hsep : ∀ r s, r < s → w s ≤ u r)
    (hout : ∀ r, x < u r ∨ w r < x) :
    ∃ k : Fin (N + 1), (∀ r : Fin N, r.val < k.val → x < u r) ∧
      (∀ r : Fin N, k.val ≤ r.val → w r < x) := by
  classical
  let f (r : Fin N) : ℕ := if x < u r then r.val + 1 else 0
  let n := Finset.univ.sup f
  have hn : n ≤ N := Finset.sup_le (fun r _ => by
    dsimp [f]
    split_ifs
    · exact r.isLt
    · omega)
  let k : Fin (N + 1) := ⟨n, by omega⟩
  refine ⟨k, ?_, ?_⟩
  · intro r hr
    change r.val < Finset.univ.sup f at hr
    obtain ⟨s, _, hs⟩ := Finset.lt_sup_iff.mp hr
    have hxs : x < u s := by
      by_contra hh
      simp only [f, ite_eq_right hh] at hs
      omega
    have hrs : r.val ≤ s.val := by
      simp only [f, ite_eq_left hxs] at hs
      omega
    by_cases he : r = s
    · simpa only [he] using hxs
    · have hrs' : r < s := lt_of_le_of_ne hrs he
      exact hxs.trans_le ((huw s).le.trans (hsep r s hrs'))
  · intro r hr
    rcases hout r with hxr | hrx
    · have hle : f r ≤ n := Finset.le_sup (Finset.mem_univ r)
      simp only [f, ite_eq_left hxr] at hle
      change n ≤ r.val at hr
      omega
    · exact hrx

theorem band_or_gap {u w : Fin N → ℝ} {x : ℝ}
    (huw : ∀ r, u r < w r) (hsep : ∀ r s, r < s → w s ≤ u r)
    (hxu : ∀ r, x ≠ u r) (hxw : ∀ r, x ≠ w r) :
    (∃ r, x ∈ Ioo (u r) (w r)) ∨
      (∃ k : Fin (N + 1), (∀ r : Fin N, r.val < k.val → x < u r) ∧
        (∀ r : Fin N, k.val ≤ r.val → w r < x)) := by
  by_cases h : ∃ r, x ∈ Ioo (u r) (w r)
  · exact Or.inl h
  · right
    apply exists_gap_of_outside huw hsep
    intro r
    rcases lt_or_gt_of_ne (hxu r) with hl | hl
    · exact Or.inl hl
    · right
      rcases lt_or_gt_of_ne (hxw r) with hh | hh
      · exact (h ⟨r, hl, hh⟩).elim
      · exact hh

/-- A gap label is the actual reward maximizer. This follows by comparing
it to a finite reward maximizer and the proved crossing characterization. -/
theorem reward_max_on_gap {eta x : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hx : 0 ≤ x) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hup : ∀ r, u r < PairArea.peak eta (level r.castSucc) (level r.succ))
    (hpw : ∀ r, PairArea.peak eta (level r.castSucc) (level r.succ) < w r)
    (k : Fin (N + 1))
    (hgap : (∀ r : Fin N, r.val < k.val → x < u r) ∧
      (∀ r : Fin N, k.val ≤ r.val → w r < x)) :
    ∀ j, GeneratorIdentity.reward eta (level j) x ≤ GeneratorIdentity.reward eta (level k) x := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (N + 1) => GeneratorIdentity.reward eta (level j) x) Finset.univ_nonempty
  have hj' : ∀ t, GeneratorIdentity.reward eta (level t) x ≤ GeneratorIdentity.reward eta (level j) x :=
    fun t => hj t (Finset.mem_univ t)
  have ha := AdjacentBias.activeAt_of_reward_max hx hnonneg hlevel hup hpw hj'
  have he : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · let r : Fin N := ⟨j.val, by have := k.isLt; change j.val < k.val at h; omega⟩
      exact (not_lt_of_gt (hgap.1 r h)) (ha.2 r le_rfl)
    · let r : Fin N := ⟨k.val, by have := j.isLt; change k.val < j.val at h; omega⟩
      exact (not_lt_of_gt (hgap.2 r le_rfl)) (ha.1 r h)
  simpa only [he] using hj'

theorem generator_measurable (F : ℝ) (h : ℝ → ℝ) :
    Measurable (GeneratorIdentity.generator F h) :=
  ((measurable_const.sub measurable_id).mul (measurable_deriv h)).add
    ((measurable_id.div_const F).mul (measurable_deriv (deriv h)))

theorem generator_smoothMax_abs_le {F cost x L U : ℝ} {lower upper : ℝ → ℝ}
    (hF : 0 < F) (hcost : 0 < cost) (hx : 0 ≤ x)
    (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper)
    (hl2 : DifferentiableAt ℝ (deriv lower) x) (hu2 : DifferentiableAt ℝ (deriv upper) x)
    (hkleft : upper x - lower x ≠ -HuberPositivePart.epsilon cost)
    (hkright : upper x - lower x ≠ HuberPositivePart.epsilon cost)
    (hL : |deriv lower x| ≤ L) (hU : |deriv upper x| ≤ U) :
    |GeneratorIdentity.generator F (ActivePairHuber.smoothMaxBias cost lower upper) x| ≤
      |GeneratorIdentity.generator F lower x| + |GeneratorIdentity.generator F upper x| +
        ((L + U) ^ 2 / (F * cost)) * x := by
  have hp := HuberPositivePart.psi_deriv_mem_Icc hcost (upper x - lower x)
  have hs := HuberPositivePart.psi_second_deriv_mem_Icc_of_ne hcost hkleft hkright
  have hLU : 0 ≤ L + U := add_nonneg ((abs_nonneg _).trans hL) ((abs_nonneg _).trans hU)
  have hd : |deriv upper x - deriv lower x| ≤ L + U := by
    exact (abs_sub _ _).trans (by linarith)
  have hsq : (deriv upper x - deriv lower x) ^ 2 ≤ (L + U) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hLU).mpr hd
  have hxF : 0 ≤ x / F := div_nonneg hx hF.le
  have herror := mul_le_mul_of_nonneg_left
    (mul_le_mul hs.2 hsq (sq_nonneg _) (div_nonneg zero_le_one hcost.le)) hxF
  have hlterm := mul_le_mul_of_nonneg_right (show
      1 - deriv (HuberPositivePart.psi cost) (upper x - lower x) ≤ 1 by linarith [hp.1])
    (abs_nonneg (GeneratorIdentity.generator F lower x))
  have huterm := mul_le_mul_of_nonneg_right hp.2 (abs_nonneg (GeneratorIdentity.generator F upper x))
  rw [one_mul] at hlterm huterm
  rw [ActivePairHuber.generator_smoothMaxBias hcost hl hu hl2 hu2 hkleft hkright]
  calc
    _ ≤ |(1 - deriv (HuberPositivePart.psi cost) (upper x - lower x)) *
          GeneratorIdentity.generator F lower x| +
        |deriv (HuberPositivePart.psi cost) (upper x - lower x) * GeneratorIdentity.generator F upper x| +
        |(x / F) * deriv (deriv (HuberPositivePart.psi cost)) (upper x - lower x) *
          (deriv upper x - deriv lower x) ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |GeneratorIdentity.generator F lower x| + |GeneratorIdentity.generator F upper x| +
        (x / F) * (1 / cost * (L + U) ^ 2) := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2), abs_of_nonneg hp.1,
        abs_of_nonneg hxF, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg (deriv upper x - deriv lower x))]
      exact add_le_add (add_le_add hlterm huterm) (by nlinarith [herror])
    _ = _ := by ring

theorem smoothMax_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F cost L U : ℝ} {lower upper : ℝ → ℝ}
    (hF : 0 < F) (hcost : 0 < cost) (hpos : ∀ᵐ x ∂μ, 0 ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ)
    (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper)
    (hl2 : ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv lower) x)
    (hu2 : ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv upper) x)
    (hk : ∀ᵐ x ∂μ, upper x - lower x ≠ -HuberPositivePart.epsilon cost ∧
      upper x - lower x ≠ HuberPositivePart.epsilon cost)
    (hlA : Integrable (GeneratorIdentity.generator F lower) μ)
    (huA : Integrable (GeneratorIdentity.generator F upper) μ)
    (hL : ∀ x, 0 ≤ x → |deriv lower x| ≤ L) (hU : ∀ x, 0 ≤ x → |deriv upper x| ≤ U) :
    Integrable (GeneratorIdentity.generator F (ActivePairHuber.smoothMaxBias cost lower upper)) μ := by
  have hdom := (hlA.abs.add huA.abs).add (hid.const_mul ((L + U) ^ 2 / (F * cost)))
  apply hdom.mono' (generator_measurable F _).aestronglyMeasurable
  filter_upwards [hpos, hl2, hu2, hk] with x hx hll huu hkk
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    generator_smoothMax_abs_le hF hcost hx hl hu hll huu hkk.1 hkk.2 (hL x hx) (hU x hx)

theorem localBias_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) (r : Fin N) :
    Integrable (GeneratorIdentity.generator F (localBias F eta cost level g u w r)) μ := by
  let hr := roots_of_bands hb
  have hF := (hb r).parameter
  obtain ⟨L, _, hL⟩ := AdjacentBias.barBias_bounds hF hr cost r.castSucc
  obtain ⟨U, _, hU⟩ := AdjacentBias.barBias_bounds hF hr cost r.succ
  have hk : ∀ᵐ x ∂μ,
      AdjacentBias.barBias F eta cost level g u w r.succ x -
        AdjacentBias.barBias F eta cost level g u w r.castSucc x ≠ -HuberPositivePart.epsilon cost ∧
      AdjacentBias.barBias F eta cost level g u w r.succ x -
        AdjacentBias.barBias F eta cost level g u w r.castSucc x ≠ HuberPositivePart.epsilon cost := by
    simpa only [AdjacentBias.adjacent_difference] using ActivePairHuber.knots_ae_avoid (hb r) hμ
  apply smoothMax_generator_integrable (ThetaKernel.parameter_pos hF) (hb r).cost_pos
    (hμ.ae_le ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hx => hx.le))) hid
    ((AdjacentBias.barBias_C1 hF hr cost r.castSucc).differentiable one_ne_zero)
    ((AdjacentBias.barBias_C1 hF hr cost r.succ).differentiable one_ne_zero)
    (AdjacentBias.barBias_twice_differentiable_ae hF hr hμ cost r.castSucc)
    (AdjacentBias.barBias_twice_differentiable_ae hF hr hμ cost r.succ) hk
    (AdjacentBias.barBias_generator_integrable hF hr hid hμ cost r.castSucc)
    (AdjacentBias.barBias_generator_integrable hF hr hid hμ cost r.succ)
    (fun x hx => (hL x hx).1) (fun x hx => (hU x hx).1)

/-- Positivity and avoidance of the finite genuine contact and Huber-knot
sets. In particular this does not pull back a scalar null-set assertion. -/
def RegularAt (F eta cost : ℝ) (level : Fin (N + 1) → ℝ) (g u w : Fin N → ℝ) (x : ℝ) : Prop :=
  0 < x ∧ (∀ r, x ≠ u r) ∧ (∀ r, x ≠ w r) ∧
    ∀ r, ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ -HuberPositivePart.epsilon cost ∧
    ActivePairBias.difference F eta cost (level r.castSucc) (level r.succ)
      (g r) (u r) (w r) x ≠ HuberPositivePart.epsilon cost

theorem regular_ae {μ : Measure ℝ} {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, RegularAt F eta cost level g u w x := by
  have hu : ∀ᵐ x ∂μ, ∀ r, x ≠ u r :=
    ae_all_iff.mpr (fun r => hμ.ae_le ((volume.restrict (Ioi (0 : ℝ))).ae_ne (u r)))
  have hw : ∀ᵐ x ∂μ, ∀ r, x ≠ w r :=
    ae_all_iff.mpr (fun r => hμ.ae_le ((volume.restrict (Ioi (0 : ℝ))).ae_ne (w r)))
  have hk := ae_all_iff.mpr (fun r => ActivePairHuber.knots_ae_avoid (hb r) hμ)
  filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_Ioi), hu, hw, hk] with x hx hu hw hk
  exact ⟨hx, hu, hw, hk⟩

theorem localBias_twice_differentiable_of_regular {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : ∀ r, ActivePairHuber.Band F eta cost (level r.castSucc) (level r.succ) (g r) (u r) (w r))
    (hx : RegularAt F eta cost level g u w x) (r : Fin N) :
    DifferentiableAt ℝ (deriv (localBias F eta cost level g u w r)) x := by
  have hF := (hb r).parameter
  have hr := roots_of_bands hb
  exact ActivePairHuber.smoothMaxBias_twice_differentiableAt (hb r).cost_pos
    ((AdjacentBias.barBias_C1 hF hr cost r.castSucc).differentiable one_ne_zero)
    ((AdjacentBias.barBias_C1 hF hr cost r.succ).differentiable one_ne_zero)
    (AdjacentBias.barBias_twice_differentiable_away hF hr hx.1 hx.2.1 hx.2.2.1 r.castSucc)
    (AdjacentBias.barBias_twice_differentiable_away hF hr hx.1 hx.2.1 hx.2.2.1 r.succ)
    (by simpa only [AdjacentBias.adjacent_difference] using (hx.2.2.2 r).1)
    (by simpa only [AdjacentBias.adjacent_difference] using (hx.2.2.2 r).2)

theorem bias_eventuallyEq_on_band {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (r : Fin N) (hx : x ∈ Ioo (u r) (w r))
    (k : Fin (N + 1)) :
    AdjacentHuberFamily.bias F eta cost level g u w k =ᶠ[𝓝 x]
      (fun y => if k = r.castSucc then AdjacentBias.barBias F eta cost level g u w r.castSucc y
        else if k = r.succ then AdjacentBias.barBias F eta cost level g u w r.succ y
        else localBias F eta cost level g u w r y) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact AdjacentHuberFamily.bias_eq_on_band hb hsep r hy k

theorem gap_eventually {u w : Fin N → ℝ} {j : Fin (N + 1)} {x : ℝ}
    (hg : AdjacentHuberFamily.GapAt u w j x) :
    ∀ᶠ y in 𝓝 x, AdjacentHuberFamily.GapAt u w j y := by
  have hl : ∀ᶠ y in 𝓝 x, ∀ r, r.val < j.val → y < u r := by
    apply eventually_all.mpr
    intro r
    by_cases h : r.val < j.val
    · exact (eventually_lt_nhds (hg.1 r h)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hh : ∀ᶠ y in 𝓝 x, ∀ r, j.val ≤ r.val → w r < y := by
    apply eventually_all.mpr
    intro r
    by_cases h : j.val ≤ r.val
    · exact (eventually_gt_nhds (hg.2 r h)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [hl, hh] with y hl hh
  exact ⟨hl, hh⟩

theorem bias_eventuallyEq_on_gap {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ} {j : Fin (N + 1)}
    (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hg : AdjacentHuberFamily.GapAt u w j x) (k : Fin (N + 1)) :
    AdjacentHuberFamily.bias F eta cost level g u w k =ᶠ[𝓝 x]
      (fun y => AdjacentBias.barBias F eta cost level g u w j y - if k = j then 0 else cost) := by
  filter_upwards [gap_eventually hg] with y hy
  exact AdjacentHuberFamily.bias_eq_on_gap hcost hb hy k

theorem generator_sub_const (F : ℝ) (h : ℝ → ℝ) (c x : ℝ) :
    GeneratorIdentity.generator F (fun y => h y - c) x = GeneratorIdentity.generator F h x := by
  simp only [GeneratorIdentity.generator, deriv_sub_const_fun]

theorem gap_activeAt {u w : Fin N → ℝ} {j : Fin (N + 1)} {x : ℝ}
    (huw : ∀ r, u r < w r) (hg : AdjacentHuberFamily.GapAt u w j x) :
    AdjacentBias.ActiveAt u w j x :=
  ⟨fun r h => (hg.1 r h).trans (huw r), fun r h => (huw r).trans (hg.2 r h)⟩

/-- Every global bias is twice differentiable away from the actual finite
contact and Huber-knot sets, by local equality with proved smooth branches. -/
theorem bias_twice_differentiable_of_regular {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (hx : RegularAt F eta cost level g u w x)
    (k : Fin (N + 1)) :
    DifferentiableAt ℝ (deriv (AdjacentHuberFamily.bias F eta cost level g u w k)) x := by
  have hr := roots_of_bands hb
  have hd j := AdjacentBias.barBias_twice_differentiable_away (cost := cost)
    hF hr hx.1 hx.2.1 hx.2.2.1 j
  rcases band_or_gap (fun r => (hb r).ordered) hsep hx.2.1 hx.2.2.1 with ⟨r, hxr⟩ | ⟨j, hj⟩
  · have he := bias_eventuallyEq_on_band hb hsep r hxr k
    by_cases hl : k = r.castSucc
    · simp only [ite_eq_left hl] at he
      exact (hd r.castSucc).congr_of_eventuallyEq he.deriv
    · by_cases hu : k = r.succ
      · simp only [ite_eq_right hl, ite_eq_left hu] at he
        exact (hd r.succ).congr_of_eventuallyEq he.deriv
      · simp only [ite_eq_right hl, ite_eq_right hu] at he
        exact (localBias_twice_differentiable_of_regular hb hx r).congr_of_eventuallyEq he.deriv
  · have he := bias_eventuallyEq_on_gap hcost hb hj k
    apply DifferentiableAt.congr_of_eventuallyEq _ he.deriv
    simpa only [deriv_sub_const_fun] using hd j

theorem bias_twice_differentiable_ae {μ : Measure ℝ} {F eta cost : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (hμ : μ ≪ volume.restrict (Ioi 0))
    (k : Fin (N + 1)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (AdjacentHuberFamily.bias F eta cost level g u w k)) x :=
  (regular_ae hb hμ).mono (fun _ hx => bias_twice_differentiable_of_regular hF hcost hb hsep hx k)

/-- The final actual family satisfies the generator inequality after
absorbing the explicitly bounded Huber error in the explicit reward gap. -/
theorem generator_bias_le_of_regular {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w δ : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hgap : ∀ r y, y ∈ Ioo (u r) (w r) → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
      δ r ≤ min (GeneratorIdentity.reward eta (level r.castSucc) y)
        (GeneratorIdentity.reward eta (level r.succ) y) - GeneratorIdentity.reward eta (level k) y)
    (herror : ∀ r y, y ∈ Ioo (u r) (w r) →
      (y / F) / cost * ((PairArea.curve F eta (level r.castSucc) (level r.succ)
        (PairArea.peak eta (level r.castSucc) (level r.succ)) - g r) / GreenPoisson.flux F y) ^ 2 ≤ δ r)
    (hx : RegularAt F eta cost level g u w x) (k : Fin (N + 1)) :
    GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x ≤ AdjacentBias.gain eta level g := by
  have hr := roots_of_bands hb
  rcases band_or_gap (fun r => (hb r).ordered) hsep hx.2.1 hx.2.2.1 with ⟨r, hxr⟩ | ⟨j, hj⟩
  · have he := bias_eventuallyEq_on_band hb hsep r hxr k
    have hag := AdjacentBias.generator_barBias_on_band (cost := cost) hF hr (fun r => (hb r).ordered) hsep r hxr.1 hxr.2
    by_cases hl : k = r.castSucc
    · subst k
      simp only [ite_true] at he
      rw [generator_congr he F]
      exact hag.1.le
    · by_cases hu : k = r.succ
      · subst k
        simp only [ite_eq_right hl, ite_true] at he
        rw [generator_congr he F]
        exact hag.2.le
      · simp only [ite_eq_right hl, ite_eq_right hu] at he
        rw [generator_congr he F]
        have hg := hgap r x hxr k hl hu
        have hgL := min_le_left (GeneratorIdentity.reward eta (level r.castSucc) x)
          (GeneratorIdentity.reward eta (level r.succ) x)
        have hgU := min_le_right (GeneratorIdentity.reward eta (level r.castSucc) x)
          (GeneratorIdentity.reward eta (level r.succ) x)
        have herr := generator_localBias_residual_le (δ := δ r) hb hsep r k hxr
          (hx.2.2.2 r).1 (hx.2.2.2 r).2 (by linarith) (by linarith)
        linarith [herror r x hxr]
  · have he := bias_eventuallyEq_on_gap hcost hb hj k
    rw [generator_congr he F, generator_sub_const]
    have ha := AdjacentBias.generator_barBias_eq (cost := cost) hF hr hx.1
      (gap_activeAt (fun r => (hb r).ordered) hj)
    have hbest := reward_max_on_gap hx.1.le hnonneg hlevel
      (fun r => (hb r).lower_lt_peak) (fun r => (hb r).peak_lt_upper) j hj k
    linarith

theorem generator_bias_le_ae {μ : Measure ℝ} {F eta cost : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w δ : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hgap : ∀ r y, y ∈ Ioo (u r) (w r) → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
      δ r ≤ min (GeneratorIdentity.reward eta (level r.castSucc) y)
        (GeneratorIdentity.reward eta (level r.succ) y) - GeneratorIdentity.reward eta (level k) y)
    (herror : ∀ r y, y ∈ Ioo (u r) (w r) →
      (y / F) / cost * ((PairArea.curve F eta (level r.castSucc) (level r.succ)
        (PairArea.peak eta (level r.castSucc) (level r.succ)) - g r) / GreenPoisson.flux F y) ^ 2 ≤ δ r)
    (hμ : μ ≪ volume.restrict (Ioi 0)) (k : Fin (N + 1)) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k) x +
      GeneratorIdentity.reward eta (level k) x ≤ AdjacentBias.gain eta level g :=
  (regular_ae hb hμ).mono fun _ hx =>
    generator_bias_le_of_regular hF hcost hb hsep hnonneg hlevel hgap herror hx k

theorem generator_bias_abs_le_sum {F eta cost x : ℝ}
    {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hx : RegularAt F eta cost level g u w x) (k : Fin (N + 1)) :
    |GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k) x| ≤
      (∑ j : Fin (N + 1), |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x|) +
      ∑ r : Fin N, |GeneratorIdentity.generator F (localBias F eta cost level g u w r) x| := by
  classical
  have hbar (j : Fin (N + 1)) : |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x| ≤
      (∑ j : Fin (N + 1), |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x|) +
      ∑ r : Fin N, |GeneratorIdentity.generator F (localBias F eta cost level g u w r) x| :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (GeneratorIdentity.generator F
      (AdjacentBias.barBias F eta cost level g u w j) x)) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => abs_nonneg _)))
  have hlocal (r : Fin N) : |GeneratorIdentity.generator F (localBias F eta cost level g u w r) x| ≤
      (∑ j : Fin (N + 1), |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x|) +
      ∑ r : Fin N, |GeneratorIdentity.generator F (localBias F eta cost level g u w r) x| :=
    (Finset.single_le_sum (fun r _ => abs_nonneg (GeneratorIdentity.generator F
      (localBias F eta cost level g u w r) x)) (Finset.mem_univ r)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => abs_nonneg _)))
  rcases band_or_gap (fun r => (hb r).ordered) hsep hx.2.1 hx.2.2.1 with ⟨r, hxr⟩ | ⟨j, hj⟩
  · have he := bias_eventuallyEq_on_band hb hsep r hxr k
    by_cases hl : k = r.castSucc
    · simp only [ite_eq_left hl] at he
      rw [generator_congr he F]
      exact hbar r.castSucc
    · by_cases hu : k = r.succ
      · simp only [ite_eq_right hl, ite_eq_left hu] at he
        rw [generator_congr he F]
        exact hbar r.succ
      · simp only [ite_eq_right hl, ite_eq_right hu] at he
        rw [generator_congr he F]
        exact hlocal r
  · rw [generator_congr (bias_eventuallyEq_on_gap hcost hb hj k) F, generator_sub_const]
    exact hbar j

/-- Integrability of the actual global generator is proved by a finite
sum of integrable branch generators, with no density or moment strengthening. -/
theorem bias_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}
    (hF : 1 < F) (hcost : 0 < cost) (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) (k : Fin (N + 1)) :
    Integrable (GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k)) μ := by
  have hi := (integrable_finsetSum' Finset.univ (fun j _ =>
    (AdjacentBias.barBias_generator_integrable hF (roots_of_bands hb) hid hμ cost j).abs)).add
      (integrable_finsetSum' Finset.univ (fun r _ => (localBias_generator_integrable hb hid hμ r).abs))
  apply hi.mono' (generator_measurable F _).aestronglyMeasurable
  filter_upwards [regular_ae hb hμ] with x hx
  simpa only [Real.norm_eq_abs, Pi.add_apply, Finset.sum_apply, Pi.abs_apply] using
    generator_bias_abs_le_sum hcost hb hsep hx k

/-- The root module's actual small-cost band construction discharges all
reward-gap and error premises of the global generator bound. -/
theorem criteria_generator_le_ae {μ : Measure ℝ} {F eta cost : ℝ}
    {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (hμ : μ ≪ volume.restrict (Ioi 0)) (k : Fin (N + 1)) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
        (SmallCostAdjacentLower.pairValue F eta level cost) u w k) x +
      GeneratorIdentity.reward eta (level k) x ≤ SmallCostAdjacentLower.incrementSum F eta level cost := by
  exact generator_bias_le_ae hF hcost (hb.pairBand hF heta hcost hnonneg hlevel)
    (fun r s hrs => (hb.strict_separation r s hrs).le) hnonneg hlevel
    (fun r x hx k hl hu => hb.reward_gap r x ⟨hx.1.le, hx.2.le⟩ k hl hu)
    (fun r x hx => (hb.error_lt r x ⟨hx.1.le, hx.2.le⟩).le) hμ k

end Switching.AdjacentHuberGenerator
end
