import Switching.SmoothHuberApproximation
import Switching.SmoothGlueBalance
import Switching.ActivePairHuber
import Switching.AdjacentBias
import Switching.AdjacentHuberFamily

/-!
# Original compact-test balance for actual Huber-composed pair biases

The approximation package below is closed under finite linear operations
and the actual Huber composition. It is constructed from the explicit
matched-slope primitives and scalar smoothings. The concrete wrappers
therefore require original feasibility and actual band data, rather than
assuming balance for the final C1 functions.
-/

noncomputable section
namespace Switching.HuberGlueBalance
open Set Filter MeasureTheory
open scoped Topology BigOperators

/-- An internal constructive package for the fixed-cutoff limiting step. -/
structure Approximation (f : ℝ → ℝ) where
  seq : ℕ → ℝ → ℝ
  smooth : ∀ M, ContDiff ℝ 2 (seq M)
  regular : ContDiff ℝ 1 f
  value : ∀ x, Tendsto (fun M => seq M x) atTop (𝓝 (f x))
  jet : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
    DifferentiableAt ℝ (deriv f) x ∧
    Tendsto (fun M => deriv (seq M) x) atTop (𝓝 (deriv f x)) ∧
    Tendsto (fun M => deriv (deriv (seq M)) x) atTop (𝓝 (deriv (deriv f) x))
  bound : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ M x, x ∈ Icc a b → |seq M x| ≤ C ∧ |deriv (seq M) x| ≤ C ∧
      |deriv (deriv (seq M)) x| ≤ C

theorem second_differentiable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    DifferentiableAt ℝ (deriv f) x := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  exact hd.differentiable (by norm_num) x

def Approximation.ofContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Approximation f where
  seq _ := f
  smooth _ := hf
  regular := hf.of_le (by norm_num)
  value _ := tendsto_const_nhds
  jet := Eventually.of_forall fun x => ⟨second_differentiable hf x,
    tendsto_const_nhds, tendsto_const_nhds⟩
  bound := by
    intro a _ b
    have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
    have hc := (hf.continuous.abs.add hd.continuous.abs).add
      (hd.continuous_deriv le_rfl).abs
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      (s := Icc a b)
    refine ⟨max K 0, le_max_right _ _, fun M x hx => ?_⟩
    have h := (le_abs_self _).trans ((hK x hx).trans (le_max_left K 0))
    dsimp at h
    exact ⟨by linarith [abs_nonneg (deriv f x), abs_nonneg (deriv (deriv f) x)],
      by linarith [abs_nonneg (f x), abs_nonneg (deriv (deriv f) x)],
      by linarith [abs_nonneg (f x), abs_nonneg (deriv f x)]⟩

def Approximation.congr {f g : ℝ → ℝ} (A : Approximation f) (h : f = g) :
    Approximation g := h ▸ A

theorem deriv_add_eq {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x :=
  funext fun x => deriv_fun_add (hf x) (hg x)

def Approximation.add {f g : ℝ → ℝ} (A : Approximation f) (B : Approximation g) :
    Approximation (fun x => f x + g x) where
  seq M x := A.seq M x + B.seq M x
  smooth M := (A.smooth M).add (B.smooth M)
  regular := A.regular.add B.regular
  value x := (A.value x).add (B.value x)
  jet := by
    filter_upwards [A.jet, B.jet] with x hx hy
    have hd := deriv_add_eq (A.regular.differentiable (by norm_num))
      (B.regular.differentiable (by norm_num))
    have hM M := deriv_add_eq ((A.smooth M).differentiable (by norm_num))
      ((B.smooth M).differentiable (by norm_num))
    rw [hd]
    refine ⟨hx.1.add hy.1, ?_, ?_⟩
    · simpa only [hM] using hx.2.1.add hy.2.1
    · simpa only [hM, deriv_fun_add (second_differentiable (A.smooth _) x)
        (second_differentiable (B.smooth _) x), deriv_fun_add hx.1 hy.1] using
        hx.2.2.add hy.2.2
  bound := by
    intro a ha b
    obtain ⟨K, hK, hA⟩ := A.bound ha b
    obtain ⟨L, hL, hB⟩ := B.bound ha b
    refine ⟨K + L, add_nonneg hK hL, fun M x hx => ?_⟩
    have hd := deriv_add_eq ((A.smooth M).differentiable (by norm_num))
      ((B.smooth M).differentiable (by norm_num))
    rw [hd, deriv_fun_add (second_differentiable (A.smooth M) x)
      (second_differentiable (B.smooth M) x)]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hA M x hx).1 (hB M x hx).1),
      (abs_add_le _ _).trans (add_le_add (hA M x hx).2.1 (hB M x hx).2.1),
      (abs_add_le _ _).trans (add_le_add (hA M x hx).2.2 (hB M x hx).2.2)⟩

def Approximation.neg {f : ℝ → ℝ} (A : Approximation f) :
    Approximation (fun x => -f x) where
  seq M x := -A.seq M x
  smooth M := (A.smooth M).neg
  regular := A.regular.neg
  value x := (A.value x).neg
  jet := by
    filter_upwards [A.jet] with x hx
    simpa only [deriv.fun_neg', deriv.fun_neg, Pi.neg_def] using
      And.intro hx.1.neg (And.intro hx.2.1.neg hx.2.2.neg)
  bound := by
    intro a ha b
    obtain ⟨K, hK, hb⟩ := A.bound ha b
    refine ⟨K, hK, fun M x hx => ?_⟩
    simpa only [deriv.fun_neg', deriv.fun_neg, abs_neg] using hb M x hx

def Approximation.sub {f g : ℝ → ℝ} (A : Approximation f) (B : Approximation g) :
    Approximation (fun x => f x - g x) :=
  (A.add B.neg).congr (by funext x; ring)

def Approximation.const (c : ℝ) : Approximation (fun _ => c) :=
  .ofContDiff contDiff_const

def Approximation.finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : ∀ i, Approximation (f i)) : Approximation (fun x => ∑ i ∈ s, f i x) :=
  Classical.choice (by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨(Approximation.const 0).congr (by simp)⟩
    | @insert i s hi ih =>
      exact ⟨((A i).add (Classical.choice ih)).congr
        (by funext x; simp only [Finset.sum_insert hi])⟩)

def Approximation.sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (A : ∀ i, Approximation (f i)) : Approximation (fun x => ∑ i, f i x) :=
  .finsetSum Finset.univ f A

def primitiveApproximation {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) : Approximation (SmoothGlue.primitive A B r) where
  seq M := SmoothGlue.approxPrimitive M A B r
  smooth M := SmoothGlue.approxPrimitive_contDiff_two M hA hB hr
  regular := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨SmoothGlueBalance.primitive_differentiable hA hB hr hab, ?_⟩
    rw [SmoothGlue.primitive_deriv hA.continuous hB.continuousOn hr hab]
    exact SmoothGlue.slope_continuous hA.continuous hB.continuousOn hr hab
  value := SmoothGlue.approxPrimitive_tendsto hA hB hr hab
  jet := by
    filter_upwards [(volume.restrict (Ioi (0 : ℝ))).ae_ne r] with x hx
    exact ⟨SmoothGlueBalance.primitive_deriv_differentiableAt hA hB hr hab hx,
      SmoothGlueBalance.deriv_tendsto hA hB hr hab x,
      SmoothGlueBalance.second_deriv_tendsto hA hB hr hab hx⟩
  bound := fun ha b => SmoothGlueBounds.exists_c2_bound hA hB hr hab ha b

theorem deriv_comp_eq {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun x => f (g x)) = fun x => deriv f (g x) * deriv g x :=
  funext fun x => ((hf (g x)).hasDerivAt.comp x (hg x).hasDerivAt).deriv

theorem second_comp_eq {f g : ℝ → ℝ} {x : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : DifferentiableAt ℝ (deriv f) (g x)) (hdg : DifferentiableAt ℝ (deriv g) x) :
    deriv (deriv (fun y => f (g y))) x =
      deriv (deriv f) (g x) * (deriv g x) ^ 2 + deriv f (g x) * deriv (deriv g) x := by
  rw [deriv_comp_eq hf hg]
  have h := ((hdf.hasDerivAt.comp x (hg x).hasDerivAt).mul hdg.hasDerivAt).deriv
  change deriv (deriv f ∘ g * deriv g) x = _
  rw [h]
  dsimp only [Function.comp_def]
  ring

def Approximation.huber {f : ℝ → ℝ} (A : Approximation f) {cost : ℝ} (hc : 0 < cost)
    (hk : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      f x ≠ -HuberPositivePart.epsilon cost ∧ f x ≠ HuberPositivePart.epsilon cost) :
    Approximation (fun x => HuberPositivePart.psi cost (f x)) where
  seq M x := SmoothHuberApproximation.approx M cost (A.seq M x)
  smooth M := (SmoothHuberApproximation.approx_smooth M cost).comp (A.smooth M)
  regular := (HuberPositivePart.psi_contDiff_one hc).comp A.regular
  value x := SmoothHuberApproximation.approx_joint_tendsto hc (A.value x)
  jet := by
    filter_upwards [A.jet, hk] with x hx hkx
    have hp := (HuberPositivePart.psi_contDiff_one hc).differentiable (by norm_num)
    have hd := A.regular.differentiable (by norm_num)
    have hp2 := ((SmoothHuberApproximation.psi_contDiffAt_of_ne hc hkx.1 hkx.2).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp : DifferentiableAt ℝ (deriv (fun x => HuberPositivePart.psi cost (f x))) x := by
      rw [deriv_comp_eq hp hd]
      exact (hp2.comp x (hd x)).mul hx.1
    have hM M := (SmoothHuberApproximation.approx_smooth M cost (n := 2)).differentiable (by norm_num)
    have hAM M := (A.smooth M).differentiable (by norm_num)
    have hs1 := SmoothHuberApproximation.approx_deriv_joint_tendsto hc (A.value x) hkx.1 hkx.2
    have hs2 := SmoothHuberApproximation.approx_second_deriv_joint_tendsto hc (A.value x) hkx.1 hkx.2
    refine ⟨hcomp, ?_, ?_⟩
    · simpa only [deriv_comp_eq (hM _) (hAM _), deriv_comp_eq hp hd] using hs1.mul hx.2.1
    · simpa only [second_comp_eq (hM _) (hAM _)
        (second_differentiable (SmoothHuberApproximation.approx_smooth _ cost) _)
        (second_differentiable (A.smooth _) x), second_comp_eq hp hd hp2 hx.1] using
        (hs2.mul (hx.2.1.pow 2)).add (hs1.mul hx.2.2)
  bound := by
    intro a ha b
    obtain ⟨K, hK, hA⟩ := A.bound ha b
    obtain ⟨C, hC, hCbound⟩ := SmoothHuberApproximation.exists_c2_bound hc K
    refine ⟨C * (1 + K + K ^ 2), by positivity, fun M x hx => ?_⟩
    obtain ⟨ha0, ha1, ha2⟩ := hA M x hx
    obtain ⟨hc0, hc1, hc2⟩ := hCbound M (A.seq M x) ha0
    have hM := (SmoothHuberApproximation.approx_smooth M cost (n := 2)).differentiable (by norm_num)
    have hAM := (A.smooth M).differentiable (by norm_num)
    rw [second_comp_eq hM hAM
      (second_differentiable (SmoothHuberApproximation.approx_smooth M cost) _)
      (second_differentiable (A.smooth M) x), deriv_comp_eq hM hAM]
    refine ⟨hc0.trans (by nlinarith [mul_nonneg hC hK, mul_nonneg hC (sq_nonneg K)]), ?_, ?_⟩
    · have h := mul_le_mul hc1 ha1 (abs_nonneg _) hC
      rw [← abs_mul] at h
      exact h.trans (by nlinarith [mul_nonneg hC (sq_nonneg K)])
    · have hsq : (deriv (A.seq M) x) ^ 2 ≤ K ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr ha1
      have hleft := mul_le_mul hc2 hsq (sq_nonneg _) hC
      have hright := mul_le_mul hc1 ha2 (abs_nonneg _) hC
      have h := (abs_add_le _ _).trans (add_le_add
        (show |deriv (deriv (SmoothHuberApproximation.approx M cost)) (A.seq M x) *
          (deriv (A.seq M) x) ^ 2| ≤ C * K ^ 2 by
            simpa only [abs_mul, abs_of_nonneg (sq_nonneg (deriv (A.seq M) x))] using hleft)
        (show |deriv (SmoothHuberApproximation.approx M cost) (A.seq M x) *
          deriv (deriv (A.seq M)) x| ≤ C * K by simpa only [abs_mul] using hright))
      exact h.trans (by nlinarith)

/-- A package is only an intermediate proof object: its explicit compact
tests are inserted into the original balance identities here. -/
theorem Approximation.cutoff_balance {f : ℝ → ℝ} (A : Approximation f)
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ l, IsFiniteMeasure (m l)] [∀ e, IsFiniteMeasure (n e)]
    (hf : CompactBalance.Satisfies F m n) (l : Label)
    (hμ : m l ≪ volume.restrict (Ioi 0)) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x * f x) = 0 := by
  obtain ⟨K, hK, hb⟩ := A.bound (div_pos zero_lt_one (SmoothCutoff.scale_pos N))
    (2 * SmoothCutoff.scale N)
  obtain ⟨C, _, hC⟩ := CompactBalanceLimit.cutoff_generator_uniform_bound F N
    (fun M => (A.smooth M).differentiable (by norm_num))
    (fun M => (A.smooth M).contDiffOn) hb
  apply CompactBalanceLimit.labelBalance_of_test_limits F m n hf l
    (fun M => CompactBalanceLimit.cutoffTest N (A.seq M) (A.smooth M).contDiffOn) _ K C
  · exact CompactBalanceLimit.cutoff_value_uniform_bound N hK (fun M x hx => (hb M x hx).1)
  · intro x
    exact (A.value x).const_mul _
  · intro M
    exact Eventually.of_forall (hC M)
  · filter_upwards [hμ.ae_le A.jet] with x hx
    exact CompactBalanceLimit.cutoff_generator_tendsto F N
      (fun M => (A.smooth M).differentiable (by norm_num))
      (A.regular.differentiable (by norm_num))
      (fun M => second_differentiable (A.smooth M) x) hx.1 (A.value x) hx.2.1 hx.2.2

theorem Approximation.cutoff_balance_of_feasible {f : ℝ → ℝ} (A : Approximation f)
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {F : ℝ} {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hF : 1 < F) (hf : BalancedOccupation.Feasible F m n) (l : Label) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x * f x) = 0 := by
  have : ∀ l, IsFiniteMeasure (m l) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  exact A.cutoff_balance F m n hf.balance l (hf.absolutelyContinuous hF l) N

def upperApproximation {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    Approximation (ActivePairBias.upperBias F eta i j g r) :=
  primitiveApproximation (ActivePairBias.entranceSlope_contDiff_one hF eta j g)
    (ActivePairBias.tailSlope_contDiffOn_one hF eta i g) hr
    (ActivePairBias.slopes_match hF hr hroot)

def lowerApproximation {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) (cost : ℝ) :
    Approximation (ActivePairBias.lowerBias F eta cost i j g r) :=
  (Approximation.const (-cost)).add (upperApproximation hF hr hroot)

def differenceApproximation {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hw : 0 < w)
    (huroot : PairArea.curve F eta i j u = g) (hwroot : PairArea.curve F eta i j w = g) :
    Approximation (ActivePairBias.difference F eta cost i j g u w) :=
  (upperApproximation hF hw hwroot).sub (lowerApproximation hF hu huroot cost)

def huberDifferenceApproximation {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    Approximation (fun x => HuberPositivePart.psi cost (ActivePairBias.difference F eta cost i j g u w x)) :=
  (differenceApproximation hb.parameter hb.lower_pos hb.upper_pos hb.lower_root hb.upper_root).huber
    hb.cost_pos (ActivePairHuber.knots_ae_avoid hb Measure.AbsolutelyContinuous.rfl)

def huberBiasApproximation {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    Approximation (ActivePairHuber.bias F eta cost i j g u w) :=
  ((lowerApproximation hb.parameter hb.lower_pos hb.lower_root cost).add
    (huberDifferenceApproximation hb)).sub (Approximation.const cost)

/-- The concrete Huber term needs only actual band data and original
feasibility. The Gamma marginal and all approximations are derived. -/
theorem huber_difference_cutoff_balance
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {F eta cost i j g u w : ℝ} (hb : ActivePairHuber.Band F eta cost i j g u w)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (l : Label) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x *
      HuberPositivePart.psi cost (ActivePairBias.difference F eta cost i j g u w x)) = 0 :=
  (huberDifferenceApproximation hb).cutoff_balance_of_feasible hb.parameter hf l N

theorem huber_bias_cutoff_balance
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {F eta cost i j g u w : ℝ} (hb : ActivePairHuber.Band F eta cost i j g u w)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (l : Label) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x *
      ActivePairHuber.bias F eta cost i j g u w x) = 0 :=
  (huberBiasApproximation hb).cutoff_balance_of_feasible hb.parameter hf l N

def barBiasApproximation {K : ℕ} {F eta : ℝ} {level : Fin (K + 1) → ℝ}
    {g u w : Fin K → ℝ} (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w)
    (cost : ℝ) (k : Fin (K + 1)) : Approximation (AdjacentBias.barBias F eta cost level g u w k) := by
  have hc (a : ℝ) : Approximation (AdjacentBias.chi a) :=
    .ofContDiff (contDiff_const.mul contDiff_id)
  have hp (r : Fin K) : Approximation (AdjacentBias.component F eta cost level g u w k r) := by
    unfold AdjacentBias.component
    split_ifs
    · exact upperApproximation hF (hr.upper_pos r) (hr.upper_root r)
    · exact lowerApproximation hF (hr.lower_pos r) (hr.lower_root r) cost
  exact (hc (level 0)).add (.sum _ (fun r => (hp r).sub (hc (level r.castSucc))))

theorem barBias_cutoff_balance
    {Label : Type*} [Fintype Label] [DecidableEq Label] {K : ℕ}
    {F eta : ℝ} {level : Fin (K + 1) → ℝ} {g u w : Fin K → ℝ}
    (hF : 1 < F) (hr : AdjacentBias.Roots F eta level g u w) (cost : ℝ) (k : Fin (K + 1))
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (l : Label) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x *
      AdjacentBias.barBias F eta cost level g u w k x) = 0 :=
  (barBiasApproximation hF hr cost k).cutoff_balance_of_feasible hF hf l N

/-- The global finite-menu formula is built from the actual pair
primitives and Huber terms. No extra seam regularity is an input. -/
def adjacentHuberApproximation {K : ℕ} {F eta cost : ℝ} {level : Fin (K + 1) → ℝ}
    {g u w : Fin K → ℝ} (hF : 1 < F)
    (hb : ∀ r : Fin K, ActivePairHuber.Band F eta cost
      (level r.castSucc) (level r.succ) (g r) (u r) (w r)) (k : Fin (K + 1)) :
    Approximation (AdjacentHuberFamily.bias F eta cost level g u w k) := by
  have hr : AdjacentBias.Roots F eta level g u w :=
    ⟨fun r => (hb r).lower_pos, fun r => (hb r).upper_pos,
      fun r => (hb r).lower_root, fun r => (hb r).upper_root⟩
  have ht (r : Fin K) : Approximation
      (AdjacentHuberFamily.term cost (AdjacentHuberFamily.pairDifference F eta cost level g u w) k r) := by
    unfold AdjacentHuberFamily.term
    split_ifs
    · exact Approximation.const 0
    · exact differenceApproximation hF (hb r).lower_pos (hb r).upper_pos
        (hb r).lower_root (hb r).upper_root
    · exact huberDifferenceApproximation (hb r)
  exact (barBiasApproximation hF hr cost 0).add (.sum _ ht)

/-- The actual finite adjacent Huber certificate satisfies every fixed
cutoff balance in the original compact-C2 feasible measure class. -/
theorem adjacent_huber_cutoff_balance
    {Label : Type*} [Fintype Label] [DecidableEq Label] {K : ℕ}
    {F eta cost : ℝ} {level : Fin (K + 1) → ℝ} {g u w : Fin K → ℝ}
    (hF : 1 < F)
    (hb : ∀ r : Fin K, ActivePairHuber.Band F eta cost
      (level r.castSucc) (level r.succ) (g r) (u r) (w r)) (k : Fin (K + 1))
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (l : Label) (N : ℕ) :
    CompactBalance.labelBalance F m n l (fun x => SmoothCutoff.cutoff N x *
      AdjacentHuberFamily.bias F eta cost level g u w k x) = 0 :=
  (adjacentHuberApproximation hF hb k).cutoff_balance_of_feasible hF hf l N

end Switching.HuberGlueBalance
end
