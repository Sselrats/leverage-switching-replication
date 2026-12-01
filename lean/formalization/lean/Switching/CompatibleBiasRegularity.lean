import Switching.CompatibleBias

/-!
# Generator and growth of the compatible middle bias

The middle equation is solved on its actual continuation interval. On
the tails, the middle bias shares the corresponding outer Poisson slope.
Bounds are proved for this complete glued function, whose reciprocal-flux
terms cancel on the tails.
-/

noncomputable section
namespace Switching.CompatibleBiasRegularity
open Set MeasureTheory Filter
open CompatibleAreas CompatibleBias
open scoped Topology

theorem middleSlope_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta g k : ℝ) :
    HasDerivAt (middleSlope F eta g k)
      ((g - PairCost.meanReward eta 2) * GeneratorIdentity.thetaSlope F x +
        k * F * (1 - x) / (x * GreenPoisson.flux F x)) x := by
  have hd := (ActivePairBias.entranceSlope_hasDerivAt_pos hF hx eta 2 g).sub
    ((hasDerivAt_const x k).div (GreenPoisson.flux_hasDerivAt hF hx)
      (GreenPoisson.flux_pos hF hx).ne')
  convert hd using 1
  · rfl
  · have he : GammaMeasure.density F x = F * GreenPoisson.flux F x / x := by
      change GammaMeasure.density F x = F * (x * GammaMeasure.density F x / F) / x
      field_simp [(ThetaKernel.parameter_pos hF).ne', hx.ne']
    rw [he]
    field_simp [(GreenPoisson.flux_pos hF hx).ne', hx.ne']
    ring

theorem middleSlope_equation {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta g k : ℝ) :
    (1 - x) * middleSlope F eta g k x + (x / F) * deriv (middleSlope F eta g k) x =
      g - GeneratorIdentity.reward eta 2 x := by
  rw [(middleSlope_hasDerivAt hF hx eta g k).deriv]
  unfold middleSlope ActivePairBias.entranceSlope GeneratorIdentity.thetaSlope
    GeneratorIdentity.reward PairCost.meanReward
  field_simp [hx.ne', (ThetaKernel.parameter_pos hF).ne', (GreenPoisson.flux_pos hF hx).ne']
  ring

variable {F eta g k gamma a u zeta b beta : ℝ}

theorem middle_second_of_lt_gamma (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : 0 < x) (hxγ : x < gamma) :
    HasDerivAt (deriv (middle F eta g k gamma a beta))
      ((g - PairCost.meanReward eta 3) * GeneratorIdentity.thetaSlope F x) x := by
  apply (ActivePairBias.entranceSlope_hasDerivAt_pos h.parameter hx eta 3 g).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hxγ] with y hy
  exact middle_deriv_of_le_gamma h hy.le

theorem middle_second_of_between (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hγx : gamma < x) (hxβ : x < beta) :
    HasDerivAt (deriv (middle F eta g k gamma a beta))
      (deriv (middleSlope F eta g k) x) x := by
  apply (middleSlope_hasDerivAt h.parameter (h.gamma_pos.trans hγx) eta g k).differentiableAt.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hγx, eventually_lt_nhds hxβ] with y hγy hyβ
  exact middle_deriv_of_between h hγy hyβ.le

theorem middle_second_of_gt_beta (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hβx : beta < x) :
    HasDerivAt (deriv (middle F eta g k gamma a beta))
      (-(g - PairCost.meanReward eta 1) *
        (F / x * (-1 - (1 - x) * GreenPoisson.downwardDensity F x))) x := by
  apply (ActivePairBias.tailSlope_hasDerivAt h.parameter (h.beta_pos.trans hβx) eta 1 g).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hβx] with y hy
  exact middle_deriv_of_gt_beta h hy

theorem generator_middle_of_lt_gamma (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : 0 < x) (hxγ : x < gamma) :
    GeneratorIdentity.generator F (middle F eta g k gamma a beta) x =
      g - GeneratorIdentity.reward eta 3 x := by
  unfold GeneratorIdentity.generator
  rw [(middle_second_of_lt_gamma h hx hxγ).deriv, middle_deriv_of_le_gamma h hxγ.le]
  unfold ActivePairBias.entranceSlope GeneratorIdentity.thetaSlope
    GeneratorIdentity.reward PairCost.meanReward
  field_simp [hx.ne', (ThetaKernel.parameter_pos h.parameter).ne']
  ring

theorem generator_middle_of_between (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hγx : gamma < x) (hxβ : x < beta) :
    GeneratorIdentity.generator F (middle F eta g k gamma a beta) x =
      g - GeneratorIdentity.reward eta 2 x := by
  unfold GeneratorIdentity.generator
  rw [(middle_second_of_between h hγx hxβ).deriv, middle_deriv_of_between h hγx hxβ.le]
  exact middleSlope_equation h.parameter (h.gamma_pos.trans hγx) eta g k

theorem generator_middle_of_gt_beta (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hβx : beta < x) :
    GeneratorIdentity.generator F (middle F eta g k gamma a beta) x =
      g - GeneratorIdentity.reward eta 1 x := by
  unfold GeneratorIdentity.generator
  rw [(middle_second_of_gt_beta h hβx).deriv, middle_deriv_of_gt_beta h hβx]
  unfold ActivePairBias.tailSlope GeneratorIdentity.reward PairCost.meanReward
  field_simp [(h.beta_pos.trans hβx).ne', (ThetaKernel.parameter_pos h.parameter).ne']
  ring

theorem generator_middle_le (h : RootOrder F eta g k gamma a u zeta b beta)
    {x : ℝ} (hx : 0 < x) (hxγ : x ≠ gamma) (hxβ : x ≠ beta) :
    GeneratorIdentity.generator F (middle F eta g k gamma a beta) x +
      GeneratorIdentity.reward eta 2 x ≤ g := by
  rcases lt_or_gt_of_ne hxγ with hleft | hright
  · rw [generator_middle_of_lt_gamma h hx hleft]
    have hr := ActivePairBias.reward_le_above_of_le_peak (by norm_num : (2 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) < (2 + 3) / 2) (hleft.le.trans h.gamma_lt_peak.le)
    linarith
  · rcases lt_or_gt_of_ne hxβ with hmid | htail
    · rw [generator_middle_of_between h hright hmid]
      linarith
    · rw [generator_middle_of_gt_beta h htail]
      have hr := ActivePairBias.reward_le_below_of_peak_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) < (1 + 2) / 2) (h.peak_lt_beta.le.trans htail.le)
      linarith

theorem middle_twice_differentiable_ae {μ : Measure ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (middle F eta g k gamma a beta)) x := by
  apply hμ.ae_le
  filter_upwards [(middleApproximation h).jet] with x hx
  exact hx.1

theorem generator_middle_le_ae {μ : Measure ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (middle F eta g k gamma a beta) x +
      GeneratorIdentity.reward eta 2 x ≤ g := by
  apply hμ.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne gamma,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne beta] with x hx hxγ hxβ
  exact generator_middle_le h hx hxγ hxβ

theorem generator_middle_eq_branches_ae {μ : Measure ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    (fun x => GeneratorIdentity.generator F (middle F eta g k gamma a beta) x) =ᵐ[μ]
      (fun x => if x < gamma then g - GeneratorIdentity.reward eta 3 x
        else if x < beta then g - GeneratorIdentity.reward eta 2 x
        else g - GeneratorIdentity.reward eta 1 x) := by
  apply hμ.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne gamma,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne beta] with x hx hxγ hxβ
  rcases lt_or_gt_of_ne hxγ with hleft | hright
  · rw [ite_eq_left hleft]
    exact generator_middle_of_lt_gamma h hx hleft
  · rw [ite_eq_right (not_lt.mpr hright.le)]
    rcases lt_or_gt_of_ne hxβ with hmid | htail
    · rw [ite_eq_left hmid]
      exact generator_middle_of_between h hright hmid
    · rw [ite_eq_right (not_lt.mpr htail.le)]
      exact generator_middle_of_gt_beta h htail

theorem generator_middle_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (GeneratorIdentity.generator F (middle F eta g k gamma a beta)) μ := by
  have h₁ : Integrable (fun x => g - GeneratorIdentity.reward eta 1 x) μ :=
    (integrable_const g).sub (GeneratorIntegrability.reward_integrable hid eta 1)
  have h₂ : Integrable (fun x => g - GeneratorIdentity.reward eta 2 x) μ :=
    (integrable_const g).sub (GeneratorIntegrability.reward_integrable hid eta 2)
  have h₃ : Integrable (fun x => g - GeneratorIdentity.reward eta 3 x) μ :=
    (integrable_const g).sub (GeneratorIntegrability.reward_integrable hid eta 3)
  exact (Integrable.piecewise measurableSet_Iio h₃.integrableOn
    (Integrable.piecewise measurableSet_Iio h₂.integrableOn h₁.integrableOn).integrableOn).congr
      (generator_middle_eq_branches_ae h hμ).symm

theorem middle_deriv_bounded (h : RootOrder F eta g k gamma a u zeta b beta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |deriv (middle F eta g k gamma a beta) x| ≤ K := by
  obtain ⟨L, hL, hleft⟩ := ActivePairBias.slope_bounded h.parameter h.gamma_pos eta 1 3 g
  obtain ⟨R, _, hright⟩ := ActivePairBias.slope_bounded h.parameter h.beta_pos eta 1 3 g
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc gamma beta)).bddAbove_image
    ((middle_C1 h).continuous_deriv le_rfl).abs.continuousOn
  refine ⟨max L (max M R), hL.trans (le_max_left _ _), fun x hx => ?_⟩
  by_cases hxγ : x ≤ gamma
  · rw [middle_deriv_of_le_gamma h hxγ]
    have ht := hleft x hx
    simp only [ActivePairBias.slope, ite_eq_left hxγ] at ht
    exact ht.trans (le_max_left _ _)
  · by_cases hxβ : x ≤ beta
    · exact (hM ⟨x, ⟨(lt_of_not_ge hxγ).le, hxβ⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [middle_deriv_of_gt_beta h (lt_of_not_ge hxβ)]
      have ht := hright x hx
      simp only [ActivePairBias.slope, ite_eq_right hxβ] at ht
      exact ht.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem middle_bounds (h : RootOrder F eta g k gamma a u zeta b beta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (middle F eta g k gamma a beta) x| ≤ K ∧
      |middle F eta g k gamma a beta x| ≤ K * (1 + x) := by
  obtain ⟨K, hK, hd⟩ := middle_deriv_bounded h
  let c := |middle F eta g k gamma a beta 0|
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨K + c, add_nonneg hK hc, fun x hx => ⟨(hd x hx).trans (by linarith), ?_⟩⟩
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := middle F eta g k gamma a beta) (s := Ici 0)
    (fun y _ => (middle_C1 h).differentiable (by norm_num) y)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hd y hy)
    (convex_Ici 0) (show (0 : ℝ) ∈ Ici 0 by norm_num) hx
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx] at hb
  have ht : |middle F eta g k gamma a beta x| ≤ K * x + c := by
    calc
      _ = |(middle F eta g k gamma a beta x - middle F eta g k gamma a beta 0) +
          middle F eta g k gamma a beta 0| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb le_rfl)
  exact ht.trans (by nlinarith)

def biasApproximation (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (i : Fin 3) :
    HuberGlueBalance.Approximation (bias F eta cost g k gamma a b beta i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun n => Fin.elim0 n) l) j) i
  · exact HuberGlueBalance.lowerApproximation h.parameter h.a_pos h.a_root
      (coupling F eta g k gamma a beta)
  · exact (middleApproximation h).sub (HuberGlueBalance.Approximation.const cost)
  · exact HuberGlueBalance.upperApproximation h.parameter h.b_pos h.b_root

theorem bias_C1 (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (bias F eta cost g k gamma a b beta i) := (biasApproximation h cost i).regular

theorem bias_cutoff_balance (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ)
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (l : Label) (i : Fin 3) (M : ℕ) :
    CompactBalance.labelBalance F m n l
      (fun x => SmoothCutoff.cutoff M x * bias F eta cost g k gamma a b beta i x) = 0 :=
  (biasApproximation h cost i).cutoff_balance_of_feasible h.parameter hf l M

theorem middle_shift_generator (F eta cost g k gamma a beta x : ℝ) :
    GeneratorIdentity.generator F (fun y => middle F eta g k gamma a beta y - cost) x =
      GeneratorIdentity.generator F (middle F eta g k gamma a beta) x := by
  have he : (fun y => middle F eta g k gamma a beta y - cost) =
      fun y => -cost + middle F eta g k gamma a beta y := by funext y; ring
  rw [he]
  exact GeneratorIntegrability.generator_const_add _ _ _ _

theorem bias_twice_differentiable_ae {μ : Measure ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (i : Fin 3)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (bias F eta cost g k gamma a b beta i)) x :=
  hμ.ae_le ((biasApproximation h cost i).jet.mono fun _ hx => hx.1)

theorem bias_generator_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (i : Fin 3)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i)) μ := by
  fin_cases i
  · exact ActivePairBias.generator_lowerBias_integrable h.parameter h.a_pos h.a_root hid hμ
  · change Integrable (GeneratorIdentity.generator F
      (fun y => middle F eta g k gamma a beta y - cost)) μ
    exact (generator_middle_integrable h hid hμ).congr
      (Eventually.of_forall fun x => (middle_shift_generator F eta cost g k gamma a beta x).symm)
  · exact ActivePairBias.generator_upperBias_integrable h.parameter h.b_pos h.b_root hid hμ

theorem bias_bounds (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (bias F eta cost g k gamma a b beta i) x| ≤ K ∧
      |bias F eta cost g k gamma a b beta i x| ≤ K * (1 + x) := by
  fin_cases i
  · exact ActivePairBias.lowerBias_bounds h.parameter h.a_pos h.a_root
      (coupling F eta g k gamma a beta)
  · obtain ⟨K, hK, hb⟩ := middle_bounds h
    refine ⟨K + |cost|, by positivity, fun x hx => ?_⟩
    change |deriv (fun y => middle F eta g k gamma a beta y - cost) x| ≤ K + |cost| ∧ _
    have hd := ((middle_C1 h).differentiable (by norm_num) x).hasDerivAt.sub_const cost
    rw [hd.deriv]
    refine ⟨(hb x hx).1.trans (by linarith [abs_nonneg cost]), ?_⟩
    change |middle F eta g k gamma a beta x - cost| ≤ _
    have ht : |middle F eta g k gamma a beta x - cost| ≤
        |middle F eta g k gamma a beta x| + |cost| := abs_sub _ _
    have hf := (hb x hx).2
    nlinarith [mul_nonneg (abs_nonneg cost) hx]
  · exact ActivePairBias.upperBias_bounds h.parameter h.b_pos h.b_root

end Switching.CompatibleBiasRegularity
end
