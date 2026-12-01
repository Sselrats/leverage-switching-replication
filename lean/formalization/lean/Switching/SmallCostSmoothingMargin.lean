import Switching.GeneralSmallCostPair

/-!
# A small-cost margin for the all-jump smoothing error

A local bound on the curve derivative gives a lower bound on its actual
positive-part area. Since that derivative vanishes at the crossing, this
controls the squared peak deficit divided by the switching cost without
assuming a Taylor expansion or a power-law rate.
-/

noncomputable section
namespace Switching.SmallCostSmoothingMargin
open Set Filter MeasureTheory
open scoped Topology

theorem bandArea_le_area_of_integrable {F eta i j g u w : ℝ} (hF : 1 < F)
    (hg : IntegrableOn (PairArea.areaDensity F eta i j g) (Ioi 0))
    (hu : 0 < u) (huw : u ≤ w) :
    PairArea.bandArea F eta i j u w g ≤ PairArea.area F eta i j g := by
  have hp : IntervalIntegrable (PairArea.areaDensity F eta i j g) volume u w :=
    ((PairArea.areaDensity_continuousOn hF eta i j g).mono
      (show Icc u w ⊆ Ioi 0 from fun _ hx => hu.trans_le hx.1)).intervalIntegrable_of_Icc huw
  calc
    PairArea.bandArea F eta i j u w g ≤ ∫ x in u..w, PairArea.areaDensity F eta i j g x := by
      apply intervalIntegral.integral_mono_on huw (PairArea.bandArea_integrable hF hu huw eta i j g) hp
      intro x hx
      exact div_le_div_of_nonneg_right (le_max_left _ _) (GreenPoisson.flux_pos hF (hu.trans_le hx.1)).le
    _ ≤ PairArea.area F eta i j g := by
      rw [intervalIntegral.integral_of_le huw]
      apply setIntegral_mono_set hg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact PairArea.areaDensity_nonneg hF hx eta i j g
      · exact Eventually.of_forall fun _ hx => hu.trans hx.1

/-- A rectangle under the positive-part curve is constructed on the left
of the peak. The derivative and flux bounds refer to actual functions. -/
theorem deficit_sq_le_area {F eta i j g a p L Q : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hap : a < p) (hL : 0 < L) (hQ : 0 < Q)
    (hd : 0 < PairArea.curve F eta i j p - g)
    (hsmall : PairArea.curve F eta i j p - g < 2 * L * (p - a))
    (hder : ∀ x ∈ Icc a p, |deriv (PairArea.curve F eta i j) x| ≤ L)
    (hq : ∀ x ∈ Icc a p, GreenPoisson.flux F x ≤ Q)
    (hg : IntegrableOn (PairArea.areaDensity F eta i j g) (Ioi 0)) :
    (PairArea.curve F eta i j p - g) ^ 2 ≤ 4 * L * Q * PairArea.area F eta i j g := by
  let d := PairArea.curve F eta i j p - g
  let s := d / (2 * L)
  let t := p - s
  have hs : 0 < s := div_pos hd (by positivity)
  have hsa : s < p - a := (div_lt_iff₀ (by positivity : 0 < 2 * L)).2 (by nlinarith)
  have hat : a < t := by dsimp [t]; linarith
  have htp : t < p := by dsimp [t]; linarith
  have ht : 0 < t := ha.trans hat
  have hLs : L * s = d / 2 := by dsimp [s]; field_simp
  have hbound : ∀ x ∈ Icc t p,
      d / (2 * Q) ≤ (PairArea.curve F eta i j x - g) / GreenPoisson.flux F x := by
    intro x hx
    have hxa : x ∈ Icc a p := ⟨hat.le.trans hx.1, hx.2⟩
    have hmvt := (convex_Icc a p).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (PairArea.curve_hasDerivAt hF (ha.trans_le hy.1) eta i j).differentiableAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hder y hy)
      hxa (show p ∈ Icc a p from ⟨hap.le, le_rfl⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hmvt
    have hdist : p - x ≤ s := by dsimp [t] at hx; linarith [hx.1]
    have hval : d / 2 ≤ PairArea.curve F eta i j x - g := by
      have hmvt' := (le_abs_self (PairArea.curve F eta i j p - PairArea.curve F eta i j x)).trans hmvt
      have hmul := mul_le_mul_of_nonneg_left hdist hL.le
      rw [hLs] at hmul
      dsimp [d] at *
      linarith
    apply (le_div_iff₀ (GreenPoisson.flux_pos hF (ha.trans_le hxa.1))).2
    calc
      d / (2 * Q) * GreenPoisson.flux F x ≤ d / (2 * Q) * Q :=
        mul_le_mul_of_nonneg_left (hq x hxa) (div_nonneg hd.le (by positivity))
      _ = d / 2 := by field_simp
      _ ≤ PairArea.curve F eta i j x - g := hval
  have hi := intervalIntegral.integral_mono_on htp.le (intervalIntegrable_const)
    (PairArea.bandArea_integrable hF ht htp.le eta i j g) hbound
  have hband : d ^ 2 / (4 * L * Q) ≤ PairArea.bandArea F eta i j t p g := by
    convert hi using 1
    · rw [intervalIntegral.integral_const]
      dsimp [t, s]
      field_simp
      ring
    · rfl
  have hfinal := hband.trans (bandArea_le_area_of_integrable hF hg ht htp.le)
  have hden : 0 < 4 * L * Q := by positivity
  have he := (div_le_iff₀ hden).mp hfinal
  dsimp only [d] at he
  nlinarith

/-- One flux bound works while the derivative bound is made arbitrarily
small by shrinking the neighborhood of the crossing. -/
theorem exists_local_bounds {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ L : ℝ, 0 < L → ∃ a : ℝ,
      0 < a ∧ a < PairArea.peak eta i j ∧
      (∀ x ∈ Icc a (PairArea.peak eta i j), |deriv (PairArea.curve F eta i j) x| ≤ L) ∧
      (∀ x ∈ Icc a (PairArea.peak eta i j), GreenPoisson.flux F x ≤ Q) := by
  let p := PairArea.peak eta i j
  have hp : 0 < p := PairArea.peak_pos heta hm
  let Q := GreenPoisson.flux F p + 1
  have hQ : 0 < Q := by dsimp [Q]; linarith [GreenPoisson.flux_pos hF hp]
  refine ⟨Q, hQ, ?_⟩
  intro L hL
  let D := fun x => GammaMeasure.density F x * (j - i) * (eta - (i + j) / 2 * x)
  have hDc : Continuous D := ((GammaMeasure.density_continuous hF).mul continuous_const).mul
    (continuous_const.sub (continuous_const.mul continuous_id))
  have hmulp : (i + j) / 2 * p = eta := by
    have hsum : i + j ≠ 0 := by linarith
    dsimp [p, PairArea.peak]
    field_simp [hsum]
  have hDz : D p = 0 := by dsimp only [D]; rw [hmulp, sub_self, mul_zero]
  have hDe : ∀ᶠ x in 𝓝 p, |D x| < L :=
    hDc.abs.continuousAt.tendsto.eventually (eventually_lt_nhds (by rwa [hDz, abs_zero]))
  have hqe : ∀ᶠ x in 𝓝 p, GreenPoisson.flux F x < Q :=
    (GreenPoisson.flux_hasDerivAt hF hp).continuousAt.tendsto.eventually
      (eventually_lt_nhds (by dsimp [Q]; linarith))
  obtain ⟨l, r, hlr, hsub⟩ := ((eventually_gt_nhds hp).and (hDe.and hqe)).exists_Ioo_subset
  let a := (l + p) / 2
  have hla : l < a := by dsimp [a]; linarith [hlr.1]
  have hap : a < p := by dsimp [a]; linarith [hlr.1]
  have ha : 0 < a := (hsub ⟨hla, hap.trans hlr.2⟩).1
  have hxmem : ∀ x ∈ Icc a p, x ∈ Ioo l r :=
    fun x hx => ⟨hla.trans_le hx.1, hx.2.trans_lt hlr.2⟩
  refine ⟨a, ha, hap, ?_, ?_⟩
  · intro x hx
    rw [(PairArea.curve_hasDerivAt hF (ha.trans_le hx.1) eta i j).deriv]
    exact (hsub (hxmem x hx)).2.1.le
  · intro x hx
    exact (hsub (hxmem x hx)).2.2.le

/-- This is precisely the vanishing factor in the all-jump interpolation
error. The limit is derived for the actual full pair measure value. -/
theorem deficit_sq_div_cost_tendsto_zero {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost =>
      (PairArea.curve F eta i j (PairArea.peak eta i j) -
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) ^ 2 / cost)
      (𝓝[>] 0) (𝓝 0) := by
  have hm : 0 < (i + j) / 2 := by linarith
  let p := PairArea.peak eta i j
  let V := fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta
  have hp : 0 < p := PairArea.peak_pos heta hm
  have ht : Tendsto (fun c => PairArea.curve F eta i j p - V c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [p, V, sub_self] using (tendsto_const_nhds (x := PairArea.curve F eta i j p)).sub
      (GeneralSmallCostPair.value_tendsto_peak hF heta hi hij)
  obtain ⟨Q, hQ, hb⟩ := exists_local_bounds hF heta hm
  apply tendsto_order.2
  constructor
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hz.trans_le (div_nonneg (sq_nonneg _) (show (0 : ℝ) ≤ c from hc.le))
  · intro ε hε
    let L := ε / (16 * Q)
    have hL : 0 < L := div_pos hε (by positivity)
    obtain ⟨a, ha, hap, hder, hq⟩ := hb L hL
    have hsmall : 0 < 2 * L * (p - a) := mul_pos (by positivity) (sub_pos.mpr hap)
    have he := GeneralSmallCostPair.eventually_band_in_neighborhood hF heta hi hij ha hap
      (show PairArea.peak eta i j < p + 1 by dsimp [p]; linarith)
    filter_upwards [self_mem_nhdsWithin, he, ht.eventually (eventually_lt_nhds hsmall)]
      with c hc hband hgap
    obtain ⟨u, w, hu, _, hup, hpw, _, hueq, hweq, harea, _⟩ := hband
    have hg : 0 < PairArea.curve F eta i j p - V c := by
      apply sub_pos.mpr
      dsimp only [V]
      rw [← hueq]
      exact PairArea.curve_strictMonoOn hF heta hij hm
        ⟨hu.le, hup.le⟩ ⟨hp.le, le_rfl⟩ hup
    have hint := HighPremiumArea.areaDensity_integrable_of_lower_roots hF heta hij hm
      hu hup hpw hueq hweq le_rfl
    have hbound := deficit_sq_le_area hF ha hap hL hQ hg hgap hder hq hint
    rw [harea] at hbound
    have hquot : (PairArea.curve F eta i j p - V c) ^ 2 / c ≤ 8 * L * Q := by
      apply (div_le_iff₀ hc).2
      nlinarith
    have hLQ : 8 * L * Q = ε / 2 := by dsimp [L]; field_simp; ring
    exact hquot.trans_lt (hLQ ▸ half_lt_self hε)

end Switching.SmallCostSmoothingMargin
end
