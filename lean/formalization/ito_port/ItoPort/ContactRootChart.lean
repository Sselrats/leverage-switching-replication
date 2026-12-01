import Switching.ContactArea
import Switching.CompatibleBiasStrip

/-!
# Actual joint charts for the six compatible contact roots

At a positive simple-root configuration, the scalar implicit-function theorem
constructs all six roots jointly in `(premium, gain, auxiliary level)`. Their
strict order and the actual root equations persist on one neighborhood. The
coupling below is the actual oriented-area functional evaluated at these
constructed roots, not an assumed smooth surrogate.
-/

noncomputable section
namespace ItoPort.ContactRootChart
open Switching CompatibleAreas Set Filter
open scoped Topology ContDiff

abbrev Parameters := ℝ × ℝ × ℝ

/-- The manuscript's six positive roots are simple. -/
structure SimpleRoots (F eta gamma a u zeta b beta : ℝ) : Prop where
  gamma_simple : PairPremiumDerivative.stateSlope F eta 2 3 gamma ≠ 0
  a_simple : PairPremiumDerivative.stateSlope F eta 1 3 a ≠ 0
  u_simple : PairPremiumDerivative.stateSlope F eta 1 2 u ≠ 0
  zeta_simple : PairPremiumDerivative.stateSlope F eta 2 3 zeta ≠ 0
  b_simple : PairPremiumDerivative.stateSlope F eta 1 3 b ≠ 0
  beta_simple : PairPremiumDerivative.stateSlope F eta 1 2 beta ≠ 0

/-- Strictly ordered actual roots straddle their peaks, so all slopes are
nonzero already from `RootOrder`; no extra simplicity premise is required. -/
theorem simpleRoots_of_rootOrder {F eta g k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) :
    SimpleRoots F eta gamma a u zeta b beta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (PairPremiumDerivative.stateSlope_pos h.parameter (by norm_num) (by norm_num)
      h.gamma_pos (CompatibleBiasStrip.upper_peaks h).1).ne'
  · exact (PairPremiumDerivative.stateSlope_pos h.parameter (by norm_num) (by norm_num)
      h.a_pos (CompatibleBiasStrip.outer_peaks h).1).ne'
  · exact (PairPremiumDerivative.stateSlope_pos h.parameter (by norm_num) (by norm_num)
      h.u_pos (CompatibleBiasStrip.lower_peaks h).1).ne'
  · exact (PairPremiumDerivative.stateSlope_neg h.parameter (by norm_num) (by norm_num)
      h.zeta_pos (CompatibleBiasStrip.upper_peaks h).2).ne
  · exact (PairPremiumDerivative.stateSlope_neg h.parameter (by norm_num) (by norm_num)
      h.b_pos (CompatibleBiasStrip.outer_peaks h).2).ne
  · exact (PairPremiumDerivative.stateSlope_neg h.parameter (by norm_num) (by norm_num)
      h.beta_pos (CompatibleBiasStrip.lower_peaks h).2).ne

/-- A joint chart records its actual local equations through `RootOrder`. -/
structure Chart (F eta g k gamma a u zeta b beta : ℝ) where
  gammaRoot : Parameters → ℝ
  aRoot : Parameters → ℝ
  uRoot : Parameters → ℝ
  zetaRoot : Parameters → ℝ
  bRoot : Parameters → ℝ
  betaRoot : Parameters → ℝ
  gamma_self : gammaRoot (eta, g, k) = gamma
  a_self : aRoot (eta, g, k) = a
  u_self : uRoot (eta, g, k) = u
  zeta_self : zetaRoot (eta, g, k) = zeta
  b_self : bRoot (eta, g, k) = b
  beta_self : betaRoot (eta, g, k) = beta
  gamma_smooth : ContDiffAt ℝ ∞ gammaRoot (eta, g, k)
  a_smooth : ContDiffAt ℝ ∞ aRoot (eta, g, k)
  u_smooth : ContDiffAt ℝ ∞ uRoot (eta, g, k)
  zeta_smooth : ContDiffAt ℝ ∞ zetaRoot (eta, g, k)
  b_smooth : ContDiffAt ℝ ∞ bRoot (eta, g, k)
  beta_smooth : ContDiffAt ℝ ∞ betaRoot (eta, g, k)
  eventually_order : ∀ᶠ p in 𝓝 (eta, g, k),
    RootOrder F p.1 p.2.1 p.2.2 (gammaRoot p) (aRoot p) (uRoot p)
      (zetaRoot p) (bRoot p) (betaRoot p)

private theorem exists_pulled_root {F : ℝ} {p₀ : Parameters} {x i j : ℝ}
    (hF : 1 < F) (hx : 0 < x)
    (hs : PairPremiumDerivative.stateSlope F p₀.1 i j x ≠ 0)
    (level : Parameters → ℝ) (hlevel : ContDiffAt ℝ ∞ level p₀)
    (he : PairArea.curve F p₀.1 i j x = level p₀) :
    ∃ r : Parameters → ℝ, r p₀ = x ∧ ContDiffAt ℝ ∞ r p₀ ∧
      ∀ᶠ p in 𝓝 p₀, PairArea.curve F p.1 i j (r p) = level p := by
  let r := PairRootChart.root (g := level p₀) hF hx hs
  have hm : ContDiffAt ℝ ∞ (fun p : Parameters => (p.1, level p)) p₀ :=
    contDiffAt_fst.prodMk hlevel
  refine ⟨fun p => r (p.1, level p), PairRootChart.root_self hF hx hs,
    (PairRootChart.root_contDiffAt hF hx hs).comp p₀ hm, ?_⟩
  exact hm.continuousAt.tendsto.eventually (PairRootChart.eventually_curve_root hF hx hs he)

/-- All six chart functions are constructed from the actual pair-root IFT. -/
theorem exists_chart {F eta g k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hs : SimpleRoots F eta gamma a u zeta b beta) :
    Nonempty (Chart F eta g k gamma a u zeta b beta) := by
  let p₀ : Parameters := (eta, g, k)
  have hmid : ContDiffAt ℝ ∞ (fun p : Parameters => PairCost.meanReward p.1 2 + p.2.2) p₀ := by
    unfold PairCost.meanReward
    fun_prop
  have hγ : PairArea.curve F eta 2 3 gamma = PairCost.meanReward eta 2 + k := by
    have hh := h.gamma_root
    unfold middleIncrement at hh
    linarith
  have hζ : PairArea.curve F eta 2 3 zeta = PairCost.meanReward eta 2 + k := by
    have hh := h.zeta_root
    unfold middleIncrement at hh
    linarith
  obtain ⟨rγ, hγ0, hγs, hγe⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.gamma_pos
    hs.gamma_simple (fun p => PairCost.meanReward p.1 2 + p.2.2) hmid hγ
  obtain ⟨ra, ha0, has, hae⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.a_pos
    hs.a_simple (fun p => p.2.1) contDiffAt_snd.fst h.a_root
  obtain ⟨ru, hu0, hus, hue⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.u_pos
    hs.u_simple (fun p => p.2.1 - p.2.2) (contDiffAt_snd.fst.sub contDiffAt_snd.snd) h.u_root
  obtain ⟨rζ, hζ0, hζs, hζe⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.zeta_pos
    hs.zeta_simple (fun p => PairCost.meanReward p.1 2 + p.2.2) hmid hζ
  obtain ⟨rb, hb0, hbs, hbe⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.b_pos
    hs.b_simple (fun p => p.2.1) contDiffAt_snd.fst h.b_root
  obtain ⟨rβ, hβ0, hβs, hβe⟩ := exists_pulled_root (p₀ := p₀) h.parameter h.beta_pos
    hs.beta_simple (fun p => p.2.1 - p.2.2) (contDiffAt_snd.fst.sub contDiffAt_snd.snd) h.beta_root
  refine ⟨⟨rγ, ra, ru, rζ, rb, rβ, hγ0, ha0, hu0, hζ0, hb0, hβ0,
    hγs, has, hus, hζs, hbs, hβs, ?_⟩⟩
  have hpremium : ∀ᶠ p : Parameters in 𝓝 p₀, 0 < p.1 :=
    (continuousAt_const.eventually_lt continuousAt_fst h.premium)
  have hpos : ∀ᶠ p in 𝓝 p₀, 0 < rγ p :=
    continuousAt_const.eventually_lt hγs.continuousAt (by rw [hγ0]; exact h.gamma_pos)
  have hγa := hγs.continuousAt.eventually_lt has.continuousAt
    (show rγ p₀ < ra p₀ by rw [hγ0, ha0]; exact h.gamma_lt_a)
  have hau := has.continuousAt.eventually_lt hus.continuousAt
    (show ra p₀ < ru p₀ by rw [ha0, hu0]; exact h.a_lt_u)
  have huζ := hus.continuousAt.eventually_lt hζs.continuousAt
    (show ru p₀ < rζ p₀ by rw [hu0, hζ0]; exact h.u_lt_zeta)
  have hζb := hζs.continuousAt.eventually_lt hbs.continuousAt
    (show rζ p₀ < rb p₀ by rw [hζ0, hb0]; exact h.zeta_lt_b)
  have hbβ := hbs.continuousAt.eventually_lt hβs.continuousAt
    (show rb p₀ < rβ p₀ by rw [hb0, hβ0]; exact h.b_lt_beta)
  have hp23 : ContinuousAt (fun p : Parameters => PairArea.peak p.1 2 3) p₀ := by
    unfold PairArea.peak
    fun_prop
  have hp12 : ContinuousAt (fun p : Parameters => PairArea.peak p.1 1 2) p₀ := by
    unfold PairArea.peak
    fun_prop
  have hγpeak := hγs.continuousAt.eventually_lt hp23
    (show rγ p₀ < PairArea.peak p₀.1 2 3 by rw [hγ0]; exact h.gamma_lt_peak)
  have hpeakβ := hp12.eventually_lt hβs.continuousAt
    (show PairArea.peak p₀.1 1 2 < rβ p₀ by rw [hβ0]; exact h.peak_lt_beta)
  filter_upwards [hpremium, hpos, hγa, hau, huζ, hζb, hbβ, hγpeak, hpeakβ,
    hγe, hae, hue, hζe, hbe, hβe] with p hp hpos hγa hau huζ hζb hbβ hγp hpβ hγ ha hu hζ hb hβ
  refine ⟨h.parameter, hp, hpos, hγa, hau, huζ, hζb, hbβ, hγp, hpβ,
    ha, hb, hu, hβ, ?_, ?_⟩
  · unfold middleIncrement
    linarith
  · unfold middleIncrement
    linarith

/-- The paper's actual root-order hypotheses alone construct the joint chart. -/
theorem exists_chart_of_rootOrder {F eta g k gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) :
    Nonempty (Chart F eta g k gamma a u zeta b beta) :=
  exists_chart h (simpleRoots_of_rootOrder h)

variable {F eta g k gamma a u zeta b beta : ℝ}


private theorem exists_scalar_implicit {f : (ℝ × ℝ) × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {x₀ d : ℝ}
    (hc : ContDiffAt ℝ ∞ f (p₀, x₀))
    (hd : HasDerivAt (fun v => f (p₀, v)) d x₀) (hne : d ≠ 0) :
    ∃ r : ℝ × ℝ → ℝ, r p₀ = x₀ ∧ ContDiffAt ℝ ∞ r p₀ ∧
      ∀ᶠ p in 𝓝 p₀, f (p, r p) = f (p₀, x₀) := by
  have he := ((hc.differentiableAt (by simp)).hasFDerivAt.comp x₀
    (hasFDerivAt_prodMk_right p₀ x₀)).unique hd.hasFDerivAt
  have hp : fderiv ℝ f (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      d • ContinuousLinearMap.id ℝ ℝ := by
    calc
      _ = (1 : ℝ →L[ℝ] ℝ).smulRight d := he
      _ = _ := by ext; simp [mul_comm]
  have hi : (fderiv ℝ f (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hp]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext; simp [hne]
    · ext; simp [hne]
  exact ⟨hc.implicitFunction (by simp) hi, hc.implicitFunction_apply_self (by simp) hi,
    hc.contDiffAt_implicitFunction (by simp) hi,
    hc.eventually_apply_implicitFunction (by simp) hi⟩

namespace Chart
variable (C : Chart F eta g k gamma a u zeta b beta)

/-- The actual oriented coupling evaluated at the constructed roots. -/
def Q (p : Parameters) : ℝ :=
  coupling F p.1 p.2.1 p.2.2 (C.gammaRoot p) (C.aRoot p) (C.betaRoot p)

theorem Q_self : C.Q (eta, g, k) = coupling F eta g k gamma a beta := by
  simp only [Q, C.gamma_self, C.a_self, C.beta_self]

/-- Smoothness follows from the proved primitive identity for the actual area. -/
theorem Q_contDiffAt (h : RootOrder F eta g k gamma a u zeta b beta) :
    ContDiffAt ℝ ∞ C.Q (eta, g, k) := by
  have hEg := (ContactArea.E_contDiffAt h.parameter (by rw [C.gamma_self]; exact h.gamma_pos)).comp (eta, g, k) C.gamma_smooth
  have hEa := (ContactArea.E_contDiffAt h.parameter (by rw [C.a_self]; exact h.a_pos)).comp (eta, g, k) C.a_smooth
  have hEb := (ContactArea.E_contDiffAt h.parameter (by rw [C.beta_self]; exact h.beta_pos)).comp (eta, g, k) C.beta_smooth
  have hAg := (ContactArea.A_contDiffAt h.parameter (by rw [C.gamma_self]; exact h.gamma_pos)).comp (eta, g, k) C.gamma_smooth
  have hAa := (ContactArea.A_contDiffAt h.parameter (by rw [C.a_self]; exact h.a_pos)).comp (eta, g, k) C.a_smooth
  have hAb := (ContactArea.A_contDiffAt h.parameter (by rw [C.beta_self]; exact h.beta_pos)).comp (eta, g, k) C.beta_smooth
  have hgamma := C.gamma_smooth
  have ha := C.a_smooth
  have hbeta := C.beta_smooth
  have hc : ContDiffAt ℝ ∞ (fun p : Parameters =>
      (p.1 - 1 / 2 - p.2.1 + p.2.2) * (ContactArea.E F (C.betaRoot p) - ContactArea.E F (C.aRoot p)) +
      (p.1 - 3 / 2) * (ContactArea.A F (C.betaRoot p) - ContactArea.A F (C.aRoot p)) +
      (3 / 2 : ℝ) * (C.betaRoot p - C.aRoot p) -
      p.2.2 * (ContactArea.E F (C.gammaRoot p) - ContactArea.E F (C.aRoot p)) +
      (p.1 - 5 / 2) * (ContactArea.A F (C.gammaRoot p) - ContactArea.A F (C.aRoot p)) +
      (5 / 2 : ℝ) * (C.gammaRoot p - C.aRoot p)) (eta, g, k) := by
    fun_prop
  apply hc.congr_of_eventuallyEq
  filter_upwards [C.eventually_order] with p hp
  exact ContactArea.coupling_eq_primitive hp.parameter hp.gamma_pos hp.a_pos hp.beta_pos p.1 p.2.1 p.2.2

/-- The gain partial of the actual joint area is minus the positive duration. -/
theorem Q_gain_hasDerivAt (h : RootOrder F eta g k gamma a u zeta b beta) :
    HasDerivAt (fun v => C.Q (eta, v, k)) (-CycleNumerator.duration F a beta) g := by
  have hm : ContDiffAt ℝ ∞ (fun v : ℝ => (eta, v, k)) g := by fun_prop
  have hg : DifferentiableAt ℝ (fun v => C.gammaRoot (eta, v, k)) g :=
    (C.gamma_smooth.comp g hm).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (fun v => C.aRoot (eta, v, k)) g :=
    (C.a_smooth.comp g hm).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (fun v => C.betaRoot (eta, v, k)) g :=
    (C.beta_smooth.comp g hm).differentiableAt (by simp)
  have hd := ContactArea.coupling_gain_hasDerivAt (eta := eta) (g := g) (k := k) (gamma := fun v => C.gammaRoot (eta, v, k))
    (a := fun v => C.aRoot (eta, v, k)) (beta := fun v => C.betaRoot (eta, v, k))
    h.parameter (by rw [C.gamma_self]; exact h.gamma_pos)
    (by rw [C.a_self]; exact h.a_pos) (by rw [C.beta_self]; exact h.beta_pos) hg ha hb
    (by rw [C.a_self]; exact h.a_root) (by rw [C.beta_self]; exact h.beta_root)
    (by rw [C.gamma_self]; exact h.gamma_root)
  simpa only [Q, C.a_self, C.beta_self] using hd

/-- The auxiliary partial is the duration from gamma to beta. -/
theorem Q_aux_hasDerivAt (h : RootOrder F eta g k gamma a u zeta b beta) :
    HasDerivAt (fun v => C.Q (eta, g, v)) (CycleNumerator.duration F gamma beta) k := by
  have hm : ContDiffAt ℝ ∞ (fun v : ℝ => (eta, g, v)) k := by fun_prop
  have hg : DifferentiableAt ℝ (fun v => C.gammaRoot (eta, g, v)) k :=
    (C.gamma_smooth.comp k hm).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (fun v => C.aRoot (eta, g, v)) k :=
    (C.a_smooth.comp k hm).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (fun v => C.betaRoot (eta, g, v)) k :=
    (C.beta_smooth.comp k hm).differentiableAt (by simp)
  have hd := ContactArea.coupling_aux_hasDerivAt (eta := eta) (g := g) (k := k) (gamma := fun v => C.gammaRoot (eta, g, v))
    (a := fun v => C.aRoot (eta, g, v)) (beta := fun v => C.betaRoot (eta, g, v))
    h.parameter (by rw [C.gamma_self]; exact h.gamma_pos)
    (by rw [C.a_self]; exact h.a_pos) (by rw [C.beta_self]; exact h.beta_pos) hg ha hb
    (by rw [C.a_self]; exact h.a_root) (by rw [C.beta_self]; exact h.beta_root)
    (by rw [C.gamma_self]; exact h.gamma_root)
  simpa only [Q, C.gamma_self, C.beta_self] using hd

theorem Q_gain_deriv_neg (h : RootOrder F eta g k gamma a u zeta b beta) :
    deriv (fun v => C.Q (eta, v, k)) g < 0 := by
  rw [(C.Q_gain_hasDerivAt h).deriv]
  exact neg_neg_of_pos (CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta)

theorem Q_aux_deriv_pos (h : RootOrder F eta g k gamma a u zeta b beta) :
    0 < deriv (fun v => C.Q (eta, g, v)) k := by
  rw [(C.Q_aux_hasDerivAt h).deriv]
  exact CycleNumerator.duration_pos h.parameter h.gamma_pos h.gamma_lt_beta

/-- The positive auxiliary derivative in the manuscript's primitive notation. -/
theorem Q_aux_hasDerivAt_E (h : RootOrder F eta g k gamma a u zeta b beta) :
    HasDerivAt (fun v => C.Q (eta, g, v)) (ContactArea.E F beta - ContactArea.E F gamma) k := by
  rw [ContactArea.E_sub_eq_duration h.parameter h.gamma_pos h.beta_pos]
  exact C.Q_aux_hasDerivAt h

/-- The gain branch is constructed by the actual nonzero negative partial.
Both premium and auxiliary level may vary; no branch is assumed as input. -/
theorem exists_gain_implicit (h : RootOrder F eta g k gamma a u zeta b beta)
    {cost : ℝ} (hQ : coupling F eta g k gamma a beta = cost) :
    ∃ G : ℝ × ℝ → ℝ, G (eta, k) = g ∧ ContDiffAt ℝ ∞ G (eta, k) ∧
      ∀ᶠ p in 𝓝 (eta, k), C.Q (p.1, G p, p.2) = cost ∧
        RootOrder F p.1 (G p) p.2 (C.gammaRoot (p.1, G p, p.2))
          (C.aRoot (p.1, G p, p.2)) (C.uRoot (p.1, G p, p.2))
          (C.zetaRoot (p.1, G p, p.2)) (C.bRoot (p.1, G p, p.2))
          (C.betaRoot (p.1, G p, p.2)) := by
  have hc : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ => C.Q (z.1.1, z.2, z.1.2)) ((eta, k), g) :=
    (C.Q_contDiffAt h).comp ((eta, k), g)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  obtain ⟨G, hG, hGs, hGe⟩ := exists_scalar_implicit hc (C.Q_gain_hasDerivAt h)
    (neg_ne_zero.mpr (CycleNumerator.duration_pos h.parameter h.a_pos h.a_lt_beta).ne')
  refine ⟨G, hG, hGs, ?_⟩
  have hm : Tendsto (fun p : ℝ × ℝ => (p.1, G p, p.2)) (𝓝 (eta, k)) (𝓝 (eta, g, k)) := by
    have hh := (continuousAt_fst.prodMk (hGs.continuousAt.prodMk continuousAt_snd)).tendsto
    simpa only [hG] using hh
  filter_upwards [hGe, hm.eventually C.eventually_order] with p hp ho
  exact ⟨hp.trans (C.Q_self.trans hQ), ho⟩

/-- The auxiliary branch is constructed by the actual positive partial. -/
theorem exists_aux_implicit (h : RootOrder F eta g k gamma a u zeta b beta)
    {cost : ℝ} (hQ : coupling F eta g k gamma a beta = cost) :
    ∃ K : ℝ × ℝ → ℝ, K (eta, g) = k ∧ ContDiffAt ℝ ∞ K (eta, g) ∧
      ∀ᶠ p in 𝓝 (eta, g), C.Q (p.1, p.2, K p) = cost ∧
        RootOrder F p.1 p.2 (K p) (C.gammaRoot (p.1, p.2, K p))
          (C.aRoot (p.1, p.2, K p)) (C.uRoot (p.1, p.2, K p))
          (C.zetaRoot (p.1, p.2, K p)) (C.bRoot (p.1, p.2, K p))
          (C.betaRoot (p.1, p.2, K p)) := by
  have hc : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ => C.Q (z.1.1, z.1.2, z.2)) ((eta, g), k) :=
    (C.Q_contDiffAt h).comp ((eta, g), k)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  obtain ⟨K, hK, hKs, hKe⟩ := exists_scalar_implicit hc (C.Q_aux_hasDerivAt h)
    (CycleNumerator.duration_pos h.parameter h.gamma_pos h.gamma_lt_beta).ne'
  refine ⟨K, hK, hKs, ?_⟩
  have hm : Tendsto (fun p : ℝ × ℝ => (p.1, p.2, K p)) (𝓝 (eta, g)) (𝓝 (eta, g, k)) := by
    have hh := (continuousAt_fst.prodMk (continuousAt_snd.prodMk hKs.continuousAt)).tendsto
    simpa only [hK] using hh
  filter_upwards [hKe, hm.eventually C.eventually_order] with p hp ho
  exact ⟨hp.trans (C.Q_self.trans hQ), ho⟩

end Chart
end ItoPort.ContactRootChart
