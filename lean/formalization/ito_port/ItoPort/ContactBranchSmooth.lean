import ItoPort.ContactBranches

/-!
# Common-neighborhood smoothness from the actual contact equations

Finite-order regularity first supplies one neighborhood of continuity.
At each point of that neighborhood, the actual simple-root equations and
local uniqueness identify the existing roots with a newly constructed smooth
implicit root. No common-neighborhood smoothness is an input.
-/

noncomputable section
namespace ItoPort.ContactBranchSmooth
open Switching CompatibleAreas ContactRootChart ContactBranches Set Filter
open scoped Topology ContDiff

private theorem existing_pair_root_smooth {F i j : ℝ} {p : Parameters}
    {r level : Parameters → ℝ} (hF : 1 < F) (hx : 0 < r p)
    (hs : PairPremiumDerivative.stateSlope F p.1 i j (r p) ≠ 0)
    (hr : ContinuousAt r p) (hl : ContDiffAt ℝ ∞ level p)
    (he : ∀ᶠ z in 𝓝 p, PairArea.curve F z.1 i j (r z) = level z) :
    ContDiffAt ℝ ∞ r p := by
  have he0 := he.self_of_nhds
  have hm : ContDiffAt ℝ ∞ (fun z : Parameters => (z.1, level z)) p :=
    contDiffAt_fst.prodMk hl
  have hgraph : ContinuousAt (fun z : Parameters => ((z.1, level z), r z)) p :=
    hm.continuousAt.prodMk hr
  have hu := hgraph.tendsto.eventually (PairRootChart.eventually_root_unique hF hx hs he0)
  apply ((PairRootChart.root_contDiffAt hF hx hs).comp p hm).congr_of_eventuallyEq
  filter_upwards [he, hu] with z hz hzu
  exact (hzu.mp hz).symm

variable {F eta g k gamma a u zeta b beta : ℝ}

/-- One open neighborhood supports actual root order and all six smooth
roots. The proof bootstraps at each point, rather than intersecting infinitely
many finite-order neighborhoods. -/
theorem chart_smooth_neighborhood
    (C : Chart F eta g k gamma a u zeta b beta) :
    ∃ U : Set Parameters, IsOpen U ∧ (eta, g, k) ∈ U ∧
      ∀ p ∈ U, RootOrder F p.1 p.2.1 p.2.2 (C.gammaRoot p) (C.aRoot p)
        (C.uRoot p) (C.zetaRoot p) (C.bRoot p) (C.betaRoot p) ∧
        ContDiffAt ℝ ∞ C.gammaRoot p ∧ ContDiffAt ℝ ∞ C.aRoot p ∧
        ContDiffAt ℝ ∞ C.uRoot p ∧ ContDiffAt ℝ ∞ C.zetaRoot p ∧
        ContDiffAt ℝ ∞ C.bRoot p ∧ ContDiffAt ℝ ∞ C.betaRoot p := by
  have hcont {r : Parameters → ℝ} (hr : ContDiffAt ℝ ∞ r (eta, g, k)) :
      ∀ᶠ p in 𝓝 (eta, g, k), ContinuousAt r p :=
    ((hr.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)).mono
      (fun _ hp => hp.continuousAt)
  have he := C.eventually_order.and ((hcont C.gamma_smooth).and ((hcont C.a_smooth).and
    ((hcont C.u_smooth).and ((hcont C.zeta_smooth).and ((hcont C.b_smooth).and (hcont C.beta_smooth))))))
  obtain ⟨U, hUs, hUo, hU0⟩ := mem_nhds_iff.mp he
  refine ⟨U, hUo, hU0, ?_⟩
  intro p hp
  obtain ⟨ho, hγ, ha, hu, hζ, hb, hβ⟩ := hUs hp
  have heq : ∀ᶠ z in 𝓝 p, RootOrder F z.1 z.2.1 z.2.2
      (C.gammaRoot z) (C.aRoot z) (C.uRoot z) (C.zetaRoot z) (C.bRoot z) (C.betaRoot z) :=
    by
      filter_upwards [hUo.mem_nhds hp] with z hz
      exact (hUs hz).1
  have hs := simpleRoots_of_rootOrder ho
  have hmid : ContDiffAt ℝ ∞ (fun z : Parameters => PairCost.meanReward z.1 2 + z.2.2) p := by
    unfold PairCost.meanReward
    fun_prop
  have hγeq : ∀ᶠ z in 𝓝 p, PairArea.curve F z.1 2 3 (C.gammaRoot z) =
      PairCost.meanReward z.1 2 + z.2.2 := by
    filter_upwards [heq] with z hz
    have hh := hz.gamma_root
    unfold middleIncrement at hh
    linarith
  have hζeq : ∀ᶠ z in 𝓝 p, PairArea.curve F z.1 2 3 (C.zetaRoot z) =
      PairCost.meanReward z.1 2 + z.2.2 := by
    filter_upwards [heq] with z hz
    have hh := hz.zeta_root
    unfold middleIncrement at hh
    linarith
  exact ⟨ho,
    existing_pair_root_smooth ho.parameter ho.gamma_pos hs.gamma_simple hγ hmid hγeq,
    existing_pair_root_smooth ho.parameter ho.a_pos hs.a_simple ha contDiffAt_snd.fst
      (heq.mono fun _ hz => hz.a_root),
    existing_pair_root_smooth ho.parameter ho.u_pos hs.u_simple hu
      (contDiffAt_snd.fst.sub contDiffAt_snd.snd) (heq.mono fun _ hz => hz.u_root),
    existing_pair_root_smooth ho.parameter ho.zeta_pos hs.zeta_simple hζ hmid hζeq,
    existing_pair_root_smooth ho.parameter ho.b_pos hs.b_simple hb contDiffAt_snd.fst
      (heq.mono fun _ hz => hz.b_root),
    existing_pair_root_smooth ho.parameter ho.beta_pos hs.beta_simple hβ
      (contDiffAt_snd.fst.sub contDiffAt_snd.snd) (heq.mono fun _ hz => hz.beta_root)⟩

/-- Existing continuous solutions of a scalar implicit equation inherit its
smoothness from local uniqueness. -/
private theorem existing_implicit_smooth {f : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {e d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (e, r e))
    (hd : HasDerivAt (fun v => f (e, v)) d (r e)) (hne : d ≠ 0)
    (hr : ContinuousAt r e)
    (he : ∀ᶠ v in 𝓝 e, f (v, r v) = f (e, r e)) :
    ContDiffAt ℝ ∞ r e := by
  have heder := ((hf.differentiableAt (by simp)).hasFDerivAt.comp (r e)
    (hasFDerivAt_prodMk_right e (r e))).unique hd.hasFDerivAt
  have hp : fderiv ℝ f (e, r e) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      d • ContinuousLinearMap.id ℝ ℝ := by
    calc
      _ = (1 : ℝ →L[ℝ] ℝ).smulRight d := heder
      _ = _ := by ext; simp [mul_comm]
  have hi : (fderiv ℝ f (e, r e) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hp]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext; simp [hne]
    · ext; simp [hne]
  have hu := (continuousAt_id.prodMk hr).tendsto.eventually
    (hf.eventually_apply_eq_iff_implicitFunction (by simp) hi)
  apply (hf.contDiffAt_implicitFunction (by simp) hi).congr_of_eventuallyEq
  filter_upwards [he, hu] with v hv hvu
  exact (hvu.mp hv).symm

private def recenter (C : Chart F eta g k gamma a u zeta b beta) {p : Parameters}
    (hs : ContDiffAt ℝ ∞ C.gammaRoot p ∧ ContDiffAt ℝ ∞ C.aRoot p ∧
      ContDiffAt ℝ ∞ C.uRoot p ∧ ContDiffAt ℝ ∞ C.zetaRoot p ∧
      ContDiffAt ℝ ∞ C.bRoot p ∧ ContDiffAt ℝ ∞ C.betaRoot p)
    (he : ∀ᶠ z in 𝓝 p, RootOrder F z.1 z.2.1 z.2.2 (C.gammaRoot z) (C.aRoot z)
      (C.uRoot z) (C.zetaRoot z) (C.bRoot z) (C.betaRoot z)) :
    Chart F p.1 p.2.1 p.2.2 (C.gammaRoot p) (C.aRoot p) (C.uRoot p)
      (C.zetaRoot p) (C.bRoot p) (C.betaRoot p) :=
  ⟨C.gammaRoot, C.aRoot, C.uRoot, C.zetaRoot, C.bRoot, C.betaRoot,
    rfl, rfl, rfl, rfl, rfl, rfl, hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, he⟩

/-- The existing actual contact branches are smooth on one common open
neighborhood. Smoothness is derived pointwise from the actual equations and
the nonzero gain/auxiliary partials, not assumed for the branches. -/
theorem branches_contDiffOn {cost : ℝ}
    (B : ContactBranches.Branches F cost eta gamma a u zeta b beta)
    (hF : 1 < F) (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) :
    ∃ V : Set ℝ, IsOpen V ∧ eta ∈ V ∧
      ContDiffOn ℝ ∞ B.gain V ∧ ContDiffOn ℝ ∞ B.aux V := by
  obtain ⟨U, hUo, hU0, hUs⟩ := chart_smooth_neighborhood B.chart
  have hGmap : ContinuousAt (fun e => (e, B.gain e, auxLevel F cost e)) eta :=
    continuousAt_id.prodMk (B.gain_smooth.continuousAt.prodMk
      (auxLevel_contDiffAt hF hc h23).continuousAt)
  have hKmap : ContinuousAt (fun e => (e, outerGain F cost e, B.aux e)) eta :=
    continuousAt_id.prodMk ((outerGain_contDiffAt hF hc h13).continuousAt.prodMk
      B.aux_smooth.continuousAt)
  have hGU : ∀ᶠ e in 𝓝 eta, (e, B.gain e, auxLevel F cost e) ∈ U :=
    hGmap.eventually (hUo.mem_nhds (by simpa only [B.gain_self] using hU0))
  have hKU : ∀ᶠ e in 𝓝 eta, (e, outerGain F cost e, B.aux e) ∈ U :=
    hKmap.eventually (hUo.mem_nhds (by simpa only [B.aux_self] using hU0))
  have hcont {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r eta) :
      ∀ᶠ e in 𝓝 eta, ContinuousAt r e :=
    ((hr.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)).mono
      (fun _ hp => hp.continuousAt)
  let P := fun e => (e, B.gain e, auxLevel F cost e) ∈ U ∧
    (e, outerGain F cost e, B.aux e) ∈ U ∧
    PairPremiumRegularity.Active F cost 1 3 e ∧ PairPremiumRegularity.Active F cost 2 3 e ∧
    ContinuousAt B.gain e ∧ ContinuousAt B.aux e ∧
    B.chart.Q (e, B.gain e, auxLevel F cost e) = cost ∧
    B.chart.Q (e, outerGain F cost e, B.aux e) = cost
  have hP : ∀ᶠ e in 𝓝 eta, P e := by
    filter_upwards [hGU, hKU, PairPremiumRegularity.active_eventually hF hc.le h13,
      PairPremiumRegularity.active_eventually hF hc.le h23, hcont B.gain_smooth,
      hcont B.aux_smooth, B.gain_spec, B.aux_spec] with e hgu hku h13 h23 hgc hkc hg hk
    exact ⟨hgu, hku, h13, h23, hgc, hkc, hg.1, hk.1⟩
  obtain ⟨V, hVs, hVo, hV0⟩ := mem_nhds_iff.mp hP
  have hrecenter (p : Parameters) (hp : p ∈ U) :
      ∀ᶠ z in 𝓝 p, RootOrder F z.1 z.2.1 z.2.2 (B.chart.gammaRoot z) (B.chart.aRoot z)
        (B.chart.uRoot z) (B.chart.zetaRoot z) (B.chart.bRoot z) (B.chart.betaRoot z) := by
    filter_upwards [hUo.mem_nhds hp] with z hz
    exact (hUs z hz).1
  refine ⟨V, hVo, hV0, ?_, ?_⟩
  · intro e he
    obtain ⟨hgu, _, _, h23, hgc, _, hge, _⟩ := hVs he
    let p : Parameters := (e, B.gain e, auxLevel F cost e)
    let C := recenter B.chart (hUs p hgu).2 (hrecenter p hgu)
    have ho := (hUs p hgu).1
    have hCQ : ContDiffAt ℝ ∞ B.chart.Q p := C.Q_contDiffAt ho
    have haux : ContDiffAt ℝ ∞ (auxLevel F cost) e := auxLevel_contDiffAt hF hc h23
    have hfun : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B.chart.Q (z.1, z.2, auxLevel F cost z.1))
        (e, B.gain e) :=
      hCQ.comp (e, B.gain e)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (haux.comp (e, B.gain e) contDiffAt_fst)))
    apply (existing_implicit_smooth hfun (C.Q_gain_hasDerivAt ho)
      (neg_ne_zero.mpr (CycleNumerator.duration_pos ho.parameter ho.a_pos ho.a_lt_beta).ne') hgc ?_).contDiffWithinAt
    filter_upwards [hVo.mem_nhds he] with v hv
    exact (hVs hv).2.2.2.2.2.2.1.trans hge.symm
  · intro e he
    obtain ⟨_, hku, h13, _, _, hkc, _, hke⟩ := hVs he
    let p : Parameters := (e, outerGain F cost e, B.aux e)
    let C := recenter B.chart (hUs p hku).2 (hrecenter p hku)
    have ho := (hUs p hku).1
    have hCQ : ContDiffAt ℝ ∞ B.chart.Q p := C.Q_contDiffAt ho
    have houter : ContDiffAt ℝ ∞ (outerGain F cost) e := outerGain_contDiffAt hF hc h13
    have hfun : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B.chart.Q (z.1, outerGain F cost z.1, z.2))
        (e, B.aux e) :=
      hCQ.comp (e, B.aux e)
        (contDiffAt_fst.prodMk ((houter.comp (e, B.aux e) contDiffAt_fst).prodMk contDiffAt_snd))
    apply (existing_implicit_smooth hfun (C.Q_aux_hasDerivAt ho)
      (CycleNumerator.duration_pos ho.parameter ho.gamma_pos ho.gamma_lt_beta).ne' hkc ?_).contDiffWithinAt
    filter_upwards [hVo.mem_nhds he] with v hv
    exact (hVs hv).2.2.2.2.2.2.2.trans hke.symm

/-- The actual contact hypotheses construct branches smooth on a common
open neighborhood, with no supplied branch or smoothness premise. -/
theorem exists_smooth_branches {cost : ℝ}
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost) :
    ∃ B : ContactBranches.Branches F cost eta gamma a u zeta b beta,
      ∃ V : Set ℝ, IsOpen V ∧ eta ∈ V ∧
        ContDiffOn ℝ ∞ B.gain V ∧ ContDiffOn ℝ ∞ B.aux V := by
  obtain ⟨B⟩ := ContactBranches.exists_branches h hc h13 h23 hQ
  exact ⟨B, branches_contDiffOn B h.parameter hc h13 h23⟩

end ItoPort.ContactBranchSmooth
