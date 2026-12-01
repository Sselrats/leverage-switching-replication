import ItoPort.CanonicalLeastMiddle
import ItoPort.CanonicalContactRoots
import ItoPort.CanonicalEntranceCriterion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The actual canonical common-tangent height equation

The height is formed from the literal transformed CIR obstacle and actual
scale coordinates. Differentiation cancels the moving endpoint terms by the
two genuine contact-root equations. The canonical least envelope itself
satisfies the equation when its left contact is positive.
-/

noncomputable section
namespace ItoPort.CanonicalTangentEquation
open Switching Set Filter
open scoped Topology

/-- The scalar height difference of two candidate contacts with slope `-k`. -/
def height {F : ℝ} (hF : 1 < F) (eta cost r i j gamma beta k : ℝ) : ℝ :=
  CanonicalScaleShape.scaled hF eta cost r i j (ContactArea.E F beta) -
    CanonicalScaleShape.scaled hF eta cost r i j (ContactArea.E F gamma) +
    k * (ContactArea.E F beta - ContactArea.E F gamma)

private theorem tangent_chain_rule {v a b : ℝ → ℝ} {k da db : ℝ}
    (ha : HasDerivAt a da k) (hb : HasDerivAt b db k)
    (hva : HasDerivAt v (-k) (a k)) (hvb : HasDerivAt v (-k) (b k)) :
    HasDerivAt (fun s => v (b s) - v (a s) + s * (b s - a s)) (b k - a k) k := by
  convert! ((hvb.comp k hb).sub (hva.comp k ha)).add
    ((hasDerivAt_id k).mul (hb.sub ha)) using 1
  simp only [id_eq, Pi.sub_apply]
  ring

/-- Actual obstacle derivatives and root equations, rather than an assumed
height derivative, yield the endpoint-cancellation formula. -/
theorem height_hasDerivAt {F eta cost r i j z k dg db : ℝ} {gamma beta : ℝ → ℝ}
    (hF : 1 < F) (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : HasDerivAt gamma dg k) (hbeta : HasDerivAt beta db k)
    (hgp : 0 < gamma k) (hgz : gamma k < z) (hzb : z < beta k)
    (hgroot : CanonicalObstacleShape.increment F eta i j (gamma k) = k)
    (hbroot : PairArea.curve F eta r i (beta k) = PairPremiumRegularity.value F cost r j eta - k) :
    HasDerivAt (fun s => height hF eta cost r i j (gamma s) (beta s) s)
      (ContactArea.E F (beta k) - ContactArea.E F (gamma k)) k := by
  have hz := hgp.trans hgz
  have hbp := hz.trans hzb
  have ha := (ContactArea.E_hasDerivAt hF hgp).comp k hgamma
  have hb := (ContactArea.E_hasDerivAt hF hbp).comp k hbeta
  have hleft := CanonicalScaleShape.scaled_hasDerivAt_of_lt hF hG hz
    (CIRScaleCoordinate.E_strictMonoOn hF hgp hz hgz)
  have hright := CanonicalScaleShape.scaled_hasDerivAt_of_gt hF hG hz
    (CIRScaleCoordinate.E_strictMonoOn hF hz hbp hzb)
  simp only [CIRScaleCoordinate.inverse_E hF hgp, CanonicalObstacleShape.leftSlope, hgroot] at hleft
  have he : CanonicalObstacleShape.rightSlope F eta (PairPremiumRegularity.value F cost r j eta)
      r i (beta k) = -k := by
    rw [CanonicalObstacleShape.rightSlope, hbroot]
    ring
  simp only [CIRScaleCoordinate.inverse_E hF hbp, he] at hright
  exact tangent_chain_rule ha hb hleft hright

/-- Strict increase follows on any convex open search region on which the
actual root maps satisfy their differentiated root equations. -/
theorem height_strictMonoOn {F eta cost r i j z : ℝ} {gamma beta : ℝ → ℝ} {s : Set ℝ}
    (hF : 1 < F) (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hs : Convex ℝ s)
    (hgamma : ∀ k ∈ s, DifferentiableAt ℝ gamma k)
    (hbeta : ∀ k ∈ s, DifferentiableAt ℝ beta k)
    (hgp : ∀ k ∈ s, 0 < gamma k) (hgz : ∀ k ∈ s, gamma k < z)
    (hzb : ∀ k ∈ s, z < beta k)
    (hgroot : ∀ k ∈ s, CanonicalObstacleShape.increment F eta i j (gamma k) = k)
    (hbroot : ∀ k ∈ s, PairArea.curve F eta r i (beta k) = PairPremiumRegularity.value F cost r j eta - k) :
    StrictMonoOn (fun k => height hF eta cost r i j (gamma k) (beta k) k) s := by
  have hd (k : ℝ) (hk : k ∈ s) := height_hasDerivAt hF hG
    (hgamma k hk).hasDerivAt (hbeta k hk).hasDerivAt (hgp k hk) (hgz k hk) (hzb k hk)
    (hgroot k hk) (hbroot k hk)
  apply strictMonoOn_of_deriv_pos hs
  · exact fun k hk => (hd k hk).continuousAt.continuousWithinAt
  · intro k hk
    have hks := interior_subset hk
    rw [(hd k hks).deriv]
    exact sub_pos.mpr (CIRScaleCoordinate.E_strictMonoOn hF (hgp k hks)
      ((hgp k hks).trans ((hgz k hks).trans (hzb k hks))) ((hgz k hks).trans (hzb k hks)))

/-- The actual canonical envelope satisfies the common-tangent equation.
Its affine continuation formula is extended to the contacts by continuity. -/
theorem specification_height_zero {F eta cost r i j : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j) (hgamma : 0 < W.gamma) :
    height hF eta cost r i j W.gamma W.beta W.k = 0 := by
  let C := CanonicalMajorantExistence.majorant hF eta cost r i j
  let A := ContactArea.E F W.gamma
  let B := ContactArea.E F W.beta
  have hab : A < B := CIRScaleCoordinate.E_strictMonoOn hF hgamma W.beta_pos W.gamma_lt_beta
  have hCc : Continuous C := continuousOn_univ.mp (W.majorant_least.1.1.continuousOn isOpen_univ)
  have haff : EqOn C (fun y => W.D.slope * y + W.D.intercept) (Ioo A B) := by
    intro y hy
    have hx := CIRScaleCoordinate.inverse_pos hF y
    have hg : W.gamma < CIRScaleCoordinate.inverse hF y := by
      simpa only [A, CIRScaleCoordinate.inverse_E hF hgamma] using CIRScaleCoordinate.inverse_strictMono hF hy.1
    have hb : CIRScaleCoordinate.inverse hF y < W.beta := by
      simpa only [B, CIRScaleCoordinate.inverse_E hF W.beta_pos] using CIRScaleCoordinate.inverse_strictMono hF hy.2
    simpa only [CIRScaleCoordinate.E_inverse] using W.D.affine _ hx hg hb
  have hclosed : EqOn C (fun y => W.D.slope * y + W.D.intercept) (Icc A B) := by
    simpa only [closure_Ioo hab.ne] using haff.closure hCc (continuous_const.mul continuous_id |>.add continuous_const)
  have hcontact {x : ℝ} (hx : 0 < x) (hout : ¬(W.gamma < x ∧ x < W.beta)) :
      C (ContactArea.E F x) = CanonicalScaleShape.scaled hF eta cost r i j (ContactArea.E F x) := by
    have hn := mt (W.D.noncontact x hx).mp hout
    have hs : CanonicalScaleShape.scaled hF eta cost r i j (ContactArea.E F x) =
        CanonicalObstacleShape.transformed F eta cost r i j x := by
      simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx]
    exact le_antisymm (by rw [hs]; exact le_of_not_gt hn) (W.majorant_least.1.2 _)
  have hca := hcontact hgamma (by simp only [lt_self_iff_false, false_and, not_false_eq_true])
  have hcb := hcontact W.beta_pos (by simp only [lt_self_iff_false, and_false, not_false_eq_true])
  unfold height
  rw [← hca, ← hcb, hclosed ⟨hab.le, le_rfl⟩, hclosed ⟨le_rfl, hab.le⟩, W.k_eq_neg_slope]
  ring

/-- For positive endpoints, the scaled-obstacle definition is literally the
unscaled transformed obstacle evaluated at the two states. -/
theorem height_eq_transformed {F : ℝ} (hF : 1 < F) (eta cost r i j k : ℝ)
    {gamma beta : ℝ} (hgamma : 0 < gamma) (hbeta : 0 < beta) :
    height hF eta cost r i j gamma beta k =
      CanonicalObstacleShape.transformed F eta cost r i j beta -
        CanonicalObstacleShape.transformed F eta cost r i j gamma +
        k * (ContactArea.E F beta - ContactArea.E F gamma) := by
  simp only [height, CanonicalScaleShape.scaled,
    CIRScaleCoordinate.inverse_E hF hgamma, CIRScaleCoordinate.inverse_E hF hbeta]

section ActualRoots
variable {F eta cost r i j z : ℝ}
variable (P : CanonicalContactRoots.Parameters F eta (PairPremiumRegularity.value F cost r j eta) r i j z)

/-- The actual scalar search function uses the uniquely constructed contact
roots, not caller-supplied root maps. -/
def equation (k : ℝ) : ℝ := height P.parameter eta cost r i j
  (CanonicalContactRoots.gamma P k) (CanonicalContactRoots.beta P k) k

/-- The derivative of the actual search function on its complete open
search interval is the positive scale distance between the contacts. -/
theorem equation_hasDerivAt (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    {k : ℝ} (hk : k ∈ CanonicalContactRoots.domain F eta
      (PairPremiumRegularity.value F cost r j eta) r i j z) :
    HasDerivAt (equation P)
      (ContactArea.E F (CanonicalContactRoots.beta P k) -
        ContactArea.E F (CanonicalContactRoots.gamma P k)) k := by
  obtain ⟨hgp, hgl, hge⟩ := CanonicalContactRoots.gamma_spec P hk
  obtain ⟨hbr, hbe⟩ := CanonicalContactRoots.beta_spec P hk
  exact height_hasDerivAt P.parameter hG
    (CanonicalContactRoots.gamma_hasDerivAt P hk) (CanonicalContactRoots.beta_hasDerivAt P hk)
    hgp (hgl.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hbr) hge hbe

theorem equation_deriv_pos (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    {k : ℝ} (hk : k ∈ CanonicalContactRoots.domain F eta
      (PairPremiumRegularity.value F cost r j eta) r i j z) :
    0 < deriv (equation P) k := by
  rw [(equation_hasDerivAt P hG hk).deriv]
  have hg := (CanonicalContactRoots.gamma_spec P hk).1
  have hgb := CanonicalContactRoots.gamma_lt_beta P hk
  exact sub_pos.mpr (CIRScaleCoordinate.E_strictMonoOn P.parameter hg (hg.trans hgb) hgb)

theorem equation_strictMono (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) :
    StrictMonoOn (equation P) (CanonicalContactRoots.domain F eta
      (PairPremiumRegularity.value F cost r j eta) r i j z) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun k hk => (equation_hasDerivAt P hG hk).continuousAt.continuousWithinAt
  · intro k hk
    exact equation_deriv_pos P hG (interior_subset hk)

theorem equation_zero_unique (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    {k l : ℝ}
    (hk : k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hl : l ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hkzero : equation P k = 0) (hlzero : equation P l = 0) : k = l :=
  (equation_strictMono P hG).injOn hk hl (hkzero.trans hlzero.symm)
end ActualRoots

section CanonicalRoot
variable {F eta cost r i j : ℝ} {hF : 1 < F}
variable (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
variable (P : CanonicalContactRoots.Parameters F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie)

include P in
/-- The actual positive canonical contacts place its harmonic parameter
strictly inside the full scalar search interval. -/
theorem specification_mem_domain (hgamma : 0 < W.gamma) :
    W.k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie :=
  CanonicalContactRoots.mem_domain_of_roots P hgamma W.gamma_lt W.beta_gt
    (W.left_equation hgamma).symm W.right_equation

theorem specification_gamma (hgamma : 0 < W.gamma) :
    CanonicalContactRoots.gamma P W.k = W.gamma :=
  CanonicalContactRoots.gamma_unique P (specification_mem_domain W P hgamma)
    hgamma W.gamma_lt (W.left_equation hgamma).symm

theorem specification_beta (hgamma : 0 < W.gamma) :
    CanonicalContactRoots.beta P W.k = W.beta :=
  CanonicalContactRoots.beta_unique P (specification_mem_domain W P hgamma)
    W.beta_gt W.right_equation

theorem specification_equation_zero (hgamma : 0 < W.gamma) : equation P W.k = 0 := by
  rw [equation, specification_gamma W P hgamma, specification_beta W P hgamma]
  exact specification_height_zero W hgamma

/-- The actual least-majorant witness supplies existence as well as
uniqueness: its `k` is the unique zero on the entire open search interval. -/
theorem specification_unique_zero (hgamma : 0 < W.gamma) :
    W.k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie ∧
      equation P W.k = 0 ∧
      ∀ k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie,
        equation P k = 0 ↔ k = W.k := by
  have hk := specification_mem_domain W P hgamma
  have hz := specification_equation_zero W P hgamma
  refine ⟨hk, hz, fun k hkin => ⟨fun hzero => equation_zero_unique P W.geometry hkin hk hzero hz, ?_⟩⟩
  rintro rfl
  exact hz
end CanonicalRoot

/-- Primitive model conditions supply the search parameters for the actual
canonical witness. The only branch condition is its positive left contact. -/
theorem actual_unique_zero {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j) (hgamma : 0 < W.gamma) :
    let P := CanonicalContactRoots.parameters_of_geometry hF hc hr hri hij hactive W.geometry
    W.k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie ∧
      equation P W.k = 0 ∧
      ∀ k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie,
        equation P k = 0 ↔ k = W.k :=
  specification_unique_zero W _ hgamma

/-- The actual entrance height test includes equality and requires an
actual right-branch root at the fixed outer-pair gain. -/
def heightTest {F eta cost r i j : ℝ} {hF : 1 < F}
    (W : CanonicalLeastMiddle.Specification hF eta cost r i j) : Prop :=
  ∃ beta0 : ℝ, max W.tie (PairArea.peak eta r i) < beta0 ∧
    PairArea.curve F eta r i beta0 = PairPremiumRegularity.value F cost r j eta ∧
    CanonicalEntranceCriterion.obstacleEntrance F eta cost r i j ≤
      CanonicalObstacleShape.transformed F eta cost r i j beta0

/-- The complete scalar characterization follows from primitive model
conditions. The passing branch is the literal horizontal least majorant;
the failing branch has the unique zero of the actual height function on
its entire open search interval. This is an exact mathematical
characterization, not a claim about floating-point root-finding software. -/
theorem exists_search_characterization {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ W : CanonicalLeastMiddle.Specification hF eta cost r i j,
      let P := CanonicalContactRoots.parameters_of_geometry hF hc hr hri hij hactive W.geometry
      (heightTest W ∧ W.gamma = 0 ∧ W.k = 0 ∧
        PairArea.curve F eta r i W.beta = PairPremiumRegularity.value F cost r j eta ∧
        CanonicalEntranceCriterion.obstacleEntrance F eta cost r i j ≤
          CanonicalObstacleShape.transformed F eta cost r i j W.beta ∧
        CanonicalMajorantExistence.majorant hF eta cost r i j =
          CanonicalEntranceCriterion.horizontalMajorant (CanonicalScaleShape.scaled hF eta cost r i j)
            (ContactArea.E F W.beta) ∧
        (∀ beta0 : ℝ, max W.tie (PairArea.peak eta r i) < beta0 →
          PairArea.curve F eta r i beta0 = PairPremiumRegularity.value F cost r j eta → beta0 = W.beta)) ∨
      (¬heightTest W ∧ 0 < W.gamma ∧ 0 < W.k ∧
        W.k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie ∧
        equation P W.k = 0 ∧
        (∀ k ∈ CanonicalContactRoots.domain F eta (PairPremiumRegularity.value F cost r j eta) r i j W.tie,
          equation P k = 0 ↔ k = W.k) ∧
        CanonicalContactRoots.gamma P W.k = W.gamma ∧ CanonicalContactRoots.beta P W.k = W.beta) := by
  obtain ⟨W⟩ := CanonicalLeastMiddle.exists_specification hF hc hr hri hij hactive hgap
  refine ⟨W, ?_⟩
  let P := CanonicalContactRoots.parameters_of_geometry hF hc hr hri hij hactive W.geometry
  have htest : W.gamma = 0 ↔ heightTest W :=
    CanonicalEntranceCriterion.gamma_zero_iff_height_test W hc hr hri hij hactive hgap
  by_cases ht : heightTest W
  · have hg := htest.mpr ht
    have hk := W.entrance_equation hg
    left
    refine ⟨ht, hg, hk, ?_, ?_, ?_, ?_⟩
    · simpa only [CanonicalLeastMiddle.Specification.beta, hk, sub_zero] using W.right_equation
    · exact CanonicalEntranceCriterion.height_test_of_gamma_zero W hc hr hri hij hactive hgap hg
    · exact CanonicalEntranceCriterion.majorant_eq_horizontal_of_gamma_zero W hc hr hri hij hactive hgap hg
    · intro beta0 hR hroot
      exact CanonicalEntranceCriterion.right_root_eq_beta_of_gamma_zero W hr hri hactive hg hR hroot
  · have hg : 0 < W.gamma := lt_of_le_of_ne W.gamma_nonneg (Ne.symm (mt htest.mp ht))
    obtain ⟨hkin, hzero, hunique⟩ := specification_unique_zero W P hg
    right
    exact ⟨ht, hg, W.k_pos_of_gamma_pos hg, hkin, hzero, hunique,
      specification_gamma W P hg, specification_beta W P hg⟩

end ItoPort.CanonicalTangentEquation
