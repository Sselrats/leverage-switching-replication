import ItoPort.CanonicalFixedGainShooting
import ItoPort.CanonicalFiniteImprovement
import ItoPort.ShiftedCompatibleUpper

/-!
# Identifying the fixed-gain shooting primitive with the canonical middle

The shooting contacts and harmonic constant are first identified with the
actual least-majorant specification. Endpoint normalization then identifies
the whole middle function on the positive state space, including both
contact tails. Its two actual obstacle excesses consequently have the
literal area extrema used by the numerical canonical table.
-/
noncomputable section
namespace ItoPort.CanonicalFixedGainMiddle
open Switching CompatibleAreas Set Filter MeasureTheory
open CanonicalFixedGainShooting
open scoped Topology NNReal

theorem compatible_middle_increment {F eta g k gamma a u zeta b beta x : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) (hx : x ∈ Icc gamma beta) :
    CompatibleBias.middle F eta g k gamma a beta x -
      CompatibleBias.middle F eta g k gamma a beta beta =
    CanonicalObstacleShape.particular F eta g 2 x -
      CanonicalObstacleShape.particular F eta g 2 beta -
        k * (ContactArea.E F x - ContactArea.E F beta) := by
  let f := fun y => CompatibleBias.middle F eta g k gamma a beta y -
    CanonicalObstacleShape.particular F eta g 2 y + k * ContactArea.E F y
  have hd (y : ℝ) (hy : y ∈ Icc gamma beta) : HasDerivAt f 0 y := by
    have hyp := h.gamma_pos.trans_le hy.1
    have ht := CIRRatio.gamma_cumulative_div_flux h.parameter hyp
    change GreenPoisson.cumulative F y / GreenPoisson.flux F y = ThetaKernel.theta F y at ht
    convert! (((CompatibleBias.middle_C1 h).differentiable one_ne_zero y).hasDerivAt.sub
      (CanonicalObstacleShape.particular_hasDerivAt h.parameter hyp eta g 2)).add
      ((ContactArea.E_hasDerivAt h.parameter hyp).const_mul k) using 1
    rw [CompatibleBiasStrip.middle_deriv_closed h hy, CompatibleBias.middleSlope,
      ActivePairBias.entranceSlope, ← ht]
    simp only [div_eq_mul_inv]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hd y (by
      rw [uIcc_of_le hx.2] at hy
      exact ⟨hx.1.trans hy.1, hy.2⟩))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x beta)
  rw [intervalIntegral.integral_zero] at hi
  dsimp only [f] at hi
  linarith

variable {F eta cost k : ℝ} {hF : 1 < F}

/-- The actual least middle has exactly the shooting primitive's additive
normalization, rather than only the same differential equation. -/
theorem middle_eq
    (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3)
    (hc : 0 < cost) (hactive : PairPremiumRegularity.Active F cost 1 3 eta)
    (h : Ordered F eta cost k) (hQ : Q F eta cost k = cost)
    (h12 : area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) ≤ 2 * cost) :
    EqOn (CanonicalMiddleRegularity.middle hF eta cost 1 2 3)
      (fun x => CompatibleBias.middle F eta (gain F eta cost) k
        (gamma F eta cost k) (a F eta cost) (beta F eta cost k) x - cost) (Ioi 0) := by
  obtain ⟨_, hk, hg, hb⟩ := identifies_canonical W hc hactive h hQ h12
  have hQc : coupling F eta (gain F eta cost) k
      (gamma F eta cost k) (a F eta cost) (beta F eta cost k) = cost := hQ
  have hlower (x : ℝ) : CanonicalObstacleShape.lower F eta cost 1 3 x =
      CompatibleBias.lower F eta (gain F eta cost) k (gamma F eta cost k)
        (a F eta cost) (beta F eta cost k) x := by
    unfold CanonicalObstacleShape.lower CompatibleBias.lower
    rw [hQc]
    rfl
  have hupper (x : ℝ) : CanonicalObstacleShape.upper F eta cost 1 3 x =
      CompatibleBias.upper F eta (gain F eta cost) (b F eta cost) x := rfl
  have hmatch : CanonicalMiddleRegularity.middle hF eta cost 1 2 3 (beta F eta cost k) =
      CompatibleBias.middle F eta (gain F eta cost) k (gamma F eta cost k)
        (a F eta cost) (beta F eta cost k) (beta F eta cost k) - cost := by
    rw [W.right_contact _ h.beta_pos hb.ge, CompatibleBias.middle_beta, hlower]
  intro x hx
  by_cases hxl : x ≤ gamma F eta cost k
  · rw [W.left_contact x hx (hxl.trans hg.le), hupper]
    have hd := CompatibleBiasStrip.d3_left_constant h hxl
    rw [CompatibleBiasStrip.d3_gamma h] at hd
    unfold CompatibleBiasStrip.d3 at hd
    linarith
  by_cases hrx : beta F eta cost k ≤ x
  · rw [W.right_contact x hx (hb.ge.trans hrx), hlower]
    have hd := CompatibleBiasStrip.d1_right_constant h hrx
    rw [CompatibleBiasStrip.d1_beta] at hd
    unfold CompatibleBiasStrip.d1 at hd
    linarith
  have hxg := (lt_of_not_ge hxl).le
  have hxb := (lt_of_not_ge hrx).le
  have hC : Continuous (CanonicalMajorantExistence.majorant hF eta cost 1 2 3) :=
    continuousOn_univ.mp (W.majorant_least.1.1.continuousOn isOpen_univ)
  have hs : W.D.slope = -k := by linarith [W.k_eq_neg_slope]
  have haffx := CanonicalEntranceCriterion.affine_closed W.D hF hC
    (show x ∈ Ioi 0 ∩ Icc W.D.gamma W.D.beta from ⟨hx, hg.ge.trans hxg, hxb.trans hb.le⟩)
  have haffb := CanonicalEntranceCriterion.affine_closed W.D hF hC
    (show beta F eta cost k ∈ Ioi 0 ∩ Icc W.D.gamma W.D.beta from
      ⟨h.beta_pos, hg.ge.trans h.gamma_lt_beta.le, hb.le⟩)
  dsimp only at haffx haffb
  have hdiff : CanonicalMiddleRegularity.middle hF eta cost 1 2 3 x -
      CanonicalMiddleRegularity.middle hF eta cost 1 2 3 (beta F eta cost k) =
      CanonicalObstacleShape.particular F eta (gain F eta cost) 2 x -
        CanonicalObstacleShape.particular F eta (gain F eta cost) 2 (beta F eta cost k) -
          k * (ContactArea.E F x - ContactArea.E F (beta F eta cost k)) := by
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost 1 2 3 hx,
      CanonicalMiddleRegularity.middle_positive hF eta cost 1 2 3 h.beta_pos]
    unfold CanonicalMiddleRegularity.lift
    rw [haffx, haffb, hs]
    dsimp only [gain]
    ring
  have hcand := compatible_middle_increment h ⟨hxg, hxb⟩
  linarith

def lowerExcess (hF : 1 < F) (eta cost x : ℝ) : ℝ :=
  CanonicalMiddleRegularity.middle hF eta cost 1 2 3 x -
    CanonicalObstacleShape.lower F eta cost 1 3 x - cost
def upperExcess (hF : 1 < F) (eta cost x : ℝ) : ℝ :=
  CanonicalMiddleRegularity.middle hF eta cost 1 2 3 x -
    CanonicalObstacleShape.upper F eta cost 1 3 x - cost

section Excess
variable (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3)
  (hc : 0 < cost) (hactive : PairPremiumRegularity.Active F cost 1 3 eta)
  (h : Ordered F eta cost k) (hQ : Q F eta cost k = cost)
  (h12 : area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) ≤ 2 * cost)

include W hc hactive h hQ h12

theorem lowerExcess_eq {x : ℝ} (hx : 0 < x) :
    lowerExcess hF eta cost x =
      CompatibleBiasStrip.d1 F eta (gain F eta cost) k (gamma F eta cost k)
        (a F eta cost) (beta F eta cost k) x - 2 * cost := by
  unfold lowerExcess
  rw [middle_eq W hc hactive h hQ h12 hx]
  have hQc : coupling F eta (gain F eta cost) k
      (gamma F eta cost k) (a F eta cost) (beta F eta cost k) = cost := hQ
  unfold CompatibleBiasStrip.d1 CompatibleBias.lower CanonicalObstacleShape.lower
  rw [hQc]
  dsimp only [gain, a]
  ring

theorem upperExcess_eq {x : ℝ} (hx : 0 < x) :
    upperExcess hF eta cost x =
      CompatibleBiasStrip.d3 F eta (gain F eta cost) k (gamma F eta cost k)
        (a F eta cost) (b F eta cost) (beta F eta cost k) x - 2 * cost := by
  unfold upperExcess
  rw [middle_eq W hc hactive h hQ h12 hx]
  unfold CompatibleBiasStrip.d3 CanonicalObstacleShape.upper CompatibleBias.upper
  dsimp only [gain, b]
  ring

theorem lowerExcess_at_u : lowerExcess hF eta cost (u F eta cost k) =
    area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) - 2 * cost := by
  rw [lowerExcess_eq W hc hactive h hQ h12 h.u_pos, CompatibleBiasStrip.d1_at_u h]

theorem upperExcess_at_zeta : upperExcess hF eta cost (zeta F eta cost k) =
    area23 F eta k (gamma F eta cost k) (zeta F eta cost k) - 2 * cost := by
  rw [upperExcess_eq W hc hactive h hQ h12 h.zeta_pos, CompatibleBiasStrip.d3_at_zeta h]

omit W hQ h12 in
theorem outer_area_eq : area13 F eta (gain F eta cost) (a F eta cost) (b F eta cost) = 2 * cost := by
  have hs := PairPremiumRegularity.roots_spec h.parameter hc (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 3) hactive
  have he := hs.2.2.2.2.2
  change PairArea.area F eta 1 3 (gain F eta cost) = 2 * cost at he
  rw [PairArea.area_eq_bandArea_of_roots h.parameter h.premium (by norm_num) (by norm_num)
    h.a_pos (CompatibleBiasStrip.outer_peaks h).1 (CompatibleBiasStrip.outer_peaks h).2
    h.a_root h.b_root] at he
  exact he

/-- Both maxima are taken on the genuine positive state space and attained. -/
theorem lowerExcess_isGreatest : IsGreatest (lowerExcess hF eta cost '' Ioi 0)
    (area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) - 2 * cost) := by
  refine ⟨⟨u F eta cost k, h.u_pos, lowerExcess_at_u W hc hactive h hQ h12⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [lowerExcess_eq W hc hactive h hQ h12 hx]
  have hr := ShiftedCompatibleUpper.d1_range_of_coupling_nonneg h
    (show 0 ≤ coupling F eta (gain F eta cost) k (gamma F eta cost k)
      (a F eta cost) (beta F eta cost k) from (show 0 ≤ Q F eta cost k by rw [hQ]; exact hc.le)) x
  linarith [hr.2]

theorem upperExcess_isGreatest : IsGreatest (upperExcess hF eta cost '' Ioi 0)
    (area23 F eta k (gamma F eta cost k) (zeta F eta cost k) - 2 * cost) := by
  refine ⟨⟨zeta F eta cost k, h.zeta_pos, upperExcess_at_zeta W hc hactive h hQ h12⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [upperExcess_eq W hc hactive h hQ h12 hx]
  have hQarea : coupling F eta (gain F eta cost) k (gamma F eta cost k)
      (a F eta cost) (beta F eta cost k) ≤ area13 F eta (gain F eta cost) (a F eta cost) (b F eta cost) := by
    rw [show coupling F eta (gain F eta cost) k (gamma F eta cost k)
      (a F eta cost) (beta F eta cost k) = cost from hQ, outer_area_eq hc hactive h]
    linarith
  exact sub_le_sub_right (ShiftedCompatibleUpper.d3_range_of_outer_nonneg h hQarea x).2 _

theorem maximumExcess_isGreatest :
    IsGreatest ((fun x => max (lowerExcess hF eta cost x) (upperExcess hF eta cost x)) '' Ioi 0)
      (max (area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k))
        (area23 F eta k (gamma F eta cost k) (zeta F eta cost k)) - 2 * cost) := by
  have hL := lowerExcess_isGreatest W hc hactive h hQ h12
  have hU := upperExcess_isGreatest W hc hactive h hQ h12
  constructor
  · rcases le_total (area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k))
      (area23 F eta k (gamma F eta cost k) (zeta F eta cost k)) with hle | hle
    · refine ⟨zeta F eta cost k, h.zeta_pos, ?_⟩
      dsimp only
      rw [max_eq_right hle, upperExcess_at_zeta W hc hactive h hQ h12]
      exact max_eq_right ((hL.2 ⟨_, h.zeta_pos, rfl⟩).trans (sub_le_sub_right hle _))
    · refine ⟨u F eta cost k, h.u_pos, ?_⟩
      dsimp only
      rw [max_eq_left hle, lowerExcess_at_u W hc hactive h hQ h12]
      exact max_eq_left ((hU.2 ⟨_, h.u_pos, rfl⟩).trans (sub_le_sub_right hle _))
  · rintro _ ⟨x, hx, rfl⟩
    exact max_le ((hL.2 ⟨x, hx, rfl⟩).trans (sub_le_sub_right (le_max_left _ _) _))
      ((hU.2 ⟨x, hx, rfl⟩).trans (sub_le_sub_right (le_max_right _ _) _))

/-- The positive-entry cycle uses this same literal canonical excess. -/
theorem entry_excess_eq :
    CanonicalFiniteImprovement.excess F eta cost 1 3 (gain F eta cost) (b F eta cost)
      (zeta F eta cost k) (CanonicalMiddleRegularity.middle hF eta cost 1 2 3) =
        area23 F eta k (gamma F eta cost k) (zeta F eta cost k) - 2 * cost :=
  upperExcess_at_zeta W hc hactive h hQ h12

end Excess

/-- All stochastic regularity fields are inherited from the actual canonical
specification, rather than supplied by a numerical caller. -/
def regularity (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3) :
    CanonicalDeletionVerification.MiddleRegularity F
      (CanonicalMiddleRegularity.middle hF eta cost 1 2 3) where
  knots := W.certificate.knots
  measurable := W.certificate.measurable
  first := W.certificate.first
  second := W.certificate.second
  slopeConstant := W.certificate.slopeConstant
  slope_nonneg := W.certificate.slope_nonneg
  slope_bound := W.certificate.slope_bound
  generatorConstant := W.certificate.generatorConstant
  generator_nonneg := W.certificate.generator_nonneg
  generator_bound := W.certificate.generator_bound

/-- The same identified canonical excess strictly improves the original
stochastic control value through the actual positive-entry cycle. -/
theorem value_strict_of_area23
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : ProbabilityTheory.IsFilteredPreBrownian B 𝓕 μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ outcome, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x)
    (W : CanonicalLeastMiddle.Specification hF eta cost 1 2 3)
    (hc : 0 < cost) (hactive : PairPremiumRegularity.Active F cost 1 3 eta)
    (h : Ordered F eta cost k) (hQ : Q F eta cost k = cost)
    (h12 : area12 F eta (gain F eta cost) k (u F eta cost k) (beta F eta cost k) ≤ 2 * cost)
    (h23 : 2 * cost < area23 F eta k (gamma F eta cost k) (zeta F eta cost k))
    (initial : Fin 3) :
    (gain F eta cost : EReal) < CIRSwitchingControl.value
      (CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx)
      CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le 𝓕 initial := by
  obtain ⟨_, _, hg, hb⟩ := identifies_canonical W hc hactive h hQ h12
  have hband := CanonicalDeletionCriterion.canonicalBand hF hc
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3) hactive
  apply CanonicalFiniteImprovement.value_strict_all_initial (i := 2)
    hBF hBm hBc hnull F x hF hx hband (regularity W) h.gamma_pos
    h.gamma_lt_zeta (h.a_lt_u.trans h.u_lt_zeta) h.zeta_lt_b
    (h.zeta_lt_b.trans h.b_lt_beta)
  · intro y _ hgy hyb
    exact W.interior_generator y (hg.ge.trans_lt hgy) (hyb.trans_le hb.le)
  · exact W.left_contact _ h.gamma_pos hg.le
  · exact W.right_contact _ h.beta_pos hb.ge
  · change 0 < CanonicalFiniteImprovement.excess F eta cost 1 3
      (gain F eta cost) (b F eta cost) (zeta F eta cost k)
      (CanonicalMiddleRegularity.middle hF eta cost 1 2 3)
    rw [entry_excess_eq W hc hactive h hQ h12]
    exact sub_pos.mpr h23

end ItoPort.CanonicalFixedGainMiddle
end

