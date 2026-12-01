import ItoPort.NormalizedPeakBounds
import ItoPort.NormalizedPairCertificate

/-!
# Explicit cost intervals for actual pair smoothing

Finite signed-area lower tests give lower bounds on the actual optimal
pair gain at every smaller positive cost.  A local quadratic envelope gives
a cubic deficit estimate down to cost zero.  The finite arithmetic instances
are separate consumers; this file does not infer a numerical endpoint from
an existential asymptotic theorem.
-/
noncomputable section
namespace ItoPort.ExplicitPairSmoothing
open Switching Set NormalizedPairArea

variable {F eta i j cost : ℝ}

theorem band_of_active (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) :
    ActivePairHuber.Band F eta cost i j (PairPremiumRegularity.value F cost i j eta)
      (PairPremiumRegularity.lower F cost i j eta) (PairPremiumRegularity.upper F cost i j eta) := by
  have h := PairPremiumRegularity.roots_spec hF hc hi hij ha
  exact ⟨hF, ha.1, hc, hij, by linarith, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- One finite signed-area lower test works for all smaller costs. -/
theorem value_lower {bar z a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : eta ≤ (i+j)/2)
    (hc : 0 < cost) (hcb : cost ≤ bar) (hz : 0 < z)
    (hzp : z < curve F eta i j (PairArea.peak eta i j))
    (ha : 0 < a) (hab : a ≤ b)
    (harea : 2*bar ≤ PairArea.bandArea F eta i j a b (gain F eta i z)) :
    PairPremiumRegularity.Active F cost i j eta ∧
      z ≤ NormalizedPairCertificate.value F cost eta i j := by
  have hs := qScale_pos hF
  have hmid : 0 < (i+j)/2 := by linarith
  have hg : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < gain F eta i z := by
    have hB : PairCost.meanReward eta j ≤ PairCost.meanReward eta i := by
      unfold PairCost.meanReward
      nlinarith [mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hm)]
    rw [max_eq_left hB]
    unfold gain
    linarith [mul_pos hs hz]
  have hgp : gain F eta i z < PairArea.curve F eta i j (PairArea.peak eta i j) := by
    rw [actual_curve_eq hF (PairArea.peak_pos heta hmid)]
    unfold gain
    nlinarith [mul_lt_mul_of_pos_left hzp hs]
  have hA : 2*cost ≤ PairArea.area F eta i j (gain F eta i z) :=
    (by linarith : 2*cost ≤ 2*bar).trans
      (harea.trans (CertifiedPairBrackets.bandArea_le_area hF heta hi hij hg ha hab))
  have hact := CertifiedPairBrackets.active_of_area_lower hF heta hc hi hij hg hgp hA
  have hb := band_of_active hF hc hi hij hact
  have hvp : PairPremiumRegularity.value F cost i j eta <
      PairArea.curve F eta i j (PairArea.peak eta i j) :=
    sub_pos.mp (PairAreaQuadraticBounds.deficit_pos hb)
  have hle : gain F eta i z ≤ PairPremiumRegularity.value F cost i j eta := by
    by_contra hn
    have hlt := CertifiedPairBrackets.area_strictAntiOn hF heta hi hij
      ⟨hact.2,hvp.le⟩ ⟨hg,hgp.le⟩ (lt_of_not_ge hn)
    rw [hb.area_eq] at hlt
    exact (not_lt_of_ge hA) hlt
  rw [NormalizedPairCertificate.actual_value_eq hF cost eta i j] at hle
  unfold gain at hle
  exact ⟨hact, by nlinarith⟩

/-- Endpoint signs turn the same test into a uniform enclosure of the
actual canonical optimal band. -/
theorem roots_contained {z a b : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : PairPremiumRegularity.Active F cost i j eta)
    (hz : z ≤ NormalizedPairCertificate.value F cost eta i j)
    (ha0 : 0 < a) (hap : a ≤ PairArea.peak eta i j)
    (hpb : PairArea.peak eta i j ≤ b)
    (hla : curve F eta i j a ≤ z) (hub : curve F eta i j b ≤ z) :
    a ≤ PairPremiumRegularity.lower F cost i j eta ∧
      PairPremiumRegularity.upper F cost i j eta ≤ b := by
  have hb := band_of_active hF hc hi hij ha
  have hp := PairArea.peak_pos ha.1 hb.midpoint
  have hg (y : ℝ) (hy : 0 < y) (hyz : curve F eta i j y ≤ z) :
      PairArea.curve F eta i j y ≤ PairPremiumRegularity.value F cost i j eta := by
    rw [actual_curve_eq hF hy, NormalizedPairCertificate.actual_value_eq hF cost eta i j]
    unfold gain
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hyz.trans hz) (qScale_pos hF).le) _
  constructor
  · exact (CertifiedPairBrackets.lower_root_bounds hF ha.1 hi hij
      ⟨hb.lower_pos.le,hb.lower_lt_peak.le⟩ hb.lower_root ⟨ha0.le,hap⟩
      ⟨hp.le,le_rfl⟩ (hg a ha0 hla)
      (sub_pos.mp (PairAreaQuadraticBounds.deficit_pos hb)).le).1
  · exact (CertifiedPairBrackets.upper_root_bounds hF ha.1 hi hij
      hb.peak_lt_upper.le hb.upper_root le_rfl hpb
      (sub_pos.mp (PairAreaQuadraticBounds.deficit_pos hb)).le (hg b (hp.trans_le hpb) hub)).2

/-- Exact cancellation of the Gamma scale in the quadratic area bound. -/
theorem deficit_cubic_bound {rho C Q : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : PairPremiumRegularity.Active F cost i j eta)
    (hrho : 0 ≤ rho) (hleft : 0 < PairArea.peak eta i j-rho)
    (hC : 0 < C) (hQ : 0 < Q)
    (hroot : PairArea.peak eta i j-rho ≤ PairPremiumRegularity.lower F cost i j eta)
    (hquad : ∀ y ∈ Icc (PairArea.peak eta i j-rho) (PairArea.peak eta i j+rho),
      curve F eta i j (PairArea.peak eta i j)-curve F eta i j y ≤ C*(y-PairArea.peak eta i j)^2)
    (hq : ∀ y ∈ Icc (PairArea.peak eta i j-rho) (PairArea.peak eta i j+rho), flux F y ≤ Q) :
    (curve F eta i j (PairArea.peak eta i j)-NormalizedPairCertificate.value F cost eta i j)^3 ≤
      (9*Q^2*C/4)*cost^2 := by
  let d := curve F eta i j (PairArea.peak eta i j)-NormalizedPairCertificate.value F cost eta i j
  have hb := band_of_active hF hc hi hij ha
  have hp := PairArea.peak_pos ha.1 hb.midpoint
  have hs := qScale_pos hF
  have he : PairAreaQuadraticBounds.deficit F eta i j (PairPremiumRegularity.value F cost i j eta) =
      qScale F*d := by
    unfold PairAreaQuadraticBounds.deficit d
    rw [actual_curve_eq hF hp, NormalizedPairCertificate.actual_value_eq hF cost eta i j]
    unfold gain
    ring
  have hd : 0 < d := by
    have hh := PairAreaQuadraticBounds.deficit_pos hb
    rw [he] at hh
    exact (mul_pos_iff_of_pos_left hs).mp hh
  have hlow := PairAreaQuadraticBounds.lower_area_bound hb hrho hleft.le (mul_pos hs hC) hroot
    (fun y hy => by
      rw [actual_curve_eq hF hp, actual_curve_eq hF (hleft.trans_le hy.1)]
      unfold gain
      have ht := mul_le_mul_of_nonneg_left (hquad y hy) hs.le
      nlinarith [ht])
    (fun y hy => by
      rw [actual_flux_eq hF (hleft.trans_le hy.1)]
      exact mul_le_mul_of_nonneg_left (hq y hy) hs.le)
  rw [he, hb.area_eq] at hlow
  have hratio : qScale F*d/(qScale F*C)=d/C := by field_simp
  rw [hratio] at hlow
  have hlow' : (4/3:ℝ)*d*Real.sqrt (d/C)/Q ≤ 2*cost := by
    convert hlow using 1
    field_simp
  have hsqrt := Real.sq_sqrt (div_nonneg hd.le hC.le)
  have hm : 0 ≤ (4/3:ℝ)*d*Real.sqrt (d/C)/Q := by positivity
  have hsq := (sq_le_sq₀ hm (by positivity : 0 ≤ 2*cost)).mpr hlow'
  have heq : ((4/3:ℝ)*d*Real.sqrt (d/C)/Q)^2 = (16*d^3)/(9*C*Q^2) := by
    rw [div_pow, mul_pow, mul_pow, hsqrt]
    field_simp
    ring
  rw [heq] at hsq
  have hden : 0 < 9*C*Q^2 := by positivity
  have ht := (div_le_iff₀ hden).mp hsq
  dsimp only [d] at *
  nlinarith [ht]

/-- A rational cubic comparison gives a uniform strict smoothing margin,
including all positive costs below the certified tail endpoint. -/
theorem error_lt_of_cubic {d A c bar B q delta : ℝ}
    (hd : 0 ≤ d) (_hA : 0 ≤ A) (hc : 0 < c) (hbar : c ≤ bar)
    (hB : 0 ≤ B) (hq : 0 < q) (hdelta : 0 < delta)
    (hcubic : d^3 ≤ A*c^2) (hcheck : B^3*A^2*bar < delta^3*q^6) :
    B/c*(d/q)^2 < delta := by
  have hsquare : d^6 ≤ A^2*c^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ d^3) hcubic 2
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_left hsquare (pow_nonneg hB 3)
  have hcheck' := (mul_le_mul_of_nonneg_left hbar
    (mul_nonneg (pow_nonneg hB 3) (sq_nonneg A))).trans_lt hcheck
  have hlast : (B/c*(d/q)^2)^3 < delta^3 := by
    have heq : (B/c*(d/q)^2)^3 = B^3*d^6/(c^3*q^6) := by ring
    rw [heq]
    apply (div_lt_iff₀ (by positivity : 0 < c^3*q^6)).mpr
    have ht := mul_lt_mul_of_pos_right hcheck' (by positivity : 0 < c^3)
    nlinarith [hmul, ht]
  exact (pow_lt_pow_iff_left₀ (by positivity) hdelta.le (by norm_num : (3:ℕ)≠0)).mp hlast

end ItoPort.ExplicitPairSmoothing
