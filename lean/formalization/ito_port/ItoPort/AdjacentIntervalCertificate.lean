import ItoPort.ExplicitPairSmoothing
import Switching.SmallCostAdjacentCriteria

/-!
# A finite certificate for an explicit adjacent cost interval

The input consists of finite test levels/intervals, pointwise explicit-curve
and flux bounds, and rational arithmetic. The two genuinely continuous
obligations are proved here: every positive cost up to the specified endpoint
has an active contained optimal band, and the Huber smoothing error is below
the reward gap. The zero-cost tail uses the proved quadratic area estimate.
-/
noncomputable section
namespace ItoPort.AdjacentIntervalCertificate
open Switching Set NormalizedPairArea ExplicitPairSmoothing

structure Test (F eta i j bar : ℝ) where
  level : ℝ
  left : ℝ
  right : ℝ
  level_pos : 0 < level
  below_peak : level < curve F eta i j (PairArea.peak eta i j)
  left_pos : 0 < left
  ordered : left ≤ right
  area_lower : 2*bar ≤ PairArea.bandArea F eta i j left right (gain F eta i level)

structure Cell where
  lo : ℝ
  hi : ℝ
  level : ℝ
  left : ℝ
  right : ℝ

structure Cell.Valid (F eta i j b q P delta : ℝ) (d : Cell) : Prop where
  cost_pos : 0 < d.lo
  level_pos : 0 < d.level
  below_peak : d.level < curve F eta i j (PairArea.peak eta i j)
  left_pos : 0 < d.left
  ordered : d.left ≤ d.right
  area_lower : 2*d.hi ≤ PairArea.bandArea F eta i j d.left d.right (gain F eta i d.level)
  error_check : (b/F)/d.lo*((P-d.level)/q)^2 < delta

structure Pair (F eta i j bar : ℝ) where
  a : ℝ
  b : ℝ
  delta : ℝ
  q : ℝ
  P : ℝ
  parameter : 1 < F
  premium : 0 < eta
  nonnegative : 0 ≤ i
  labels : i < j
  premium_le : eta ≤ (i+j)/2
  left_pos : 0 < a
  left_peak : a < PairArea.peak eta i j
  peak_right : PairArea.peak eta i j < b
  gap_pos : 0 < delta
  flux_pos : 0 < q
  flux_left : q ≤ flux F a
  flux_right : q ≤ flux F b
  peak_upper : curve F eta i j (PairArea.peak eta i j) ≤ P
  top : Test F eta i j bar
  top_left : curve F eta i j a ≤ top.level
  top_right : curve F eta i j b ≤ top.level
  tailCost : ℝ
  radius : ℝ
  Q : ℝ
  tail_pos : 0 < tailCost
  radius_nonneg : 0 ≤ radius
  local_left_pos : 0 < PairArea.peak eta i j-radius
  local_flux_pos : 0 < Q
  local_flux :
    ((PairArea.peak eta i j+radius ≤ 1 ∧ flux F (PairArea.peak eta i j+radius) ≤ Q) ∨
      (1 ≤ PairArea.peak eta i j-radius ∧ flux F (PairArea.peak eta i j-radius) ≤ Q) ∨
      flux F 1 ≤ Q)
  tail : Test F eta i j tailCost
  tail_left : curve F eta i j (PairArea.peak eta i j-radius) ≤ tail.level
  tail_check :
    (b/F)^3 * (9*Q^2*(F*Q/(PairArea.peak eta i j-radius)*(j-i)*((i+j)/2)/2)/4)^2 * tailCost
      < delta^3*q^6
  cells : List Cell
  cells_valid : ∀ d ∈ cells, d.Valid F eta i j b q P delta
  cover : ∀ c ∈ Icc tailCost bar, ∃ d ∈ cells, c ∈ Icc d.lo d.hi

variable {F eta i j bar : ℝ} (R : Pair F eta i j bar)
include R

private theorem lower_test {t c : ℝ} (d : Test F eta i j t) (hc : 0 < c) (ht : c ≤ t) :
    PairPremiumRegularity.Active F c i j eta ∧ d.level ≤ NormalizedPairCertificate.value F c eta i j :=
  value_lower R.parameter R.premium R.nonnegative R.labels R.premium_le hc ht d.level_pos
    d.below_peak d.left_pos d.ordered d.area_lower

/-- The actual optimal roots, not trial roots, are contained at all costs. -/
theorem active_and_contained {c : ℝ} (hc : 0 < c) (hbar : c ≤ bar) :
    PairPremiumRegularity.Active F c i j eta ∧
      R.a ≤ PairPremiumRegularity.lower F c i j eta ∧
      PairPremiumRegularity.upper F c i j eta ≤ R.b := by
  have h := lower_test R R.top hc hbar
  exact ⟨h.1, roots_contained R.parameter hc R.nonnegative R.labels h.1 h.2
    R.left_pos R.left_peak.le R.peak_right.le R.top_left R.top_right⟩

private theorem deficit_nonneg {c : ℝ} (hc : 0 < c)
    (ha : PairPremiumRegularity.Active F c i j eta) :
    0 ≤ curve F eta i j (PairArea.peak eta i j)-NormalizedPairCertificate.value F c eta i j := by
  have h := PairAreaQuadraticBounds.deficit_pos (band_of_active R.parameter hc R.nonnegative R.labels ha)
  unfold PairAreaQuadraticBounds.deficit at h
  rw [actual_curve_eq R.parameter (PairArea.peak_pos R.premium (by linarith [R.nonnegative,R.labels])),
    NormalizedPairCertificate.actual_value_eq R.parameter c eta i j] at h
  unfold gain at h
  have hs := qScale_pos R.parameter
  nlinarith

private theorem error_le {c x D : ℝ} (hc : 0 < c) (hx : x ∈ Icc R.a R.b)
    (hD : 0 ≤ D) :
    (x/F)/c*(D/flux F x)^2 ≤ (R.b/F)/c*(D/R.q)^2 := by
  have hF0 := ThetaKernel.parameter_pos R.parameter
  have hx0 := R.left_pos.trans_le hx.1
  have hq := NormalizedPeakBounds.flux_lower_on R.parameter R.left_pos hx R.flux_left R.flux_right
  have hb0 : 0 < R.b := R.left_pos.trans (R.left_peak.trans R.peak_right)
  have hf0 := flux_pos (F := F) hx0
  gcongr <;> first | exact hx.2 | exact hq | exact R.flux_pos

/-- A single prescribed-cost test also certifies a sharper displayed
numerical margin, without weakening the whole-interval certificate. -/
theorem error_lt_of_test {c x margin : ℝ} (d : Test F eta i j c)
    (hc : 0 < c) (hx : x ∈ Icc R.a R.b)
    (hcheck : (R.b/F)/c*((R.P-d.level)/R.q)^2 < margin) :
    (x/F)/c*((PairArea.curve F eta i j (PairArea.peak eta i j)-
      PairPremiumRegularity.value F c i j eta)/GreenPoisson.flux F x)^2 < margin := by
  have h := lower_test R d hc le_rfl
  have hd := deficit_nonneg R hc h.1
  rw [NormalizedPairCertificate.actual_value_eq R.parameter c eta i j,
    deficit_div_flux_eq R.parameter (R.left_pos.trans_le hx.1)
      (PairArea.peak_pos R.premium (by linarith [R.nonnegative,R.labels]))]
  apply (error_le R hc hx hd).trans_lt
  apply lt_of_le_of_lt ?_ hcheck
  have hD := sub_le_sub R.peak_upper h.2
  have hF0 := ThetaKernel.parameter_pos R.parameter
  have hb0 := R.left_pos.trans (R.left_peak.trans R.peak_right)
  have hq0 := R.flux_pos
  gcongr

/-- The actual error is bounded on the whole fixed enclosure, not merely
at selected endpoints or at the optimal roots. -/
theorem error_lt {c x : ℝ} (hc : 0 < c) (hbar : c ≤ bar) (hx : x ∈ Icc R.a R.b) :
    (x/F)/c*((PairArea.curve F eta i j (PairArea.peak eta i j)-
      PairPremiumRegularity.value F c i j eta)/GreenPoisson.flux F x)^2 < R.delta := by
  have ha := (active_and_contained R hc hbar).1
  have hd := deficit_nonneg R hc ha
  rw [NormalizedPairCertificate.actual_value_eq R.parameter c eta i j,
    deficit_div_flux_eq R.parameter (R.left_pos.trans_le hx.1)
      (PairArea.peak_pos R.premium (by linarith [R.nonnegative,R.labels]))]
  apply (error_le R hc hx hd).trans_lt
  by_cases ht : c ≤ R.tailCost
  · have htest := lower_test R R.tail hc ht
    have hb := band_of_active R.parameter hc R.nonnegative R.labels ha
    have hp := PairArea.peak_pos R.premium hb.midpoint
    have hlow : PairArea.curve F eta i j (PairArea.peak eta i j-R.radius) ≤
        PairPremiumRegularity.value F c i j eta := by
      rw [actual_curve_eq R.parameter R.local_left_pos,
        NormalizedPairCertificate.actual_value_eq R.parameter c eta i j]
      unfold gain
      exact add_le_add_right (mul_le_mul_of_nonneg_left (R.tail_left.trans htest.2)
        (qScale_pos R.parameter).le) _
    have hroot := (CertifiedPairBrackets.lower_root_bounds R.parameter R.premium R.nonnegative R.labels
      ⟨hb.lower_pos.le,hb.lower_lt_peak.le⟩ hb.lower_root
      ⟨R.local_left_pos.le,by linarith [R.radius_nonneg]⟩ ⟨hp.le,le_rfl⟩ hlow
      (sub_pos.mp (PairAreaQuadraticBounds.deficit_pos hb)).le).1
    have hQ : ∀ y ∈ Icc (PairArea.peak eta i j-R.radius) (PairArea.peak eta i j+R.radius),
        flux F y ≤ R.Q := fun y hy =>
      NormalizedPeakBounds.flux_upper_on R.parameter R.local_left_pos hy R.local_flux
    let C := F*R.Q/(PairArea.peak eta i j-R.radius)*(j-i)*((i+j)/2)/2
    have hC : 0 < C := by
      dsimp [C]
      exact div_pos (mul_pos (mul_pos (div_pos (mul_pos (ThetaKernel.parameter_pos R.parameter)
        R.local_flux_pos) R.local_left_pos) (sub_pos.mpr R.labels))
        (by linarith [R.nonnegative,R.labels])) (by norm_num)
    have hcube := deficit_cubic_bound R.parameter hc R.nonnegative R.labels ha
      R.radius_nonneg R.local_left_pos hC R.local_flux_pos hroot
      (fun y hy => NormalizedPeakBounds.quadratic_deficit R.parameter R.premium R.nonnegative R.labels
        R.local_left_pos ⟨by linarith [R.radius_nonneg],by linarith [R.radius_nonneg]⟩ hy hQ) hQ
    exact error_lt_of_cubic hd (by positivity) hc ht
      (div_nonneg (R.left_pos.trans (R.left_peak.trans R.peak_right)).le
        (ThetaKernel.parameter_pos R.parameter).le)
      R.flux_pos R.gap_pos hcube R.tail_check
  · obtain ⟨d,hdmem,hdc⟩ := R.cover c ⟨(lt_of_not_ge ht).le,hbar⟩
    have hv := R.cells_valid d hdmem
    have hlo := value_lower R.parameter R.premium R.nonnegative R.labels R.premium_le
      hc hdc.2 hv.level_pos hv.below_peak hv.left_pos hv.ordered hv.area_lower
    have hD : curve F eta i j (PairArea.peak eta i j)-NormalizedPairCertificate.value F c eta i j ≤
        R.P-d.level := sub_le_sub R.peak_upper hlo.2
    apply lt_of_le_of_lt ?_ hv.error_check
    have hF0 := ThetaKernel.parameter_pos R.parameter
    have hb0 : 0 < R.b := R.left_pos.trans (R.left_peak.trans R.peak_right)
    have hq0 := R.flux_pos
    have hlo0 := hv.cost_pos
    gcongr
    exact hdc.1

end ItoPort.AdjacentIntervalCertificate
