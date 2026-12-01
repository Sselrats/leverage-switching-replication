import ItoPort.AdjacentBandTouch
import ItoPort.ShapeTwoPairCertificate
import ItoPort.ShapeTwoPair23Certificate
import ItoPort.ShapeTwoIntervalKernel
import ItoPort.ShapeTwoCurveBounds
import ItoPort.CertifiedPairBrackets

/-!
# The certified first contact of the actual shape-two adjacent bands

The two rational costs enclose the printed value 0.01416820446955. Exact
32-term Taylor and logarithm certificates prove the endpoint root ordering.
The actual area equation supplies cost monotonicity, so this is the unique
meeting among all positive costs at which both pairs are active. The
separated and overlapping signs are then propagated over (0, 0.0608].
No numerical root, monotonicity, or activity statement is assumed.
-/

noncomputable section
namespace ItoPort.ShapeTwoBandTouch
open Switching Set
open ShapeTwoIntervalKernel ShapeTwoCurveBounds

private theorem certify {i j cL cU gL gU g0 uL uU wL wU a0 b0 : ℝ}
    (hp : 0 ≤ i ∧ i < j ∧ 0 < cL ∧
      max (PairCost.meanReward (3 / 2) i) (PairCost.meanReward (3 / 2) j) < gL ∧ gL ≤ gU)
    (hs : 0 < uL ∧ uL ≤ PairArea.peak (3 / 2) i j ∧
      0 ≤ uU ∧ uU ≤ PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j ≤ wL ∧ PairArea.peak (3 / 2) i j ≤ wU ∧
      0 < a0 ∧ a0 ≤ PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j ≤ b0 ∧ g0 ≤ gU)
    (hv : PairArea.curve 2 (3 / 2) i j uL < gL ∧
      gU < PairArea.curve 2 (3 / 2) i j uU ∧
      gU < PairArea.curve 2 (3 / 2) i j wL ∧
      PairArea.curve 2 (3 / 2) i j wU < gL ∧
      g0 < PairArea.curve 2 (3 / 2) i j a0 ∧
      PairArea.curve 2 (3 / 2) i j a0 < gU ∧
      g0 < PairArea.curve 2 (3 / 2) i j b0 ∧
      PairArea.curve 2 (3 / 2) i j b0 < gU)
    (hr : 2 * wU / (33 : ℝ) ≤ 1 / 2 ∧ 2 * b0 / (33 : ℝ) ≤ 1 / 2)
    (hA : 2 * cU ≤ areaLower 32 32 (3 / 2) i j uL wU gL ∧
      areaUpper 32 32 (3 / 2) i j a0 b0 g0 ≤ 2 * cL) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active 2 cost i j (3 / 2) ∧
      PairPremiumRegularity.value 2 cost i j (3 / 2) ∈ Icc gL gU ∧
      PairPremiumRegularity.lower 2 cost i j (3 / 2) ∈ Icc uL uU ∧
      PairPremiumRegularity.upper 2 cost i j (3 / 2) ∈ Icc wL wU := by
  rcases hp with ⟨hi, hij, hc, hgL, hgLU⟩
  rcases hs with ⟨huL, huLp, huU, huUp, hwL, hwU, ha0, ha0p, hb0, hg0⟩
  rcases hv with ⟨hlu, huu, hlw, huw, ha0l, ha0u, hb0l, hb0u⟩
  have hm : 0 < (i + j) / 2 := by linarith
  have hgU := huu.trans_le (PairArea.curve_le_peak (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) hij hm huU)
  have hAL : 2 * cU ≤ PairArea.area 2 (3 / 2) i j gL :=
    hA.1.trans ((bandArea_bounds 32 32 (3 / 2) i j gL huL (huLp.trans hwU)
      (by convert hr.1 using 1; norm_num)).1.trans (CertifiedPairBrackets.bandArea_le_area
        (by norm_num) (by norm_num) hi hij hgL huL (huLp.trans hwU)))
  have hAU : PairArea.area 2 (3 / 2) i j gU ≤ 2 * cL :=
    (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num) hi hij
      ha0 ha0p hb0 hg0 ha0l.le ha0u.le hb0l.le hb0u.le).trans
      ((bandArea_bounds 32 32 (3 / 2) i j g0 ha0 (ha0p.trans hb0)
        (by convert hr.2 using 1; norm_num)).2.trans hA.2)
  exact CertifiedPairBrackets.value_and_roots_on_cost_interval (by norm_num)
    (by norm_num) hc hi hij hgL hgLU hgU hAL hAU ⟨huL.le, huLp⟩ ⟨huU, huUp⟩
    hwL hwU hlu.le huu.le hlw.le huw.le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Actual optimal pair-12 enclosures at the left contact-bracket endpoint. -/
theorem pair12_left :
    ∀ cost ∈ Icc (708410223477 / 50000000000000) (708410223477 / 50000000000000), PairPremiumRegularity.Active 2 cost 1 2 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 2 (3 / 2) ∈ Icc (1080136553402374031 / 781250000000000000) (5530299153420155039 / 4000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 1 2 (3 / 2) ∈ Icc (387794213298998897604521 / 500000000000000000000000) (387794213298998897762613 / 500000000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 1 2 (3 / 2) ∈ Icc (1264014362930629927879537 / 1000000000000000000000000) (63200718146531496415877 / 50000000000000000000000) := by
  apply certify (g0 := (13825747883550387597499 / 10000000000000000000000)) (a0 := (31023537063919911821009 / 40000000000000000000000)) (b0 := (632007181465314963939769 / 500000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Actual optimal pair-23 enclosures at the left contact-bracket endpoint. -/
theorem pair23_left :
    ∀ cost ∈ Icc (708410223477 / 50000000000000) (708410223477 / 50000000000000), PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc (117846989508668650733 / 100000000000000000000) (5892349475433432537 / 5000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc (430566877769434687792959 / 1000000000000000000000000) (43056687776943468801997 / 100000000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc (775588426597925011047387 / 1000000000000000000000000) (775588426597925011289847 / 1000000000000000000000000) := by
  apply certify (g0 := (11784698950866865073999 / 10000000000000000000000)) (a0 := (430566877769434688019969 / 1000000000000000000000000)) (b0 := (193897106649481252761847 / 250000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Actual optimal pair-12 enclosures at the right contact-bracket endpoint. -/
theorem pair12_right :
    ∀ cost ∈ Icc (354205111739 / 25000000000000) (354205111739 / 25000000000000), PairPremiumRegularity.Active 2 cost 1 2 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 2 (3 / 2) ∈ Icc (69128739417750851591 / 50000000000000000000) (138257478835501703189 / 100000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 1 2 (3 / 2) ∈ Icc (387794213298949826403727 / 500000000000000000000000) (775588426597899653123637 / 1000000000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 1 2 (3 / 2) ∈ Icc (632007181465382941421387 / 500000000000000000000000) (1264014362930765883280777 / 1000000000000000000000000) := by
  apply certify (g0 := (13825747883550170318899 / 10000000000000000000000)) (a0 := (193897106649474913280909 / 250000000000000000000000)) (b0 := (50560574517230635313711 / 40000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Actual optimal pair-23 enclosures at the right contact-bracket endpoint. -/
theorem pair23_right :
    ∀ cost ∈ Icc (354205111739 / 25000000000000) (354205111739 / 25000000000000), PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc (29461747377166555013 / 25000000000000000000) (117846989508666220059 / 100000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc (430566877769355860852077 / 1000000000000000000000000) (26910429860584741317443 / 62500000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc (775588426598009202558961 / 1000000000000000000000000) (775588426598009202801421 / 1000000000000000000000000) := by
  apply certify (g0 := (11784698950866622005899 / 10000000000000000000000)) (a0 := (430566877769355861079087 / 1000000000000000000000000)) (b0 := (387794213299004601279481 / 500000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 32 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 32 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]


/-- Lower rational endpoint, exactly 0.01416820446954. -/
def leftCost : ℝ := 1416820446954 / 100000000000000

/-- Upper rational endpoint, exactly 0.01416820446956. -/
def rightCost : ℝ := 1416820446956 / 100000000000000

/-- The already certified high-cost bands supply activity at every smaller
positive cost. This covers the entire separated-to-overlap transition. -/
theorem bothActive {c : ℝ} (hc : 0 < c) (hcle : c ≤ 38 / 625) :
    AdjacentBandTouch.BothActive 2 (3 / 2) c := by
  have h12 := (ShapeTwoPairCertificate.pair12_tube (38 / 625) ⟨by norm_num, le_rfl⟩).1
  have h23 := (ShapeTwoPair23Certificate.pair23_tube (38 / 625) ⟨by norm_num, le_rfl⟩).1
  exact ⟨hc, AdjacentBandTouch.active_of_le_cost (by norm_num) hc hcle
    (by norm_num) (by norm_num) h12,
    AdjacentBandTouch.active_of_le_cost (by norm_num) hc hcle
      (by norm_num) (by norm_num) h23⟩

theorem gap_left_pos : 0 < AdjacentBandTouch.gap 2 (3 / 2) leftCost := by
  have hl := (pair12_left leftCost (by norm_num [leftCost])).2.2.1.1
  have hu := (pair23_left leftCost (by norm_num [leftCost])).2.2.2.2
  dsimp [AdjacentBandTouch.gap]
  linarith

theorem gap_right_neg : AdjacentBandTouch.gap 2 (3 / 2) rightCost < 0 := by
  have hl := (pair12_right rightCost (by norm_num [rightCost])).2.2.1.2
  have hu := (pair23_right rightCost (by norm_num [rightCost])).2.2.2.1
  dsimp [AdjacentBandTouch.gap]
  linarith

/-- A genuine unique meeting, with both numerical signs discharged by the
finite certificates above. Uniqueness extends to all positive active costs. -/
theorem exists_touch : ∃ c ∈ Ioo leftCost rightCost,
    AdjacentBandTouch.BothActive 2 (3 / 2) c ∧
      AdjacentBandTouch.gap 2 (3 / 2) c = 0 ∧
      ∀ d, AdjacentBandTouch.BothActive 2 (3 / 2) d →
        (AdjacentBandTouch.gap 2 (3 / 2) d = 0 ↔ d = c) := by
  apply AdjacentBandTouch.exists_unique_touch (by norm_num) (by norm_num [leftCost, rightCost])
    _ gap_left_pos gap_right_neg
  intro c hc
  exact bothActive ((by norm_num [leftCost] : (0 : ℝ) < leftCost).trans_le hc.1)
    (hc.2.trans (by norm_num [rightCost]))

/-- The actual first adjacent band-contact cost, selected from a proved unique root. -/
def touchCost : ℝ := Classical.choose exists_touch

theorem touchCost_spec : touchCost ∈ Ioo leftCost rightCost ∧
    AdjacentBandTouch.BothActive 2 (3 / 2) touchCost ∧
      AdjacentBandTouch.gap 2 (3 / 2) touchCost = 0 ∧
      ∀ d, AdjacentBandTouch.BothActive 2 (3 / 2) d →
        (AdjacentBandTouch.gap 2 (3 / 2) d = 0 ↔ d = touchCost) :=
  Classical.choose_spec exists_touch

theorem touchCost_pos : 0 < touchCost := touchCost_spec.2.1.1

theorem touchCost_lt_cover_end : touchCost < 38 / 625 :=
  touchCost_spec.1.2.trans (by norm_num [rightCost])

/-- Literal canonical lower-12 and upper-23 endpoints coincide at the first contact. -/
theorem touchCost_eq : CertifiedNNTransition.u 2 (3 / 2) touchCost =
    CertifiedNNTransition.zeta 2 (3 / 2) touchCost :=
  sub_eq_zero.mp touchCost_spec.2.2.1

/-- Strict separation occurs exactly before the certified contact. -/
theorem separated_iff {c : ℝ} (hc : 0 < c) (hcle : c ≤ 38 / 625) :
    CertifiedNNTransition.zeta 2 (3 / 2) c < CertifiedNNTransition.u 2 (3 / 2) c ↔
      c < touchCost := by
  have he := (AdjacentBandTouch.gap_strictAntiOn (F := 2) (eta := 3 / 2) (by norm_num)).lt_iff_gt
    touchCost_spec.2.1 (bothActive hc hcle)
  rw [touchCost_spec.2.2.1] at he
  exact sub_pos.symm.trans he

/-- Strict overlap occurs exactly after the certified contact. -/
theorem overlap_iff {c : ℝ} (hc : 0 < c) (hcle : c ≤ 38 / 625) :
    CertifiedNNTransition.u 2 (3 / 2) c < CertifiedNNTransition.zeta 2 (3 / 2) c ↔
      touchCost < c := by
  have he := (AdjacentBandTouch.gap_strictAntiOn (F := 2) (eta := 3 / 2) (by norm_num)).lt_iff_gt
    (bothActive hc hcle) touchCost_spec.2.1
  rw [touchCost_spec.2.2.1] at he
  exact sub_neg.symm.trans he

/-- The contact itself belongs to both closed order regimes. -/
theorem weak_orders {c : ℝ} (hc : 0 < c) (hcle : c ≤ 38 / 625) :
    (CertifiedNNTransition.zeta 2 (3 / 2) c ≤ CertifiedNNTransition.u 2 (3 / 2) c ↔
      c ≤ touchCost) ∧
    (CertifiedNNTransition.u 2 (3 / 2) c ≤ CertifiedNNTransition.zeta 2 (3 / 2) c ↔
      touchCost ≤ c) := by
  have hl := (AdjacentBandTouch.gap_strictAntiOn (F := 2) (eta := 3 / 2) (by norm_num)).le_iff_ge
    touchCost_spec.2.1 (bothActive hc hcle)
  have hr := (AdjacentBandTouch.gap_strictAntiOn (F := 2) (eta := 3 / 2) (by norm_num)).le_iff_ge
    (bothActive hc hcle) touchCost_spec.2.1
  rw [touchCost_spec.2.2.1] at hl hr
  exact ⟨sub_nonneg.symm.trans hl, sub_nonpos.symm.trans hr⟩

/-- The remaining endpoint orders persist on the whole initial cover; they
do not require strict separation of the two bands. -/
theorem canonical_orders {c : ℝ} (hc : 0 < c) (hcle : c ≤ 38 / 625) :
    0 < CertifiedNNTransition.gamma 2 (3 / 2) c ∧
      CertifiedNNTransition.gamma 2 (3 / 2) c < 3 / 5 ∧
      3 / 5 < CertifiedNNTransition.u 2 (3 / 2) c ∧
      CertifiedNNTransition.zeta 2 (3 / 2) c < 1 ∧
      1 < CertifiedNNTransition.beta 2 (3 / 2) c := by
  have ha := bothActive hc hcle
  have h12 := ShapeTwoPairCertificate.pair12_tube (38 / 625) ⟨by norm_num, le_rfl⟩
  have h23 := ShapeTwoPair23Certificate.pair23_tube (38 / 625) ⟨by norm_num, le_rfl⟩
  have hs12 := PairPremiumRegularity.roots_spec (by norm_num) hc
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) ha.2.1
  have hs23 := PairPremiumRegularity.roots_spec (by norm_num) hc
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) ha.2.2
  have hl : PairPremiumRegularity.lower 2 (38 / 625) 1 2 (3 / 2) ≤
      PairPremiumRegularity.lower 2 c 1 2 (3 / 2) := by
    rcases lt_or_eq_of_le hcle with hh | rfl
    · exact (AdjacentBandTouch.lower_strictAnti_cost (by norm_num) hc hh
        (by norm_num) (by norm_num) ha.2.1 h12.1).le
    · exact le_rfl
  have hu : PairPremiumRegularity.upper 2 c 2 3 (3 / 2) ≤
      PairPremiumRegularity.upper 2 (38 / 625) 2 3 (3 / 2) := by
    rcases lt_or_eq_of_le hcle with hh | rfl
    · exact (AdjacentBandTouch.upper_strictMono_cost (by norm_num) hc hh
        (by norm_num) (by norm_num) ha.2.2 h23.1).le
    · exact le_rfl
  norm_num [PairArea.peak] at hs12 hs23
  refine ⟨hs23.1, hs23.2.1, ?_, ?_, hs12.2.2.1⟩
  · exact (by norm_num : (3 / 5 : ℝ) < 3252501 / 5000000).trans_le
      (h12.2.2.1.1.trans hl)
  · exact (hu.trans h23.2.2.2.2).trans_lt (by norm_num)

/-- Equality of the actual endpoints singles out this cost throughout the
common active regime, not just inside the numerical bracket. -/
theorem touch_iff {c : ℝ} (ha : AdjacentBandTouch.BothActive 2 (3 / 2) c) :
    CertifiedNNTransition.u 2 (3 / 2) c = CertifiedNNTransition.zeta 2 (3 / 2) c ↔
      c = touchCost :=
  sub_eq_zero.symm.trans (touchCost_spec.2.2.2 c ha)

/-- Existence and uniqueness stated directly for the actual pair endpoints. -/
theorem existsUnique_actual_touch :
    ∃! c, AdjacentBandTouch.BothActive 2 (3 / 2) c ∧
      CertifiedNNTransition.u 2 (3 / 2) c = CertifiedNNTransition.zeta 2 (3 / 2) c := by
  refine ⟨touchCost, ⟨touchCost_spec.2.1, touchCost_eq⟩, ?_⟩
  intro c hc
  exact (touch_iff hc.1).mp hc.2

end ItoPort.ShapeTwoBandTouch
