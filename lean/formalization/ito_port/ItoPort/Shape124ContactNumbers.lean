import ItoPort.Shape124ContactBoxes
import ItoPort.NormalizedContactSlopes
import ItoPort.RationalGammaNormalization

/-! Exact finite arithmetic for the premium-contact enclosure. The decimal
rounding below is outward rounding proved from finite rational series; no
floating-point evaluation is used by any theorem. -/
noncomputable section
namespace ItoPort.Shape124ContactNumbers
open Switching Set Shape124ContactBoxes RationalPairQuadrature NormalizedCouplingBounds
open NormalizedContactSlopes
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

def Tabeta : ℝ × ℝ := ((1314510709111/500000000000), (2629023086711/1000000000000))

theorem Tabeta_finite : Tabeta.1 ≤ thetaLo 40 whole_a whole_beta ∧
    thetaHi 40 whole_a whole_beta ≤ Tabeta.2 := by
  constructor
  · change (1314510709111/500000000000) ≤ thetaIntegralLower (124/45) 40 (1001538327140394621/2500000000000000000) (3649052697598673/2500000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (801230495819516187/2000000000000000000) (72981071901151/50000000000000) ≤ (2629023086711/1000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tabeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    A (124/45) a b ∈ Icc Tabeta.1 Tabeta.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_beta ha hb
    (by change (1001538327140394621/2500000000000000000) ≤ (3649052697598673/2500000000000000); norm_num)
    (by change (124/45:ℝ)*(72981071901151/50000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tabeta_finite.1.trans h.1, h.2.trans Tabeta_finite.2⟩

def Tga : ℝ × ℝ := ((61461228789/250000000000), (245845117001/1000000000000))

theorem Tga_finite : Tga.1 ≤ thetaLo 40 whole_gamma whole_a ∧
    thetaHi 40 whole_gamma whole_a ≤ Tga.2 := by
  constructor
  · change (61461228789/250000000000) ≤ thetaIntegralLower (124/45) 40 (517903134307748649/2500000000000000000) (801230495819516187/2000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (517902947558176747/2500000000000000000) (1001538327140394621/2500000000000000000) ≤ (245845117001/1000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tga_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_a.lower.x whole_a.upper.x) :
    A (124/45) a b ∈ Icc Tga.1 Tga.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_a ha hb
    (by change (517903134307748649/2500000000000000000) ≤ (801230495819516187/2000000000000000000); norm_num)
    (by change (124/45:ℝ)*(1001538327140394621/2500000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tga_finite.1.trans h.1, h.2.trans Tga_finite.2⟩

def Tgz : ℝ × ℝ := ((257701047991/250000000000), (515402203869/500000000000))

theorem Tgz_finite : Tgz.1 ≤ thetaLo 40 whole_gamma whole_zeta ∧
    thetaHi 40 whole_gamma whole_zeta ≤ Tgz.2 := by
  constructor
  · change (257701047991/250000000000) ≤ thetaIntegralLower (124/45) 40 (517903134307748649/2500000000000000000) (1072296473147425959/1250000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (517902947558176747/2500000000000000000) (8578372385889407891/10000000000000000000) ≤ (515402203869/500000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tgz_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_zeta.lower.x whole_zeta.upper.x) :
    A (124/45) a b ∈ Icc Tgz.1 Tgz.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_zeta ha hb
    (by change (517903134307748649/2500000000000000000) ≤ (1072296473147425959/1250000000000000000); norm_num)
    (by change (124/45:ℝ)*(8578372385889407891/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tgz_finite.1.trans h.1, h.2.trans Tgz_finite.2⟩

def Jgz : ℝ × ℝ := ((23558614835881/1000000000000), (5889656482607/250000000000))

theorem Jgz_finite : Jgz.1 ≤ durationLo 40 whole_gamma whole_zeta ∧
    durationHi 40 whole_gamma whole_zeta ≤ Jgz.2 := by
  constructor
  · change (23558614835881/1000000000000) ≤ durationLower (124/45) 40 (517903134307748649/2500000000000000000) (1072296473147425959/1250000000000000000) (6531608984186929954743/500000000000000000000000) (13063217968373859909487/1000000000000000000000000) (32769016639639676943911/50000000000000000000000) (655380332792793538878221/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (517902947558176747/2500000000000000000) (8578372385889407891/10000000000000000000) (13063204988505650010751/1000000000000000000000000) (102056288972700390709/7812500000000000000000) (655380459255537247513627/1000000000000000000000000) (163845114813884311878407/250000000000000000000000) ≤ (5889656482607/250000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jgz_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_zeta.lower.x whole_zeta.upper.x) :
    J (124/45) a b ∈ Icc Jgz.1 Jgz.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_zeta ha hb
    (by change (517903134307748649/2500000000000000000) ≤ (1072296473147425959/1250000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(8578372385889407891/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jgz_finite.1.trans h.1, h.2.trans Jgz_finite.2⟩

def Jgbeta : ℝ × ℝ := ((16831586447949/500000000000), (33663190083443/1000000000000))

theorem Jgbeta_finite : Jgbeta.1 ≤ durationLo 40 whole_gamma whole_beta ∧
    durationHi 40 whole_gamma whole_beta ≤ Jgbeta.2 := by
  constructor
  · change (16831586447949/500000000000) ≤ durationLower (124/45) 40 (517903134307748649/2500000000000000000) (3649052697598673/2500000000000000) (6531608984186929954743/500000000000000000000000) (13063217968373859909487/1000000000000000000000000) (70878219926165244595517/25000000000000000000000) (2835128797046609783820681/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (517902947558176747/2500000000000000000) (72981071901151/50000000000000) (13063204988505650010751/1000000000000000000000000) (102056288972700390709/7812500000000000000000) (708782679610208398952347/250000000000000000000000) (2835130718440833595809389/1000000000000000000000000) ≤ (33663190083443/1000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jgbeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    J (124/45) a b ∈ Icc Jgbeta.1 Jgbeta.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_beta ha hb
    (by change (517903134307748649/2500000000000000000) ≤ (3649052697598673/2500000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(72981071901151/50000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jgbeta_finite.1.trans h.1, h.2.trans Jgbeta_finite.2⟩

def Jabeta : ℝ × ℝ := ((20286583700727/1000000000000), (20286593879397/1000000000000))

theorem Jabeta_finite : Jabeta.1 ≤ durationLo 40 whole_a whole_beta ∧
    durationHi 40 whole_a whole_beta ≤ Jabeta.2 := by
  constructor
  · change (20286583700727/1000000000000) ≤ durationLower (124/45) 40 (1001538327140394621/2500000000000000000) (3649052697598673/2500000000000000) (80406977002453770896513/1000000000000000000000000) (40203488501226885448257/500000000000000000000000) (70878219926165244595517/25000000000000000000000) (2835128797046609783820681/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (801230495819516187/2000000000000000000) (72981071901151/50000000000000) (80406931127799683524363/1000000000000000000000000) (20101732781949920881091/250000000000000000000000) (708782679610208398952347/250000000000000000000000) (2835130718440833595809389/1000000000000000000000000) ≤ (20286593879397/1000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jabeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    J (124/45) a b ∈ Icc Jabeta.1 Jabeta.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_beta ha hb
    (by change (1001538327140394621/2500000000000000000) ≤ (3649052697598673/2500000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(72981071901151/50000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jabeta_finite.1.trans h.1, h.2.trans Jabeta_finite.2⟩

def Tab : ℝ × ℝ := ((1124958081809/1000000000000), (281239616247/250000000000))

theorem Tab_finite : Tab.1 ≤ thetaLo 40 whole_a whole_b ∧
    thetaHi 40 whole_a whole_b ≤ Tab.2 := by
  constructor
  · change (1124958081809/1000000000000) ≤ thetaIntegralLower (124/45) 40 (1001538327140394621/2500000000000000000) (10049433737705736913/10000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (801230495819516187/2000000000000000000) (10049434812698534273/10000000000000000000) ≤ (281239616247/250000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tab_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_b.lower.x whole_b.upper.x) :
    A (124/45) a b ∈ Icc Tab.1 Tab.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_b ha hb
    (by change (1001538327140394621/2500000000000000000) ≤ (10049433737705736913/10000000000000000000); norm_num)
    (by change (124/45:ℝ)*(10049434812698534273/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tab_finite.1.trans h.1, h.2.trans Tab_finite.2⟩

def Jab : ℝ × ℝ := ((12518550841701/1000000000000), (3129638910977/250000000000))

theorem Jab_finite : Jab.1 ≤ durationLo 40 whole_a whole_b ∧
    durationHi 40 whole_a whole_b ≤ Jab.2 := by
  constructor
  · change (12518550841701/1000000000000) ≤ durationLower (124/45) 40 (1001538327140394621/2500000000000000000) (10049433737705736913/10000000000000000000) (80406977002453770896513/1000000000000000000000000) (40203488501226885448257/500000000000000000000000) (202736184371770557622763/200000000000000000000000) (126710115232356598514227/125000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (801230495819516187/2000000000000000000) (10049434812698534273/10000000000000000000) (80406931127799683524363/1000000000000000000000000) (20101732781949920881091/250000000000000000000000) (1013681220654625215380963/1000000000000000000000000) (253420305163656303845241/250000000000000000000000) ≤ (3129638910977/250000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jab_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_b.lower.x whole_b.upper.x) :
    J (124/45) a b ∈ Icc Jab.1 Jab.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_b ha hb
    (by change (1001538327140394621/2500000000000000000) ≤ (10049433737705736913/10000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(10049434812698534273/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jab_finite.1.trans h.1, h.2.trans Jab_finite.2⟩

theorem scaled_gap_bounds {gamma a zeta b beta : ℝ}
    (hg : gamma ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hz : zeta ∈ Icc whole_zeta.lower.x whole_zeta.upper.x)
    (hb : b ∈ Icc whole_b.lower.x whole_b.upper.x)
    (hbeta : beta ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    NormalizedPairArea.qScale (124/45) * gap (124/45) gamma a zeta b beta ∈
      Ioo (37978/1000000) (37990/1000000) := by
  have h := gap_bounds Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab
    (Tabeta_bounds ha hbeta) (Tga_bounds hg ha) (Tgz_bounds hg hz)
    (Jgz_bounds hg hz) (Jgbeta_bounds hg hbeta) (Jabeta_bounds ha hbeta)
    (Tab_bounds ha hb) (Jab_bounds ha hb)
    (by norm_num [Tgz]) (by norm_num [Tab]) (by norm_num [Jgbeta])
    (by norm_num [Jgz]) (by norm_num [Jabeta]) (by norm_num [Jab])
    (by norm_num [numeratorLower,Tabeta,Tga,Tgz,Jgz,Jgbeta])
  have hs := scaled_bounds (Q := ((366817306433788/10^14:ℝ),366817306433789/10^14))
    (X := (gapLower Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab,
      gapUpper Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab))
    RationalGammaNormalization.normalization_124_45_bounds h
    (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)).le
    (by norm_num [gapLower,numeratorLower,Tabeta,Tga,Tgz,Jgz,Jgbeta,Jabeta,Tab,Jab])
  exact ⟨lt_of_lt_of_le (by norm_num [gapLower,numeratorLower,Tabeta,Tga,Tgz,Jgz,Jgbeta,Jabeta,Tab,Jab]) hs.1,
    lt_of_le_of_lt hs.2 (by norm_num [gapUpper,numeratorUpper,Tabeta,Tga,Tgz,Jgz,Jgbeta,Jabeta,Tab,Jab])⟩

def leftZ12 : ℝ × ℝ := ((533900273872499/10000000000000000),(533900273873701/10000000000000000))
def leftZ23 : ℝ × ℝ := ((55648013677/6250000000000),(89036821883801/10000000000000000))

theorem left_coupling_lt : couplingHi (34907951/25000000) 40 leftZ12 leftZ23 left_gamma left_a left_beta < (34906425215921/250000000000000) := by
  change -(533900273872499/10000000000000000)*(durationLower (124/45) 40 (4006152546419340871/10000000000000000000) (3649053244389207/2500000000000000) (80406934851122145999187/1000000000000000000000000) (20101733712780536499797/250000000000000000000000) (1417564983842650416256713/500000000000000000000000) (2835129967685300832513427/1000000000000000000000000))+(89036821883801/10000000000000000)*(durationUpper (124/45) 40 (129475738143605041/625000000000000000) (4006152546419340871/10000000000000000000) (6531602668577611251051/500000000000000000000000) (13063205337155222502103/1000000000000000000000000) (80406934851122145999187/1000000000000000000000000) (20101733712780536499797/250000000000000000000000))+max (((34907951/25000000)-3/2)*(thetaIntegralLower (124/45) 40 (4006152546419340871/10000000000000000000) (3649053244389207/2500000000000000))) (((34907951/25000000)-3/2)*(thetaIntegralUpper (124/45) 40 (2003076273208293593/5000000000000000000) (3649053244393159/2500000000000000)))+max ((5/2-(34907951/25000000))*(thetaIntegralLower (124/45) 40 (517902952576162287/2500000000000000000) (2003076273208293593/5000000000000000000))) ((5/2-(34907951/25000000))*(thetaIntegralUpper (124/45) 40 (129475738143605041/625000000000000000) (4006152546419340871/10000000000000000000)))+3/2*(3649053244393159/2500000000000000)-4*(2003076273208293593/5000000000000000000)+5/2*(517902952576162287/2500000000000000000) < (34906425215921/250000000000000)
  norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

def rightZ12 : ℝ × ℝ := ((533900301066799/10000000000000000),(533900301068001/10000000000000000))
def rightZ23 : ℝ × ℝ := ((445184153171/50000000000000),(89036830634801/10000000000000000))

theorem right_coupling_gt : (27925140172737/200000000000000) < couplingLo (69815903/50000000) 40 rightZ12 rightZ23 right_gamma right_a right_beta := by
  change (27925140172737/200000000000000) < -(533900301068001/10000000000000000)*(durationUpper (124/45) 40 (2003076321896472631/5000000000000000000) (1459621319831139/1000000000000000) (80406940236503364626023/1000000000000000000000000) (10050867529562920578253/125000000000000000000000) (2835130085840175896595751/1000000000000000000000000) (354391260730021987074469/125000000000000000000000))+(445184153171/50000000000000)*(durationLower (124/45) 40 (2071611891705969527/10000000000000000000) (2003076321896472631/5000000000000000000) (3265801687927026164853/250000000000000000000000) (13063206751708104659413/1000000000000000000000000) (80406940236503364626023/1000000000000000000000000) (10050867529562920578253/125000000000000000000000))+min (((69815903/50000000)-3/2)*(thetaIntegralLower (124/45) 40 (4006152643795698947/10000000000000000000) (7298106599147791/5000000000000000))) (((69815903/50000000)-3/2)*(thetaIntegralUpper (124/45) 40 (2003076321896472631/5000000000000000000) (1459621319831139/1000000000000000)))+min ((5/2-(69815903/50000000))*(thetaIntegralLower (124/45) 40 (2071611891705969527/10000000000000000000) (2003076321896472631/5000000000000000000))) ((5/2-(69815903/50000000))*(thetaIntegralUpper (124/45) 40 (517902972924750259/2500000000000000000) (4006152643795698947/10000000000000000000)))+3/2*(7298106599147791/5000000000000000)-4*(4006152643795698947/10000000000000000000)+5/2*(517902972924750259/2500000000000000000)
  norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

end ItoPort.Shape124ContactNumbers
