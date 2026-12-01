import ItoPort.Shape124PreciseContactBoxes
import ItoPort.NormalizedContactSlopes
import ItoPort.RationalGammaNormalization

/-! Exact finite arithmetic for the premium-contact enclosure. The decimal
rounding below is outward rounding proved from finite rational series; no
floating-point evaluation is used by any theorem. -/
noncomputable section
namespace ItoPort.Shape124PreciseContactNumbers
open Switching Set Shape124PreciseContactBoxes RationalPairQuadrature NormalizedCouplingBounds
open NormalizedContactSlopes
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

def Tabeta : ℝ × ℝ := ((262902249680599/100000000000000), (8215695307733/3125000000000))

theorem Tabeta_finite : Tabeta.1 ≤ thetaLo 40 whole_a whole_beta ∧
    thetaHi 40 whole_a whole_beta ≤ Tabeta.2 := by
  constructor
  · change (262902249680599/100000000000000) ≤ thetaIntegralLower (124/45) 40 (4006152580014994683/10000000000000000000) (2919242609962316739/2000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (4006152579185506047/10000000000000000000) (14596213053401573469/10000000000000000000) ≤ (8215695307733/3125000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tabeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    A (124/45) a b ∈ Icc Tabeta.1 Tabeta.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_beta ha hb
    (by change (4006152580014994683/10000000000000000000) ≤ (2919242609962316739/2000000000000000000); norm_num)
    (by change (124/45:ℝ)*(14596213053401573469/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tabeta_finite.1.trans h.1, h.2.trans Tabeta_finite.2⟩

def Tga : ℝ × ℝ := ((4916900217119/20000000000000), (12292250552891/50000000000000))

theorem Tga_finite : Tga.1 ≤ thetaLo 40 whole_gamma whole_a ∧
    thetaHi 40 whole_gamma whole_a ≤ Tga.2 := by
  constructor
  · change (4916900217119/20000000000000) ≤ thetaIntegralLower (124/45) 40 (1035805919238217277/5000000000000000000) (4006152579185506047/10000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (1035805918864681291/5000000000000000000) (4006152580014994683/10000000000000000000) ≤ (12292250552891/50000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tga_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_a.lower.x whole_a.upper.x) :
    A (124/45) a b ∈ Icc Tga.1 Tga.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_a ha hb
    (by change (1035805919238217277/5000000000000000000) ≤ (4006152579185506047/10000000000000000000); norm_num)
    (by change (124/45:ℝ)*(4006152580014994683/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tga_finite.1.trans h.1, h.2.trans Tga_finite.2⟩

def Tgz : ℝ × ℝ := ((20616087452383/20000000000000), (20616087456699/20000000000000))

theorem Tgz_finite : Tgz.1 ≤ thetaLo 40 whole_gamma whole_zeta ∧
    thetaHi 40 whole_gamma whole_zeta ≤ Tgz.2 := by
  constructor
  · change (20616087452383/20000000000000) ≤ thetaIntegralLower (124/45) 40 (1035805919238217277/5000000000000000000) (4289186123921744701/5000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (1035805918864681291/5000000000000000000) (857837224844424223/1000000000000000000) ≤ (20616087456699/20000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tgz_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_zeta.lower.x whole_zeta.upper.x) :
    A (124/45) a b ∈ Icc Tgz.1 Tgz.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_zeta ha hb
    (by change (1035805919238217277/5000000000000000000) ≤ (4289186123921744701/5000000000000000000); norm_num)
    (by change (124/45:ℝ)*(857837224844424223/1000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tgz_finite.1.trans h.1, h.2.trans Tgz_finite.2⟩

def Jgz : ℝ × ℝ := ((2355862505290159/100000000000000), (2355862506399721/100000000000000))

theorem Jgz_finite : Jgz.1 ≤ durationLo 40 whole_gamma whole_zeta ∧
    durationHi 40 whole_gamma whole_zeta ≤ Jgz.2 := by
  constructor
  · change (2355862505290159/100000000000000) ≤ durationLower (124/45) 40 (1035805919238217277/5000000000000000000) (4289186123921744701/5000000000000000000) (408225182087190277343/31250000000000000000000) (13063205826790088874977/1000000000000000000000000) (131076086038763246805333/200000000000000000000000) (327690215096908117013333/500000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (1035805918864681291/5000000000000000000) (857837224844424223/1000000000000000000) (6531602906904471952329/500000000000000000000000) (13063205813808943904659/1000000000000000000000000) (65538043032028799813933/100000000000000000000000) (655380430320287998139331/1000000000000000000000000) ≤ (2355862506399721/100000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jgz_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_zeta.lower.x whole_zeta.upper.x) :
    J (124/45) a b ∈ Icc Jgz.1 Jgz.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_zeta ha hb
    (by change (1035805919238217277/5000000000000000000) ≤ (4289186123921744701/5000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(857837224844424223/1000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jgz_finite.1.trans h.1, h.2.trans Jgz_finite.2⟩

def Jgbeta : ℝ × ℝ := ((1683159340530069/50000000000000), (210394917673689/6250000000000))

theorem Jgbeta_finite : Jgbeta.1 ≤ durationLo 40 whole_gamma whole_beta ∧
    durationHi 40 whole_gamma whole_beta ≤ Jgbeta.2 := by
  constructor
  · change (1683159340530069/50000000000000) ≤ durationLower (124/45) 40 (1035805919238217277/5000000000000000000) (2919242609962316739/2000000000000000000) (408225182087190277343/31250000000000000000000) (13063205826790088874977/1000000000000000000000000) (56702600127166957012403/20000000000000000000000) (2835130006358347850620151/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (1035805918864681291/5000000000000000000) (14596213053401573469/10000000000000000000) (6531602906904471952329/500000000000000000000000) (13063205813808943904659/1000000000000000000000000) (141756500413991237513419/50000000000000000000000) (2835130008279824750268381/1000000000000000000000000) ≤ (210394917673689/6250000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jgbeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_gamma.lower.x whole_gamma.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    J (124/45) a b ∈ Icc Jgbeta.1 Jgbeta.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_gamma whole_beta ha hb
    (by change (1035805919238217277/5000000000000000000) ≤ (2919242609962316739/2000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(14596213053401573469/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jgbeta_finite.1.trans h.1, h.2.trans Jgbeta_finite.2⟩

def Jabeta : ℝ × ℝ := ((81146363526469/4000000000000), (2028659089179633/100000000000000))

theorem Jabeta_finite : Jabeta.1 ≤ durationLo 40 whole_a whole_beta ∧
    durationHi 40 whole_a whole_beta ≤ Jabeta.2 := by
  constructor
  · change (81146363526469/4000000000000) ≤ durationLower (124/45) 40 (4006152580014994683/10000000000000000000) (2919242609962316739/2000000000000000000) (40203468354587998057451/500000000000000000000000) (80406936709175996114903/1000000000000000000000000) (56702600127166957012403/20000000000000000000000) (2835130006358347850620151/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (4006152579185506047/10000000000000000000) (14596213053401573469/10000000000000000000) (80406936663299985681031/1000000000000000000000000) (10050867082912498210129/125000000000000000000000) (141756500413991237513419/50000000000000000000000) (2835130008279824750268381/1000000000000000000000000) ≤ (2028659089179633/100000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jabeta_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_beta.lower.x whole_beta.upper.x) :
    J (124/45) a b ∈ Icc Jabeta.1 Jabeta.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_beta ha hb
    (by change (4006152580014994683/10000000000000000000) ≤ (2919242609962316739/2000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(14596213053401573469/10000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Jabeta_finite.1.trans h.1, h.2.trans Jabeta_finite.2⟩

def Tab : ℝ × ℝ := ((28123959685377/25000000000000), (28123959694957/25000000000000))

theorem Tab_finite : Tab.1 ≤ thetaLo 40 whole_a whole_b ∧
    thetaHi 40 whole_a whole_b ≤ Tab.2 := by
  constructor
  · change (28123959685377/25000000000000) ≤ thetaIntegralLower (124/45) 40 (4006152580014994683/10000000000000000000) (10049434558165951111/10000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change thetaIntegralUpper (124/45) 40 (4006152579185506047/10000000000000000000) (2009886911848193807/2000000000000000000) ≤ (28123959694957/25000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Tab_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_b.lower.x whole_b.upper.x) :
    A (124/45) a b ∈ Icc Tab.1 Tab.2 := by
  have h := NormalizedCouplingBounds.theta_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_b ha hb
    (by change (4006152580014994683/10000000000000000000) ≤ (10049434558165951111/10000000000000000000); norm_num)
    (by change (124/45:ℝ)*(2009886911848193807/2000000000000000000)/(40+1) ≤ 1/2; norm_num)
  exact ⟨Tab_finite.1.trans h.1, h.2.trans Tab_finite.2⟩

def Jab : ℝ × ℝ := ((625927743249599/50000000000000), (1251855486979433/100000000000000))

theorem Jab_finite : Jab.1 ≤ durationLo 40 whole_a whole_b ∧
    durationHi 40 whole_a whole_b ≤ Jab.2 := by
  constructor
  · change (625927743249599/50000000000000) ≤ durationLower (124/45) 40 (4006152580014994683/10000000000000000000) (10049434558165951111/10000000000000000000) (40203468354587998057451/500000000000000000000000) (80406936709175996114903/1000000000000000000000000) (253420287476731928434249/250000000000000000000000) (1013681149906927713736997/1000000000000000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  · change durationUpper (124/45) 40 (4006152579185506047/10000000000000000000) (2009886911848193807/2000000000000000000) (80406936663299985681031/1000000000000000000000000) (10050867082912498210129/125000000000000000000000) (1013681150205730484947811/1000000000000000000000000) (253420287551432621236953/250000000000000000000000) ≤ (1251855486979433/100000000000000)
    norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

theorem Jab_bounds {a b : ℝ}
    (ha : a ∈ Icc whole_a.lower.x whole_a.upper.x)
    (hb : b ∈ Icc whole_b.lower.x whole_b.upper.x) :
    J (124/45) a b ∈ Icc Jab.1 Jab.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 whole_a whole_b ha hb
    (by change (4006152580014994683/10000000000000000000) ≤ (10049434558165951111/10000000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(2009886911848193807/2000000000000000000)/(40+1) ≤ 1/2; norm_num)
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

def leftZ12 : ℝ × ℝ := ((66737535380367/1250000000000000),(10678005660859/200000000000000))
def leftZ23 : ℝ × ℝ := ((17807364966863/2000000000000000),(44518412417161/5000000000000000))

theorem left_coupling_lt : couplingHi (174539755843/125000000000) 40 leftZ12 leftZ23 left_gamma left_a left_beta < (34906425215921/250000000000000) := by
  change -(66737535380367/1250000000000000)*(durationLower (124/45) 40 (1001538144813214283/2500000000000000000) (14596213051998732469/10000000000000000000) (80406936667024930114961/1000000000000000000000000) (40203468333512465057481/500000000000000000000000) (141756500376448977710119/50000000000000000000000) (2835130007528979554202381/1000000000000000000000000))+(44518412417161/5000000000000000)*(durationUpper (124/45) 40 (2071611837749427557/10000000000000000000) (1001538144813214283/2500000000000000000) (6531602907078796755683/500000000000000000000000) (13063205814157593511367/1000000000000000000000000) (80406936667024930114961/1000000000000000000000000) (40203468333512465057481/500000000000000000000000))+max (((174539755843/125000000000)-3/2)*(thetaIntegralLower (124/45) 40 (1001538144813214283/2500000000000000000) (14596213051998732469/10000000000000000000))) (((174539755843/125000000000)-3/2)*(thetaIntegralUpper (124/45) 40 (125192268101650783/312500000000000000) (2919242610399783311/2000000000000000000)))+max ((5/2-(174539755843/125000000000))*(thetaIntegralLower (124/45) 40 (517902959437377181/2500000000000000000) (125192268101650783/312500000000000000))) ((5/2-(174539755843/125000000000))*(thetaIntegralUpper (124/45) 40 (2071611837749427557/10000000000000000000) (1001538144813214283/2500000000000000000)))+3/2*(2919242610399783311/2000000000000000000)-4*(125192268101650783/312500000000000000)+5/2*(517902959437377181/2500000000000000000) < (34906425215921/250000000000000)
  norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

def rightZ12 : ℝ × ℝ := ((53390028307013/1000000000000000),(8342191922971/156250000000000))
def rightZ23 : ℝ × ℝ := ((44518412421533/5000000000000000),(89036824843073/10000000000000000))

theorem right_coupling_gt : (27925140172737/200000000000000) < couplingLo (349079511691/250000000000) 40 rightZ12 rightZ23 right_gamma right_a right_beta := by
  change (27925140172737/200000000000000) < -(8342191922971/156250000000000)*(durationUpper (124/45) 40 (4006152579350200041/10000000000000000000) (3649053263054914813/2500000000000000000) (20101734168102153411363/250000000000000000000000) (80406936672408613645453/1000000000000000000000000) (567026001529445321384661/200000000000000000000000) (1417565003823613303461653/500000000000000000000000))+(44518412421533/5000000000000000)*(durationLower (124/45) 40 (414322367566182009/2000000000000000000) (4006152579350200041/10000000000000000000) (522528232622937426559/40000000000000000000000) (1632900726946679457997/125000000000000000000000) (20101734168102153411363/250000000000000000000000) (80406936672408613645453/1000000000000000000000000))+min (((349079511691/250000000000)-3/2)*(thetaIntegralLower (124/45) 40 (1001538144837558029/2500000000000000000) (7298106526109737583/5000000000000000000))) (((349079511691/250000000000)-3/2)*(thetaIntegralUpper (124/45) 40 (4006152579350200041/10000000000000000000) (3649053263054914813/2500000000000000000)))+min ((5/2-(349079511691/250000000000))*(thetaIntegralLower (124/45) 40 (414322367566182009/2000000000000000000) (4006152579350200041/10000000000000000000))) ((5/2-(349079511691/250000000000))*(thetaIntegralUpper (124/45) 40 (1035805918915414439/5000000000000000000) (1001538144837558029/2500000000000000000)))+3/2*(7298106526109737583/5000000000000000000)-4*(1001538144837558029/2500000000000000000)+5/2*(1035805918915414439/5000000000000000000)
  norm_num [durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]

end ItoPort.Shape124PreciseContactNumbers
