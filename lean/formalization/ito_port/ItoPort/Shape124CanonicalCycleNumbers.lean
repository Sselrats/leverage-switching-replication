import ItoPort.Shape124CanonicalHighBoxes
import ItoPort.NormalizedContactSlopes
import ItoPort.RationalGammaNormalization
import ItoPort.CanonicalEntryClock

/-! Exact scale-duration bounds for the canonical improving-cycle point.
The stochastic identification of entryJump as an actual cycle mean is a
separate theorem; no hitting-time or renewal conclusion is assumed here. -/
noncomputable section
namespace ItoPort.Shape124CanonicalCycleNumbers
open Switching Set Shape124CanonicalHighBoxes RationalPairQuadrature
open NormalizedCouplingBounds NormalizedContactSlopes
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

def Jgz : ℝ×ℝ := ((206169508387/10000000000),(206169508439/10000000000))

theorem Jgz_finite : Jgz.1 ≤ durationLo 40 pair23.lower pair23.upper ∧ durationHi 40 pair23.lower pair23.upper ≤ Jgz.2 := by
  constructor
  · change (206169508387/10000000000)≤durationLower (124/45) 40 (60504592709897/250000000000000) (923597800120321/1000000000000000) (10026049758267644689409/500000000000000000000000) (20052099516535289378819/1000000000000000000000000) (200828892805995596993309/250000000000000000000000) (803315571223982387973237/1000000000000000000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]
  · change durationUpper (124/45) 40 (24201837079191/100000000000000) (230899450038297/250000000000000) (20052099505650031586091/1000000000000000000000000) (5013024876412507896523/250000000000000000000000) (50207223206422156723851/62500000000000000000000) (803315571302754507581617/1000000000000000000000000)≤(206169508439/10000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]

theorem Jgz_bounds {a b : ℝ} (ha : a ∈ Icc pair23.lower.lower.x pair23.lower.upper.x)
    (hb : b ∈ Icc pair23.upper.lower.x pair23.upper.upper.x) : J (124/45) a b ∈ Icc Jgz.1 Jgz.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 pair23.lower pair23.upper ha hb (by change (60504592709897/250000000000000)≤(923597800120321/1000000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(230899450038297/250000000000000)/(40+1)≤1/2; norm_num)
  exact ⟨Jgz_finite.1.trans h.1,h.2.trans Jgz_finite.2⟩

def Jab : ℝ×ℝ := ((207520078761/10000000000),(103760039389/5000000000))

theorem Jab_finite : Jab.1 ≤ durationLo 40 pair13.lower pair12.upper ∧ durationHi 40 pair13.lower pair12.upper ≤ Jab.2 := by
  constructor
  · change (207520078761/10000000000)≤durationLower (124/45) 40 (225549250927807/500000000000000) (782696294283583/500000000000000) (111513024112366388332497/1000000000000000000000000) (55756512056183194166249/500000000000000000000000) (859478961987205771142017/250000000000000000000000) (3437915847948823084568069/1000000000000000000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]
  · change durationUpper (124/45) 40 (451098501855481/1000000000000000) (12229629598753/7812500000000) (6969564007017236942579/62500000000000000000000) (22302604822455158216253/200000000000000000000000) (3437915848391920280562643/1000000000000000000000000) (859478962097980070140661/250000000000000000000000)≤(103760039389/5000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]

theorem Jab_bounds {a b : ℝ} (ha : a ∈ Icc pair13.lower.lower.x pair13.lower.upper.x)
    (hb : b ∈ Icc pair12.upper.lower.x pair12.upper.upper.x) : J (124/45) a b ∈ Icc Jab.1 Jab.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 pair13.lower pair12.upper ha hb (by change (225549250927807/500000000000000)≤(782696294283583/500000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(12229629598753/7812500000000)/(40+1)≤1/2; norm_num)
  exact ⟨Jab_finite.1.trans h.1,h.2.trans Jab_finite.2⟩

def Jgb : ℝ×ℝ := ((79635030893/2500000000),(63708024727/2000000000))

theorem Jgb_finite : Jgb.1 ≤ durationLo 40 pair23.lower pair12.upper ∧ durationHi 40 pair23.lower pair12.upper ≤ Jgb.2 := by
  constructor
  · change (79635030893/2500000000)≤durationLower (124/45) 40 (60504592709897/250000000000000) (782696294283583/500000000000000) (10026049758267644689409/500000000000000000000000) (20052099516535289378819/1000000000000000000000000) (859478961987205771142017/250000000000000000000000) (3437915847948823084568069/1000000000000000000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]
  · change durationUpper (124/45) 40 (24201837079191/100000000000000) (12229629598753/7812500000000) (20052099505650031586091/1000000000000000000000000) (5013024876412507896523/250000000000000000000000) (3437915848391920280562643/1000000000000000000000000) (859478962097980070140661/250000000000000000000000)≤(63708024727/2000000000)
    norm_num [durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,RationalScaleBounds.rationalPrimitive,Finset.sum_range_succ,Nat.factorial_succ]

theorem Jgb_bounds {a b : ℝ} (ha : a ∈ Icc pair23.lower.lower.x pair23.lower.upper.x)
    (hb : b ∈ Icc pair12.upper.lower.x pair12.upper.upper.x) : J (124/45) a b ∈ Icc Jgb.1 Jgb.2 := by
  have h := NormalizedCouplingBounds.duration_bounds (by norm_num : (1:ℝ)<124/45)
    40 pair23.lower pair12.upper ha hb (by change (60504592709897/250000000000000)≤(782696294283583/500000000000000); norm_num)
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(12229629598753/7812500000000)/(40+1)≤1/2; norm_num)
  exact ⟨Jgb_finite.1.trans h.1,h.2.trans Jgb_finite.2⟩

theorem entryJump_bounds {gamma a zeta beta : ℝ}
    (hg : gamma ∈ Icc pair23.lower.lower.x pair23.lower.upper.x)
    (ha : a ∈ Icc pair13.lower.lower.x pair13.lower.upper.x)
    (hz : zeta ∈ Icc pair23.upper.lower.x pair23.upper.upper.x)
    (hb : beta ∈ Icc pair12.upper.lower.x pair12.upper.upper.x) :
    CanonicalEntryClock.entryJump (124/45) gamma a zeta beta ∈
      Ioo (3661597/1000000) (1830799/500000) := by
  have hF : (1:ℝ)<124/45 := by norm_num
  have hgp := pair23.lower.lower.positive.trans_le hg.1
  have hap := pair13.lower.lower.positive.trans_le ha.1
  have hzp := pair23.upper.lower.positive.trans_le hz.1
  have hbp := pair12.upper.lower.positive.trans_le hb.1
  have hjgz := Jgz_bounds hg hz
  have hjab := Jab_bounds ha hb
  have hjgb := Jgb_bounds hg hb
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale (124/45) ∧ NormalizedPairArea.qScale (124/45) ≤ _ at hq
  have hqpos := NormalizedPairArea.qScale_pos hF
  have hjpos : 0 < J (124/45) gamma beta := lt_of_lt_of_le (by norm_num [Jgb]) hjgb.1
  have he : CanonicalEntryClock.entryJump (124/45) gamma a zeta beta =
      J (124/45) a beta*J (124/45) gamma zeta /
        (NormalizedPairArea.qScale (124/45)*J (124/45) gamma beta) := by
    rw [CanonicalEntryClock.entryJump,CanonicalEntryClock.coefficient,
      E_sub_eq hF hap hbp,E_sub_eq hF hgp hbp,E_sub_eq hF hgp hzp]
    field_simp [hqpos.ne',hjpos.ne']
  rw [he]
  have hdpos := mul_pos hqpos hjpos
  have hnL := mul_le_mul hjab.1 hjgz.1 (by norm_num [Jgz])
    ((by norm_num [Jab] : (0:ℝ)≤Jab.1).trans hjab.1)
  have hnU := mul_le_mul hjab.2 hjgz.2 ((by norm_num [Jgz] : (0:ℝ)≤Jgz.1).trans hjgz.1)
    (by norm_num [Jab])
  have hdL := mul_le_mul hq.1 hjgb.1 (by norm_num [Jgb]) hqpos.le
  have hdU := mul_le_mul hq.2 hjgb.2 hjpos.le (by norm_num)
  constructor
  · apply (lt_div_iff₀ hdpos).mpr
    norm_num [Jab,Jgz,Jgb] at hnL hdU
    nlinarith
  · apply (div_lt_iff₀ hdpos).mpr
    norm_num [Jab,Jgz,Jgb] at hnU hdL
    nlinarith

end ItoPort.Shape124CanonicalCycleNumbers
