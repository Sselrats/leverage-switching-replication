import ItoPort.RationalThetaBounds
import ItoPort.RationalScaleBounds

/-!
# Rational endpoint certificates for normalized pair quadrature

Finite Taylor sums and enclosures of the single endpoint power x^F enclose
actual curve values and signed band areas. All real-power inputs can be
proved by integer arithmetic using RationalPowerBounds. No root, optimal
value, or numerical integral is an assumption. The Gamma factor cancels.
-/

noncomputable section
namespace ItoPort.RationalPairQuadrature
open Switching Set MeasureTheory
open scoped BigOperators Nat

theorem constant_mul_bounds {l x u : ℝ} (c : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (c*l) (c*u) ≤ c*x ∧ c*x ≤ max (c*l) (c*u) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hc),
      (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)⟩

def fluxLower (F : ℝ) (N : ℕ) (x pL : ℝ) := pL / RationalPowerBounds.expUpper N (F*x)
def fluxUpper (F : ℝ) (N : ℕ) (x pU : ℝ) := pU / RationalPowerBounds.expLower N (F*x)

theorem flux_bounds {F x pL pU : ℝ} (hF : 0 ≤ F) (N : ℕ) (hx : 0 < x)
    (_hpL : 0 ≤ pL) (hp : x^F ∈ Icc pL pU)
    (heL : 0 < RationalPowerBounds.expLower N (F*x))
    (hratio : F*x/((N:ℝ)+1) ≤ 1/2) :
    NormalizedPairArea.flux F x ∈ Icc (fluxLower F N x pL) (fluxUpper F N x pU) := by
  have he := RationalPowerBounds.exp_bounds N (mul_nonneg hF hx.le) hratio
  have hEq : NormalizedPairArea.flux F x = x^F / Real.exp (F*x) := by
    unfold NormalizedPairArea.flux
    rw [show -F*x = -(F*x) by ring, Real.exp_neg]
    rfl
  rw [hEq]
  exact ⟨div_le_div₀ (Real.rpow_nonneg hx.le F) hp.1 (Real.exp_pos _) he.2,
    div_le_div₀ ((Real.rpow_nonneg hx.le F).trans hp.2) hp.2 heL he.1⟩

def coefficientLower (F eta i j : ℝ) (N : ℕ) (x : ℝ) :=
  (j-i) * (min ((eta-(i+j)/2)*RationalThetaBounds.poly F N x)
    ((eta-(i+j)/2)*(RationalThetaBounds.poly F N x+2*RationalThetaBounds.term F N x))+(i+j)/2)
def coefficientUpper (F eta i j : ℝ) (N : ℕ) (x : ℝ) :=
  (j-i) * (max ((eta-(i+j)/2)*RationalThetaBounds.poly F N x)
    ((eta-(i+j)/2)*(RationalThetaBounds.poly F N x+2*RationalThetaBounds.term F N x))+(i+j)/2)
def curveLower (F eta i j : ℝ) (N : ℕ) (x pL : ℝ) :=
  fluxLower F N x pL * coefficientLower F eta i j N x
def curveUpper (F eta i j : ℝ) (N : ℕ) (x pU : ℝ) :=
  fluxUpper F N x pU * coefficientUpper F eta i j N x

theorem curve_bounds {F eta i j x pL pU : ℝ} (hF : 1 < F) (N : ℕ)
    (hij : i ≤ j) (hx : 0 < x) (hpL : 0 ≤ pL) (hp : x^F ∈ Icc pL pU)
    (heL : 0 < RationalPowerBounds.expLower N (F*x))
    (hratio : F*x/((N:ℝ)+1) ≤ 1/2)
    (hcoef : 0 ≤ coefficientLower F eta i j N x) :
    NormalizedPairArea.curve F eta i j x ∈
      Icc (curveLower F eta i j N x pL) (curveUpper F eta i j N x pU) := by
  have hq := flux_bounds (ThetaKernel.parameter_pos hF).le N hx hpL hp heL hratio
  have ht := constant_mul_bounds (eta-(i+j)/2)
    (RationalThetaBounds.poly_le_theta hF N hx.le)
    (RationalThetaBounds.theta_le_poly_add hF N hx.le hratio)
  have hl : coefficientLower F eta i j N x ≤
      (j-i)*((eta-(i+j)/2)*ThetaKernel.theta F x+(i+j)/2) :=
    mul_le_mul_of_nonneg_left (add_le_add ht.1 le_rfl) (sub_nonneg.mpr hij)
  have hu : (j-i)*((eta-(i+j)/2)*ThetaKernel.theta F x+(i+j)/2) ≤
      coefficientUpper F eta i j N x :=
    mul_le_mul_of_nonneg_left (add_le_add ht.2 le_rfl) (sub_nonneg.mpr hij)
  have hqU : 0 ≤ fluxUpper F N x pU := (NormalizedPairArea.flux_pos hx).le.trans hq.2
  exact ⟨mul_le_mul hq.1 hl hcoef (NormalizedPairArea.flux_pos hx).le,
    mul_le_mul hq.2 hu (hcoef.trans hl) hqU⟩

def primitiveLower (F : ℝ) (N : ℕ) (x pL pU : ℝ) :=
  min (RationalScaleBounds.rationalPrimitive F N x * (x/pU))
    (RationalScaleBounds.rationalPrimitive F N x * (x/pL))
def primitiveUpper (F : ℝ) (N : ℕ) (x pL pU : ℝ) :=
  max (RationalScaleBounds.rationalPrimitive F N x * (x/pU))
    (RationalScaleBounds.rationalPrimitive F N x * (x/pL))
def tailPrimitiveLower (F : ℝ) (N : ℕ) (x pL pU : ℝ) :=
  min (((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) * (x/pU))
    (((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) * (x/pL))
def tailPrimitiveUpper (F : ℝ) (N : ℕ) (x pL pU : ℝ) :=
  max (((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) * (x/pU))
    (((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) * (x/pL))

private theorem endpoint_factor_bounds {F x pL pU : ℝ} (hx : 0 < x)
    (hpL : 0 < pL) (hp : x^F ∈ Icc pL pU) :
    x^(1-F) ∈ Icc (x/pU) (x/pL) := by
  rw [Real.rpow_sub hx, Real.rpow_one]
  exact ⟨div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx F) hp.2,
    div_le_div_of_nonneg_left hx.le hpL hp.1⟩

theorem primitive_bounds {F x pL pU : ℝ} (N : ℕ) (hx : 0 < x)
    (hpL : 0 < pL) (hp : x^F ∈ Icc pL pU) :
    RationalScaleBounds.primitive F N x ∈
      Icc (primitiveLower F N x pL pU) (primitiveUpper F N x pL pU) := by
  have hf := endpoint_factor_bounds hx hpL hp
  have h := constant_mul_bounds (RationalScaleBounds.rationalPrimitive F N x) hf.1 hf.2
  rw [RationalScaleBounds.primitive_eq hx N, mul_comm]
  exact h

theorem tailPrimitive_bounds {F x pL pU : ℝ} (N : ℕ) (hx : 0 < x)
    (hpL : 0 < pL) (hp : x^F ∈ Icc pL pU) :
    RationalScaleBounds.primitiveTerm F N x ∈
      Icc (tailPrimitiveLower F N x pL pU) (tailPrimitiveUpper F N x pL pU) := by
  have hf := endpoint_factor_bounds hx hpL hp
  have h := constant_mul_bounds ((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) hf.1 hf.2
  have he : RationalScaleBounds.primitiveTerm F N x =
      ((F*x)^N/((N ! : ℝ)*((N:ℝ)+1-F))) * x^(1-F) := by
    unfold RationalScaleBounds.primitiveTerm
    rw [show (N:ℝ)+1-F=(N:ℝ)+(1-F) by ring, Real.rpow_add hx, Real.rpow_natCast, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact h

def durationLower (F : ℝ) (N : ℕ) (a b aL aU bL bU : ℝ) :=
  primitiveLower F N b bL bU - primitiveUpper F N a aL aU
def durationUpper (F : ℝ) (N : ℕ) (a b aL aU bL bU : ℝ) :=
  primitiveUpper F N b bL bU - primitiveLower F N a aL aU +
    2*(tailPrimitiveUpper F N b bL bU-tailPrimitiveLower F N a aL aU)

theorem duration_bounds {F a b aL aU bL bU : ℝ} (hF : 0 ≤ F) (N : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (haL : 0 < aL) (hbL : 0 < bL)
    (hpa : a^F ∈ Icc aL aU) (hpb : b^F ∈ Icc bL bU)
    (hden : ∀ n : ℕ, (n:ℝ)+1-F ≠ 0) (hratio : F*b/((N:ℝ)+1) ≤ 1/2) :
    (∫x in a..b, RationalScaleBounds.integrand F x) ∈
      Icc (durationLower F N a b aL aU bL bU) (durationUpper F N a b aL aU bL bU) := by
  have he := RationalScaleBounds.integral_bounds hF N ha hab hden hratio
  have hpa' := primitive_bounds N ha haL hpa
  have hpb' := primitive_bounds N (ha.trans_le hab) hbL hpb
  have hta := tailPrimitive_bounds N ha haL hpa
  have htb := tailPrimitive_bounds N (ha.trans_le hab) hbL hpb
  constructor <;> dsimp [durationLower, durationUpper, RationalScaleBounds.lower,
    RationalScaleBounds.upper] at * <;> linarith [he.1, he.2, hpa'.1, hpa'.2, hpb'.1,
      hpb'.2, hta.1, hta.2, htb.1, htb.2]

def thetaIntegralLower (F : ℝ) (N : ℕ) (a b : ℝ) :=
  RationalThetaBounds.primitive F N b -
    (RationalThetaBounds.primitive F N a+2*RationalThetaBounds.primitiveTerm F N a)
def thetaIntegralUpper (F : ℝ) (N : ℕ) (a b : ℝ) :=
  RationalThetaBounds.primitive F N b+2*RationalThetaBounds.primitiveTerm F N b -
    RationalThetaBounds.primitive F N a

theorem thetaIntegral_bounds {F a b : ℝ} (hF : 1 < F) (N : ℕ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hratio : F*b/((N:ℝ)+1) ≤ 1/2) :
    (∫x in a..b, ThetaKernel.theta F x) ∈
      Icc (thetaIntegralLower F N a b) (thetaIntegralUpper F N a b) := by
  have hra : F*a/((N:ℝ)+1) ≤ 1/2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab
      (ThetaKernel.parameter_pos hF).le) (by positivity)).trans hratio
  have hal := RationalThetaBounds.primitive_le_integral_theta hF N ha
  have hau := RationalThetaBounds.integral_theta_le_primitive_add hF N ha hra
  have hbl := RationalThetaBounds.primitive_le_integral_theta hF N (ha.trans hab)
  have hbu := RationalThetaBounds.integral_theta_le_primitive_add hF N (ha.trans hab) hratio
  have hi := ThetaKernel.theta_continuous hF
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 a) (hi.intervalIntegrable a b)] at hbl hbu
  constructor <;> dsimp [thetaIntegralLower, thetaIntegralUpper] <;> linarith


/-- Exact signed-band formula; the intervention cost remains unscaled. -/
theorem bandArea_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b)
    (eta i j z : ℝ) :
    PairArea.bandArea F eta i j a b (NormalizedPairArea.gain F eta i z) =
      (-z)*(∫x in a..b, RationalScaleBounds.integrand F x) +
      ((j-i)*(eta-(i+j)/2))*(∫x in a..b, ThetaKernel.theta F x) +
      (j-i)*((i+j)/2)*(b-a) := by
  have hi : IntervalIntegrable (RationalScaleBounds.integrand F) volume a b :=
    ((RationalScaleBounds.integrand_continuousOn F).mono
      (fun _ hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have ht := (ThetaKernel.theta_continuous hF).intervalIntegrable (μ := volume) a b
  rw [NormalizedPairArea.bandArea_eq hF ha (ha.trans_le hab)]
  calc
    _ = ∫x in a..b, (-z)*RationalScaleBounds.integrand F x +
        ((j-i)*(eta-(i+j)/2))*ThetaKernel.theta F x+(j-i)*((i+j)/2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 := ha.trans_le ((uIcc_of_le hab ▸ hx).1)
      dsimp only
      rw [RationalScaleBounds.integrand_eq_reciprocal hx0]
      unfold NormalizedPairArea.curve
      field_simp [(NormalizedPairArea.flux_pos (F := F) hx0).ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi.const_mul _).add (ht.const_mul _))
        intervalIntegrable_const,
        intervalIntegral.integral_add (hi.const_mul _) (ht.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

def areaLower (F eta i j z : ℝ) (N : ℕ) (a b aL aU bL bU : ℝ) :=
  min ((-z)*durationLower F N a b aL aU bL bU)
    ((-z)*durationUpper F N a b aL aU bL bU) +
  min (((j-i)*(eta-(i+j)/2))*thetaIntegralLower F N a b)
    (((j-i)*(eta-(i+j)/2))*thetaIntegralUpper F N a b) +
  (j-i)*((i+j)/2)*(b-a)
def areaUpper (F eta i j z : ℝ) (N : ℕ) (a b aL aU bL bU : ℝ) :=
  max ((-z)*durationLower F N a b aL aU bL bU)
    ((-z)*durationUpper F N a b aL aU bL bU) +
  max (((j-i)*(eta-(i+j)/2))*thetaIntegralLower F N a b)
    (((j-i)*(eta-(i+j)/2))*thetaIntegralUpper F N a b) +
  (j-i)*((i+j)/2)*(b-a)

theorem bandArea_bounds {F a b aL aU bL bU : ℝ} (hF : 1 < F)
    (eta i j z : ℝ) (N : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (haL : 0 < aL) (hbL : 0 < bL)
    (hpa : a^F ∈ Icc aL aU) (hpb : b^F ∈ Icc bL bU)
    (hden : ∀ n : ℕ, (n:ℝ)+1-F ≠ 0) (hratio : F*b/((N:ℝ)+1) ≤ 1/2) :
    PairArea.bandArea F eta i j a b (NormalizedPairArea.gain F eta i z) ∈
      Icc (areaLower F eta i j z N a b aL aU bL bU)
        (areaUpper F eta i j z N a b aL aU bL bU) := by
  have he := duration_bounds (ThetaKernel.parameter_pos hF).le N ha hab haL hbL hpa hpb hden hratio
  have ht := thetaIntegral_bounds hF N ha.le hab hratio
  have hE := constant_mul_bounds (-z) he.1 he.2
  have hT := constant_mul_bounds ((j-i)*(eta-(i+j)/2)) ht.1 ht.2
  rw [bandArea_eq hF ha hab]
  exact ⟨add_le_add (add_le_add hE.1 hT.1) le_rfl,
    add_le_add (add_le_add hE.2 hT.2) le_rfl⟩

end ItoPort.RationalPairQuadrature
