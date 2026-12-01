import ItoPort.Shape124PreciseContactPairs
import ItoPort.NormalizedFourThresholdChecker

/-! Finite endpoint power witnesses and normalized middle-root boxes for the
actual premium-contact tests. No contact or root identity is an input. -/

noncomputable section
namespace ItoPort.Shape124PreciseContactBoxes
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x,p.powerLo,p.powerHi,hp.1,hp.2.1,Point.power_bounds hp⟩

private def left_gamma0 : Point := ⟨(2071611837749427557 / 10000000000000000000), (6531602907078796755683 / 500000000000000000000000), (13063205814157593511367 / 1000000000000000000000000)⟩
private theorem left_gamma0_valid : left_gamma0.Valid := by
  norm_num [Point.Valid,left_gamma0]

private def left_gamma1 : Point := ⟨(517902959437377181 / 2500000000000000000), (1306320581415900387159 / 100000000000000000000000), (13063205814159003871591 / 1000000000000000000000000)⟩
private theorem left_gamma1_valid : left_gamma1.Valid := by
  norm_num [Point.Valid,left_gamma1]

def left_gamma : StateBox (124/45) :=
  ⟨endpoint left_gamma0 left_gamma0_valid,endpoint left_gamma1 left_gamma1_valid,by norm_num [endpoint,left_gamma0,left_gamma1]⟩

private def left_a0 : Point := ⟨(125192268101650783 / 312500000000000000), (80406936667023156107643 / 1000000000000000000000000), (20101734166755789026911 / 250000000000000000000000)⟩
private theorem left_a0_valid : left_a0.Valid := by
  norm_num [Point.Valid,left_a0]

private def left_a1 : Point := ⟨(1001538144813214283 / 2500000000000000000), (80406936667024930114961 / 1000000000000000000000000), (40203468333512465057481 / 500000000000000000000000)⟩
private theorem left_a1_valid : left_a1.Valid := by
  norm_num [Point.Valid,left_a1]

def left_a : StateBox (124/45) :=
  ⟨endpoint left_a0 left_a0_valid,endpoint left_a1 left_a1_valid,by norm_num [endpoint,left_a0,left_a1]⟩

private def left_zeta0 : Point := ⟨(1072296531033325761 / 1250000000000000000), (655380430282891659407687 / 1000000000000000000000000), (81922553785361457425961 / 125000000000000000000000)⟩
private theorem left_zeta0_valid : left_zeta0.Valid := by
  norm_num [Point.Valid,left_zeta0]

private def left_zeta1 : Point := ⟨(8578372248266653333 / 10000000000000000000), (655380430282901605525653 / 1000000000000000000000000), (327690215141450802762827 / 500000000000000000000000)⟩
private theorem left_zeta1_valid : left_zeta1.Valid := by
  norm_num [Point.Valid,left_zeta1]

def left_zeta : StateBox (124/45) :=
  ⟨endpoint left_zeta0 left_zeta0_valid,endpoint left_zeta1 left_zeta1_valid,by norm_num [endpoint,left_zeta0,left_zeta1]⟩

private def left_b0 : Point := ⟨(5024717279471788203 / 5000000000000000000), (1013681150123069777898143 / 1000000000000000000000000), (31677535941345930559317 / 31250000000000000000000)⟩
private theorem left_b0_valid : left_b0.Valid := by
  norm_num [Point.Valid,left_b0]

private def left_b1 : Point := ⟨(10049434558943609133 / 10000000000000000000), (1013681150123078874414653 / 1000000000000000000000000), (506840575061539437207327 / 500000000000000000000000)⟩
private theorem left_b1_valid : left_b1.Valid := by
  norm_num [Point.Valid,left_b1]

def left_b : StateBox (124/45) :=
  ⟨endpoint left_b0 left_b0_valid,endpoint left_b1 left_b1_valid,by norm_num [endpoint,left_b0,left_b1]⟩

private def left_u0 : Point := ⟨(1311605971405479547 / 2500000000000000000), (3381411042928713637201 / 20000000000000000000000), (169070552146435681860051 / 1000000000000000000000000)⟩
private theorem left_u0_valid : left_u0.Valid := by
  norm_num [Point.Valid,left_u0]

private def left_u1 : Point := ⟨(1049284777124405603 / 2000000000000000000), (33814110429289086903123 / 200000000000000000000000), (5283454754576419828613 / 31250000000000000000000)⟩
private theorem left_u1_valid : left_u1.Valid := by
  norm_num [Point.Valid,left_u1]

def left_u : StateBox (124/45) :=
  ⟨endpoint left_u0 left_u0_valid,endpoint left_u1 left_u1_valid,by norm_num [endpoint,left_u0,left_u1]⟩

private def left_beta0 : Point := ⟨(14596213051998732469 / 10000000000000000000), (141756500376448977710119 / 50000000000000000000000), (2835130007528979554202381 / 1000000000000000000000000)⟩
private theorem left_beta0_valid : left_beta0.Valid := by
  norm_num [Point.Valid,left_beta0]

private def left_beta1 : Point := ⟨(2919242610399783311 / 2000000000000000000), (5537363295955230630653 / 1953125000000000000000), (2835130007529078082894337 / 1000000000000000000000000)⟩
private theorem left_beta1_valid : left_beta1.Valid := by
  norm_num [Point.Valid,left_beta1]

def left_beta : StateBox (124/45) :=
  ⟨endpoint left_beta0 left_beta0_valid,endpoint left_beta1 left_beta1_valid,by norm_num [endpoint,left_beta0,left_beta1]⟩

def left_middle (eta : ℝ) (heta : eta ∈ Icc (174539755843 / 125000000000) (174539755843 / 125000000000)) :
    PairBox (124/45) eta 1 2 (66737535380367 / 1250000000000000) (10678005660859 / 200000000000000) where
  lower := left_u
  upper := left_beta
  lower_strict := by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1]
  lower_peak := by
    norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1, PairArea.peak]
    linarith [heta.1]
  upper_peak := by
    norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1, PairArea.peak]
    linarith [heta.2]
  upper_strict := by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1]
  lower_left := by
    have h := Point.curve_bounds left_u0_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_u0])
      (by norm_num [coefficientLower,left_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds left_u1_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_u1])
      (by norm_num [coefficientLower,left_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds left_beta0_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_beta0])
      (by norm_num [coefficientLower,left_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds left_beta1_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_beta1])
      (by norm_num [coefficientLower,left_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

private def right_gamma0 : Point := ⟨(1035805918915414439 / 5000000000000000000), (13063205815572025303751 / 1000000000000000000000000), (1632900726946503162969 / 125000000000000000000000)⟩
private theorem right_gamma0_valid : right_gamma0.Valid := by
  norm_num [Point.Valid,right_gamma0]

private def right_gamma1 : Point := ⟨(414322367566182009 / 2000000000000000000), (522528232622937426559 / 40000000000000000000000), (1632900726946679457997 / 125000000000000000000000)⟩
private theorem right_gamma1_valid : right_gamma1.Valid := by
  norm_num [Point.Valid,right_gamma1]

def right_gamma : StateBox (124/45) :=
  ⟨endpoint right_gamma0 right_gamma0_valid,endpoint right_gamma1 right_gamma1_valid,by norm_num [endpoint,right_gamma0,right_gamma1]⟩

private def right_a0 : Point := ⟨(4006152579350200041 / 10000000000000000000), (20101734168102153411363 / 250000000000000000000000), (80406936672408613645453 / 1000000000000000000000000)⟩
private theorem right_a0_valid : right_a0.Valid := by
  norm_num [Point.Valid,right_a0]

private def right_a1 : Point := ⟨(1001538144837558029 / 2500000000000000000), (10050867084051298449683 / 125000000000000000000000), (16081387334482077519493 / 200000000000000000000000)⟩
private theorem right_a1_valid : right_a1.Valid := by
  norm_num [Point.Valid,right_a1]

def right_a : StateBox (124/45) :=
  ⟨endpoint right_a0 right_a0_valid,endpoint right_a1 right_a1_valid,by norm_num [endpoint,right_a0,right_a1]⟩

private def right_zeta0 : Point := ⟨(10722965310481419 / 12500000000000000), (163845107576961165091963 / 250000000000000000000000), (655380430307844660367853 / 1000000000000000000000000)⟩
private theorem right_zeta0_valid : right_zeta0.Valid := by
  norm_num [Point.Valid,right_zeta0]

private def right_zeta1 : Point := ⟨(1715674449677036489 / 2000000000000000000), (327690215153927303242909 / 500000000000000000000000), (655380430307854606485819 / 1000000000000000000000000)⟩
private theorem right_zeta1_valid : right_zeta1.Valid := by
  norm_num [Point.Valid,right_zeta1]

def right_zeta : StateBox (124/45) :=
  ⟨endpoint right_zeta0 right_zeta0_valid,endpoint right_zeta1 right_zeta1_valid,by norm_num [endpoint,right_zeta0,right_zeta1]⟩

private def right_b0 : Point := ⟨(2512358639768223873 / 2500000000000000000), (506840575079507101507877 / 500000000000000000000000), (202736230031802840603151 / 200000000000000000000000)⟩
private theorem right_b0_valid : right_b0.Valid := by
  norm_num [Point.Valid,right_b0]

private def right_b1 : Point := ⟨(10049434559072928219 / 10000000000000000000), (126710143769877912441533 / 125000000000000000000000), (202736230031804659906453 / 200000000000000000000000)⟩
private theorem right_b1_valid : right_b1.Valid := by
  norm_num [Point.Valid,right_b1]

def right_b : StateBox (124/45) :=
  ⟨endpoint right_b0 right_b0_valid,endpoint right_b1 right_b1_valid,by norm_num [endpoint,right_b0,right_b1]⟩

private def right_u0 : Point := ⟨(5246423885739066601 / 10000000000000000000), (169070552156838480097673 / 1000000000000000000000000), (84535276078419240048837 / 500000000000000000000000)⟩
private theorem right_u0_valid : right_u0.Valid := by
  norm_num [Point.Valid,right_u0]

private def right_u1 : Point := ⟨(5246423885739176427 / 10000000000000000000), (84535276078424116332219 / 500000000000000000000000), (169070552156848232664439 / 1000000000000000000000000)⟩
private theorem right_u1_valid : right_u1.Valid := by
  norm_num [Point.Valid,right_u1]

def right_u : StateBox (124/45) :=
  ⟨endpoint right_u0 right_u0_valid,endpoint right_u1 right_u1_valid,by norm_num [endpoint,right_u0,right_u1]⟩

private def right_beta0 : Point := ⟨(7298106526109737583 / 5000000000000000000), (2835130007647128078231347 / 1000000000000000000000000), (708782501911782019557837 / 250000000000000000000000)⟩
private theorem right_beta0_valid : right_beta0.Valid := by
  norm_num [Point.Valid,right_beta0]

private def right_beta1 : Point := ⟨(3649053263054914813 / 2500000000000000000), (567026001529445321384661 / 200000000000000000000000), (1417565003823613303461653 / 500000000000000000000000)⟩
private theorem right_beta1_valid : right_beta1.Valid := by
  norm_num [Point.Valid,right_beta1]

def right_beta : StateBox (124/45) :=
  ⟨endpoint right_beta0 right_beta0_valid,endpoint right_beta1 right_beta1_valid,by norm_num [endpoint,right_beta0,right_beta1]⟩

def right_middle (eta : ℝ) (heta : eta ∈ Icc (349079511691 / 250000000000) (349079511691 / 250000000000)) :
    PairBox (124/45) eta 1 2 (53390028307013 / 1000000000000000) (8342191922971 / 156250000000000) where
  lower := right_u
  upper := right_beta
  lower_strict := by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1]
  lower_peak := by
    norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1, PairArea.peak]
    linarith [heta.1]
  upper_peak := by
    norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1, PairArea.peak]
    linarith [heta.2]
  upper_strict := by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1]
  lower_left := by
    have h := Point.curve_bounds right_u0_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_u0])
      (by norm_num [coefficientLower,right_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds right_u1_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_u1])
      (by norm_num [coefficientLower,right_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds right_beta0_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_beta0])
      (by norm_num [coefficientLower,right_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds right_beta1_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_beta1])
      (by norm_num [coefficientLower,right_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

private def whole_gamma0 : Point := ⟨(1035805918864681291 / 5000000000000000000), (6531602906904471952329 / 500000000000000000000000), (13063205813808943904659 / 1000000000000000000000000)⟩
private theorem whole_gamma0_valid : whole_gamma0.Valid := by
  norm_num [Point.Valid,whole_gamma0]

private def whole_gamma1 : Point := ⟨(1035805919238217277 / 5000000000000000000), (408225182087190277343 / 31250000000000000000000), (13063205826790088874977 / 1000000000000000000000000)⟩
private theorem whole_gamma1_valid : whole_gamma1.Valid := by
  norm_num [Point.Valid,whole_gamma1]

def whole_gamma : StateBox (124/45) :=
  ⟨endpoint whole_gamma0 whole_gamma0_valid,endpoint whole_gamma1 whole_gamma1_valid,by norm_num [endpoint,whole_gamma0,whole_gamma1]⟩

private def whole_a0 : Point := ⟨(4006152579185506047 / 10000000000000000000), (80406936663299985681031 / 1000000000000000000000000), (10050867082912498210129 / 125000000000000000000000)⟩
private theorem whole_a0_valid : whole_a0.Valid := by
  norm_num [Point.Valid,whole_a0]

private def whole_a1 : Point := ⟨(4006152580014994683 / 10000000000000000000), (40203468354587998057451 / 500000000000000000000000), (80406936709175996114903 / 1000000000000000000000000)⟩
private theorem whole_a1_valid : whole_a1.Valid := by
  norm_num [Point.Valid,whole_a1]

def whole_a : StateBox (124/45) :=
  ⟨endpoint whole_a0 whole_a0_valid,endpoint whole_a1 whole_a1_valid,by norm_num [endpoint,whole_a0,whole_a1]⟩

private def whole_zeta0 : Point := ⟨(4289186123921744701 / 5000000000000000000), (131076086038763246805333 / 200000000000000000000000), (327690215096908117013333 / 500000000000000000000000)⟩
private theorem whole_zeta0_valid : whole_zeta0.Valid := by
  norm_num [Point.Valid,whole_zeta0]

private def whole_zeta1 : Point := ⟨(857837224844424223 / 1000000000000000000), (65538043032028799813933 / 100000000000000000000000), (655380430320287998139331 / 1000000000000000000000000)⟩
private theorem whole_zeta1_valid : whole_zeta1.Valid := by
  norm_num [Point.Valid,whole_zeta1]

def whole_zeta : StateBox (124/45) :=
  ⟨endpoint whole_zeta0 whole_zeta0_valid,endpoint whole_zeta1 whole_zeta1_valid,by norm_num [endpoint,whole_zeta0,whole_zeta1]⟩

private def whole_b0 : Point := ⟨(10049434558165951111 / 10000000000000000000), (253420287476731928434249 / 250000000000000000000000), (1013681149906927713736997 / 1000000000000000000000000)⟩
private theorem whole_b0_valid : whole_b0.Valid := by
  norm_num [Point.Valid,whole_b0]

private def whole_b1 : Point := ⟨(2009886911848193807 / 2000000000000000000), (1013681150205730484947811 / 1000000000000000000000000), (253420287551432621236953 / 250000000000000000000000)⟩
private theorem whole_b1_valid : whole_b1.Valid := by
  norm_num [Point.Valid,whole_b1]

def whole_b : StateBox (124/45) :=
  ⟨endpoint whole_b0 whole_b0_valid,endpoint whole_b1 whole_b1_valid,by norm_num [endpoint,whole_b0,whole_b1]⟩

private def whole_u0 : Point := ⟨(1049284777006787271 / 2000000000000000000), (169070552094222798913311 / 1000000000000000000000000), (5283454752944462466041 / 31250000000000000000000)⟩
private theorem whole_u0_valid : whole_u0.Valid := by
  norm_num [Point.Valid,whole_u0]

private def whole_u1 : Point := ⟨(5246423886926881387 / 10000000000000000000), (33814110452463325484223 / 200000000000000000000000), (42267638065579156855279 / 250000000000000000000000)⟩
private theorem whole_u1_valid : whole_u1.Valid := by
  norm_num [Point.Valid,whole_u1]

def whole_u : StateBox (124/45) :=
  ⟨endpoint whole_u0 whole_u0_valid,endpoint whole_u1 whole_u1_valid,by norm_num [endpoint,whole_u0,whole_u1]⟩

private def whole_beta0 : Point := ⟨(2919242609962316739 / 2000000000000000000), (56702600127166957012403 / 20000000000000000000000), (2835130006358347850620151 / 1000000000000000000000000)⟩
private theorem whole_beta0_valid : whole_beta0.Valid := by
  norm_num [Point.Valid,whole_beta0]

private def whole_beta1 : Point := ⟨(14596213053401573469 / 10000000000000000000), (141756500413991237513419 / 50000000000000000000000), (2835130008279824750268381 / 1000000000000000000000000)⟩
private theorem whole_beta1_valid : whole_beta1.Valid := by
  norm_num [Point.Valid,whole_beta1]

def whole_beta : StateBox (124/45) :=
  ⟨endpoint whole_beta0 whole_beta0_valid,endpoint whole_beta1 whole_beta1_valid,by norm_num [endpoint,whole_beta0,whole_beta1]⟩

def whole_middle (eta : ℝ) (heta : eta ∈ Icc (174539755843 / 125000000000) (349079511691 / 250000000000)) :
    PairBox (124/45) eta 1 2 (266950141490121 / 5000000000000000) (533900283209289 / 10000000000000000) where
  lower := whole_u
  upper := whole_beta
  lower_strict := by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1]
  lower_peak := by
    norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1, PairArea.peak]
    linarith [heta.1]
  upper_peak := by
    norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1, PairArea.peak]
    linarith [heta.2]
  upper_strict := by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1]
  lower_left := by
    have h := Point.curve_bounds whole_u0_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_u0])
      (by norm_num [coefficientLower,whole_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds whole_u1_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_u1])
      (by norm_num [coefficientLower,whole_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds whole_beta0_valid 40 (174539755843 / 125000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_beta0])
      (by norm_num [coefficientLower,whole_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds whole_beta1_valid 40 (349079511691 / 250000000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_beta1])
      (by norm_num [coefficientLower,whole_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

end ItoPort.Shape124PreciseContactBoxes
