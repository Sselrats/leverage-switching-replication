import ItoPort.Shape124ContactPairs
import ItoPort.NormalizedFourThresholdChecker

/-! Finite endpoint power witnesses and normalized middle-root boxes for the
actual premium-contact tests. No contact or root identity is an input. -/

noncomputable section
namespace ItoPort.Shape124ContactBoxes
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x,p.powerLo,p.powerHi,hp.1,hp.2.1,Point.power_bounds hp⟩

private def left_gamma0 : Point := ⟨(129475738143605041 / 625000000000000000), (6531602668577611251051 / 500000000000000000000000), (13063205337155222502103 / 1000000000000000000000000)⟩
private theorem left_gamma0_valid : left_gamma0.Valid := by
  norm_num [Point.Valid,left_gamma0]

private def left_gamma1 : Point := ⟨(517902952576162287 / 2500000000000000000), (13063205337276307225041 / 1000000000000000000000000), (6531602668638153612521 / 500000000000000000000000)⟩
private theorem left_gamma1_valid : left_gamma1.Valid := by
  norm_num [Point.Valid,left_gamma1]

def left_gamma : StateBox (124/45) :=
  ⟨endpoint left_gamma0 left_gamma0_valid,endpoint left_gamma1 left_gamma1_valid,by norm_num [endpoint,left_gamma0,left_gamma1]⟩

private def left_a0 : Point := ⟨(2003076273208293593 / 5000000000000000000), (40203467425484924831631 / 500000000000000000000000), (80406934850969849663263 / 1000000000000000000000000)⟩
private theorem left_a0_valid : left_a0.Valid := by
  norm_num [Point.Valid,left_a0]

private def left_a1 : Point := ⟨(4006152546419340871 / 10000000000000000000), (80406934851122145999187 / 1000000000000000000000000), (20101733712780536499797 / 250000000000000000000000)⟩
private theorem left_a1_valid : left_a1.Valid := by
  norm_num [Point.Valid,left_a1]

def left_a : StateBox (124/45) :=
  ⟨endpoint left_a0 left_a0_valid,endpoint left_a1 left_a1_valid,by norm_num [endpoint,left_a0,left_a1]⟩

private def left_zeta0 : Point := ⟨(1715674441659291139 / 2000000000000000000), (655380421868290552439181 / 1000000000000000000000000), (327690210934145276219591 / 500000000000000000000000)⟩
private theorem left_zeta0_valid : left_zeta0.Valid := by
  norm_num [Point.Valid,left_zeta0]

private def left_zeta1 : Point := ⟨(8578372208300511797 / 10000000000000000000), (327690210934572225829537 / 500000000000000000000000), (26215216874765778066363 / 40000000000000000000000)⟩
private theorem left_zeta1_valid : left_zeta1.Valid := by
  norm_num [Point.Valid,left_zeta1]

def left_zeta : StateBox (124/45) :=
  ⟨endpoint left_zeta0 left_zeta0_valid,endpoint left_zeta1 left_zeta1_valid,by norm_num [endpoint,left_zeta0,left_zeta1]⟩

private def left_b0 : Point := ⟨(10049434515335825157 / 10000000000000000000), (506840569001116462665979 / 500000000000000000000000), (1013681138002232925331959 / 1000000000000000000000000)⟩
private theorem left_b0_valid : left_b0.Valid := by
  norm_num [Point.Valid,left_b0]

private def left_b1 : Point := ⟨(10049434515338634801 / 10000000000000000000), (1013681138003013869898753 / 1000000000000000000000000), (506840569001506934949377 / 500000000000000000000000)⟩
private theorem left_b1_valid : left_b1.Valid := by
  norm_num [Point.Valid,left_b1]

def left_b : StateBox (124/45) :=
  ⟨endpoint left_b0 left_b0_valid,endpoint left_b1 left_b1_valid,by norm_num [endpoint,left_b0,left_b1]⟩

private def left_u0 : Point := ⟨(5246423846114607 / 10000000000000000), (84535274319090004494469 / 500000000000000000000000), (169070548638180008988939 / 1000000000000000000000000)⟩
private theorem left_u0_valid : left_u0.Valid := by
  norm_num [Point.Valid,left_u0]

private def left_u1 : Point := ⟨(5246423846124039 / 10000000000000000), (21133818579877196515093 / 125000000000000000000000), (33814109727803514424149 / 200000000000000000000000)⟩
private theorem left_u1_valid : left_u1.Valid := by
  norm_num [Point.Valid,left_u1]

def left_u : StateBox (124/45) :=
  ⟨endpoint left_u0 left_u0_valid,endpoint left_u1 left_u1_valid,by norm_num [endpoint,left_u0,left_u1]⟩

private def left_beta0 : Point := ⟨(3649053244389207 / 2500000000000000), (1417564983842650416256713 / 500000000000000000000000), (2835129967685300832513427 / 1000000000000000000000000)⟩
private theorem left_beta0_valid : left_beta0.Valid := by
  norm_num [Point.Valid,left_beta0]

private def left_beta1 : Point := ⟨(3649053244393159 / 2500000000000000), (354391245961720222207659 / 125000000000000000000000), (2835129967693761777661273 / 1000000000000000000000000)⟩
private theorem left_beta1_valid : left_beta1.Valid := by
  norm_num [Point.Valid,left_beta1]

def left_beta : StateBox (124/45) :=
  ⟨endpoint left_beta0 left_beta0_valid,endpoint left_beta1 left_beta1_valid,by norm_num [endpoint,left_beta0,left_beta1]⟩

def left_middle (eta : ℝ) (heta : eta ∈ Icc (34907951 / 25000000) (34907951 / 25000000)) :
    PairBox (124/45) eta 1 2 (533900273872499 / 10000000000000000) (533900273873701 / 10000000000000000) where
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
    have h := Point.curve_bounds left_u0_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_u0])
      (by norm_num [coefficientLower,left_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds left_u1_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_u1])
      (by norm_num [coefficientLower,left_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds left_beta0_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_beta0])
      (by norm_num [coefficientLower,left_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds left_beta1_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,left_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [left_beta1])
      (by norm_num [coefficientLower,left_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) left_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [left_u, left_beta, endpoint, left_u0, left_u1, left_beta0, left_beta1,left_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

private def right_gamma0 : Point := ⟨(517902972924750259 / 2500000000000000000), (1632900843948377493187 / 125000000000000000000000), (13063206751587019945497 / 1000000000000000000000000)⟩
private theorem right_gamma0_valid : right_gamma0.Valid := by
  norm_num [Point.Valid,right_gamma0]

private def right_gamma1 : Point := ⟨(2071611891705969527 / 10000000000000000000), (3265801687927026164853 / 250000000000000000000000), (13063206751708104659413 / 1000000000000000000000000)⟩
private theorem right_gamma1_valid : right_gamma1.Valid := by
  norm_num [Point.Valid,right_gamma1]

def right_gamma : StateBox (124/45) :=
  ⟨endpoint right_gamma0 right_gamma0_valid,endpoint right_gamma1 right_gamma1_valid,by norm_num [endpoint,right_gamma0,right_gamma1]⟩

private def right_a0 : Point := ⟨(2003076321896472631 / 5000000000000000000), (80406940236503364626023 / 1000000000000000000000000), (10050867529562920578253 / 125000000000000000000000)⟩
private theorem right_a0_valid : right_a0.Valid := by
  norm_num [Point.Valid,right_a0]

private def right_a1 : Point := ⟨(4006152643795698947 / 10000000000000000000), (80406940236655660968447 / 1000000000000000000000000), (157044805149718087829 / 1953125000000000000000)⟩
private theorem right_a1_valid : right_a1.Valid := by
  norm_num [Point.Valid,right_a1]

def right_a : StateBox (124/45) :=
  ⟨endpoint right_a0 right_a0_valid,endpoint right_a1 right_a1_valid,by norm_num [endpoint,right_a0,right_a1]⟩

private def right_zeta0 : Point := ⟨(8578372326825568033 / 10000000000000000000), (131076089364258336397461 / 200000000000000000000000), (327690223410645840993653 / 500000000000000000000000)⟩
private theorem right_zeta0_valid : right_zeta0.Valid := by
  norm_num [Point.Valid,right_zeta0]

private def right_zeta1 : Point := ⟨(1072296540853703017 / 1250000000000000000), (655380446822145581438433 / 1000000000000000000000000), (327690223411072790719217 / 500000000000000000000000)⟩
private theorem right_zeta1_valid : right_zeta1.Valid := by
  norm_num [Point.Valid,right_zeta1]

def right_zeta : StateBox (124/45) :=
  ⟨endpoint right_zeta0 right_zeta0_valid,endpoint right_zeta1 right_zeta1_valid,by norm_num [endpoint,right_zeta0,right_zeta1]⟩

private def right_b0 : Point := ⟨(10049434644653509379 / 10000000000000000000), (1013681173946268548516717 / 1000000000000000000000000), (506840586973134274258359 / 500000000000000000000000)⟩
private theorem right_b0_valid : right_b0.Valid := by
  norm_num [Point.Valid,right_b0]

private def right_b1 : Point := ⟨(5024717322328159511 / 5000000000000000000), (1013681173947049492823203 / 1000000000000000000000000), (253420293486762373205801 / 250000000000000000000000)⟩
private theorem right_b1_valid : right_b1.Valid := by
  norm_num [Point.Valid,right_b1]

def right_b : StateBox (124/45) :=
  ⟨endpoint right_b0 right_b0_valid,endpoint right_b1 right_b1_valid,by norm_num [endpoint,right_b0,right_b1]⟩

private def right_u0 : Point := ⟨(5246423963265371 / 10000000000000000), (42267639760296770492421 / 250000000000000000000000), (33814111808237416393937 / 200000000000000000000000)⟩
private theorem right_u0_valid : right_u0.Valid := by
  norm_num [Point.Valid,right_u0]

private def right_u1 : Point := ⟨(1311605990818701 / 2500000000000000), (169070559042024733934489 / 1000000000000000000000000), (16907055904202473393449 / 100000000000000000000000)⟩
private theorem right_u1_valid : right_u1.Valid := by
  norm_num [Point.Valid,right_u1]

def right_u : StateBox (124/45) :=
  ⟨endpoint right_u0 right_u0_valid,endpoint right_u1 right_u1_valid,by norm_num [endpoint,right_u0,right_u1]⟩

private def right_beta0 : Point := ⟨(7298106599147791 / 5000000000000000), (2835130085831714951223273 / 1000000000000000000000000), (1417565042915857475611637 / 500000000000000000000000)⟩
private theorem right_beta0_valid : right_beta0.Valid := by
  norm_num [Point.Valid,right_beta0]

private def right_beta1 : Point := ⟨(1459621319831139 / 1000000000000000), (2835130085840175896595751 / 1000000000000000000000000), (354391260730021987074469 / 125000000000000000000000)⟩
private theorem right_beta1_valid : right_beta1.Valid := by
  norm_num [Point.Valid,right_beta1]

def right_beta : StateBox (124/45) :=
  ⟨endpoint right_beta0 right_beta0_valid,endpoint right_beta1 right_beta1_valid,by norm_num [endpoint,right_beta0,right_beta1]⟩

def right_middle (eta : ℝ) (heta : eta ∈ Icc (69815903 / 50000000) (69815903 / 50000000)) :
    PairBox (124/45) eta 1 2 (533900301066799 / 10000000000000000) (533900301068001 / 10000000000000000) where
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
    have h := Point.curve_bounds right_u0_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_u0])
      (by norm_num [coefficientLower,right_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds right_u1_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_u1])
      (by norm_num [coefficientLower,right_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds right_beta0_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_beta0])
      (by norm_num [coefficientLower,right_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds right_beta1_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,right_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [right_beta1])
      (by norm_num [coefficientLower,right_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) right_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [right_u, right_beta, endpoint, right_u0, right_u1, right_beta0, right_beta1,right_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

private def whole_gamma0 : Point := ⟨(517902947558176747 / 2500000000000000000), (13063204988505650010751 / 1000000000000000000000000), (102056288972700390709 / 7812500000000000000000)⟩
private theorem whole_gamma0_valid : whole_gamma0.Valid := by
  norm_num [Point.Valid,whole_gamma0]

private def whole_gamma1 : Point := ⟨(517903134307748649 / 2500000000000000000), (6531608984186929954743 / 500000000000000000000000), (13063217968373859909487 / 1000000000000000000000000)⟩
private theorem whole_gamma1_valid : whole_gamma1.Valid := by
  norm_num [Point.Valid,whole_gamma1]

def whole_gamma : StateBox (124/45) :=
  ⟨endpoint whole_gamma0 whole_gamma0_valid,endpoint whole_gamma1 whole_gamma1_valid,by norm_num [endpoint,whole_gamma0,whole_gamma1]⟩

private def whole_a0 : Point := ⟨(801230495819516187 / 2000000000000000000), (80406931127799683524363 / 1000000000000000000000000), (20101732781949920881091 / 250000000000000000000000)⟩
private theorem whole_a0_valid : whole_a0.Valid := by
  norm_num [Point.Valid,whole_a0]

private def whole_a1 : Point := ⟨(1001538327140394621 / 2500000000000000000), (80406977002453770896513 / 1000000000000000000000000), (40203488501226885448257 / 500000000000000000000000)⟩
private theorem whole_a1_valid : whole_a1.Valid := by
  norm_num [Point.Valid,whole_a1]

def whole_a : StateBox (124/45) :=
  ⟨endpoint whole_a0 whole_a0_valid,endpoint whole_a1 whole_a1_valid,by norm_num [endpoint,whole_a0,whole_a1]⟩

private def whole_zeta0 : Point := ⟨(1072296473147425959 / 1250000000000000000), (32769016639639676943911 / 50000000000000000000000), (655380332792793538878221 / 1000000000000000000000000)⟩
private theorem whole_zeta0_valid : whole_zeta0.Valid := by
  norm_num [Point.Valid,whole_zeta0]

private def whole_zeta1 : Point := ⟨(8578372385889407891 / 10000000000000000000), (655380459255537247513627 / 1000000000000000000000000), (163845114813884311878407 / 250000000000000000000000)⟩
private theorem whole_zeta1_valid : whole_zeta1.Valid := by
  norm_num [Point.Valid,whole_zeta1]

def whole_zeta : StateBox (124/45) :=
  ⟨endpoint whole_zeta0 whole_zeta0_valid,endpoint whole_zeta1 whole_zeta1_valid,by norm_num [endpoint,whole_zeta0,whole_zeta1]⟩

private def whole_b0 : Point := ⟨(10049433737705736913 / 10000000000000000000), (202736184371770557622763 / 200000000000000000000000), (126710115232356598514227 / 125000000000000000000000)⟩
private theorem whole_b0_valid : whole_b0.Valid := by
  norm_num [Point.Valid,whole_b0]

private def whole_b1 : Point := ⟨(10049434812698534273 / 10000000000000000000), (1013681220654625215380963 / 1000000000000000000000000), (253420305163656303845241 / 250000000000000000000000)⟩
private theorem whole_b1_valid : whole_b1.Valid := by
  norm_num [Point.Valid,whole_b1]

def whole_b : StateBox (124/45) :=
  ⟨endpoint whole_b0 whole_b0_valid,endpoint whole_b1 whole_b1_valid,by norm_num [endpoint,whole_b0,whole_b1]⟩

private def whole_u0 : Point := ⟨(327901453633277 / 625000000000000), (84535248212636257080179 / 500000000000000000000000), (169070496425272514160359 / 1000000000000000000000000)⟩
private theorem whole_u0_valid : whole_u0.Valid := by
  norm_num [Point.Valid,whole_u0]

private def whole_u1 : Point := ⟨(2623212575492753 / 5000000000000000), (169070664510953054889211 / 1000000000000000000000000), (42267666127738263722303 / 250000000000000000000000)⟩
private theorem whole_u1_valid : whole_u1.Valid := by
  norm_num [Point.Valid,whole_u1]

def whole_u : StateBox (124/45) :=
  ⟨endpoint whole_u0 whole_u0_valid,endpoint whole_u1 whole_u1_valid,by norm_num [endpoint,whole_u0,whole_u1]⟩

private def whole_beta0 : Point := ⟨(3649052697598673 / 2500000000000000), (70878219926165244595517 / 25000000000000000000000), (2835128797046609783820681 / 1000000000000000000000000)⟩
private theorem whole_beta0_valid : whole_beta0.Valid := by
  norm_num [Point.Valid,whole_beta0]

private def whole_beta1 : Point := ⟨(72981071901151 / 50000000000000), (708782679610208398952347 / 250000000000000000000000), (2835130718440833595809389 / 1000000000000000000000000)⟩
private theorem whole_beta1_valid : whole_beta1.Valid := by
  norm_num [Point.Valid,whole_beta1]

def whole_beta : StateBox (124/45) :=
  ⟨endpoint whole_beta0 whole_beta0_valid,endpoint whole_beta1 whole_beta1_valid,by norm_num [endpoint,whole_beta0,whole_beta1]⟩

def whole_middle (eta : ℝ) (heta : eta ∈ Icc (34907951 / 25000000) (69815903 / 50000000)) :
    PairBox (124/45) eta 1 2 (533900211178449 / 10000000000000000) (33368777513357 / 625000000000000) where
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
    have h := Point.curve_bounds whole_u0_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_u0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_u0])
      (by norm_num [coefficientLower,whole_u0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_u0_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_u0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))
  lower_right := by
    have h := Point.curve_bounds whole_u1_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_u1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_u1])
      (by norm_num [coefficientLower,whole_u1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_u1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_u1_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_left := by
    have h := Point.curve_bounds whole_beta0_valid 40 (34907951 / 25000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_beta0,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_beta0])
      (by norm_num [coefficientLower,whole_beta0,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (lt_of_lt_of_le (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_beta0,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1).trans_le
      (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_beta0_valid.1 (by norm_num : (1:ℝ)≤2) heta.1)
  upper_right := by
    have h := Point.curve_bounds whole_beta1_valid 40 (69815903 / 50000000) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower,whole_beta1,Finset.sum_range_succ,Nat.factorial_succ])
      (by norm_num [whole_beta1])
      (by norm_num [coefficientLower,whole_beta1,RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact (NormalizedPremiumPairCertificate.curve_premium_mono (by norm_num) whole_beta1_valid.1 (by norm_num : (1:ℝ)≤2) heta.2).trans_lt
      (lt_of_le_of_lt h.2 (by norm_num [whole_u, whole_beta, endpoint, whole_u0, whole_u1, whole_beta0, whole_beta1,whole_beta1,curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]))

end ItoPort.Shape124ContactBoxes
