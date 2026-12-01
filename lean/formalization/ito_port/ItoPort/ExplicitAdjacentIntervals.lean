import ItoPort.Shape124AdjacentPair1Data
import ItoPort.Shape124AdjacentPair2Data
import ItoPort.ShapeTwoAdjacentPair1Data
import ItoPort.ShapeTwoAdjacentPair2Data
import ItoPort.AdjacentIntervalBands

/-!
# The two explicit adjacent-optimality cost intervals

This packages the kernel-checked finite arithmetic and the continuous
zero-cost tail. The conclusions cover every positive cost up to the two
stated endpoints, not just selected numerical samples.
-/
noncomputable section
namespace ItoPort.ExplicitAdjacentIntervals
open Switching Set AdjacentIntervalCertificate

def menu123 : Fin 3 → ℝ := ![1,2,3]
def menuCycle : Fin 3 → ℝ := ![1,3/2,3]

def pair124 (r : Fin 2) : Pair (124/45) (3/2) (menu123 r.castSucc) (menu123 r.succ) (233/100000) := by
  refine Fin.cases Shape124AdjacentPair1Data.certificate (fun r => ?_) r
  exact Fin.cases Shape124AdjacentPair2Data.certificate (fun z => Fin.elim0 z) r

def pairTwo (r : Fin 2) : Pair 2 (61/50) (menuCycle r.castSucc) (menuCycle r.succ) (9/40000) := by
  refine Fin.cases ShapeTwoAdjacentPair1Data.certificate (fun r => ?_) r
  exact Fin.cases ShapeTwoAdjacentPair2Data.certificate (fun z => Fin.elim0 z) r

private theorem pair124_a (r : Fin 2) : (pair124 r).a = ![(55329/62500:ℝ),64343/125000] r := by
  fin_cases r <;> rfl
private theorem pair124_b (r : Fin 2) : (pair124 r).b = ![(562123/500000:ℝ),684377/1000000] r := by
  fin_cases r <;> rfl
private theorem pair124_delta (r : Fin 2) : (pair124 r).delta = ![(8454/15625:ℝ),65623/250000] r := by
  fin_cases r <;> rfl
private theorem pairTwo_a (r : Fin 2) : (pairTwo r).a = ![(448633/500000:ℝ),126111/250000] r := by
  fin_cases r <;> rfl
private theorem pairTwo_b (r : Fin 2) : (pairTwo r).b = ![(1058983/1000000:ℝ),145037/250000] r := by
  fin_cases r <;> rfl
private theorem pairTwo_delta (r : Fin 2) : (pairTwo r).delta = ![(143633/125000:ℝ),7463/62500] r := by
  fin_cases r <;> rfl

theorem menu123_nonnegative : ∀ k, 0 ≤ menu123 k := by
  intro k
  fin_cases k <;> norm_num [menu123]

theorem menuCycle_nonnegative : ∀ k, 0 ≤ menuCycle k := by
  intro k
  fin_cases k <;> norm_num [menuCycle]

theorem menu123_strictMono : StrictMono menu123 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num [menu123] at *

theorem menuCycle_strictMono : StrictMono menuCycle := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num [menuCycle] at *

private theorem pair124_separation : ∀ r s, r < s → (pair124 s).b < (pair124 r).a := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;>
    norm_num [pair124_a, pair124_b, pair124_delta] at *

private theorem pairTwo_separation : ∀ r s, r < s → (pairTwo s).b < (pairTwo r).a := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;>
    norm_num [pairTwo_a, pairTwo_b, pairTwo_delta] at *

private theorem pair124_gap : ∀ r x, x ∈ Icc (pair124 r).a (pair124 r).b → ∀ k,
    k ≠ r.castSucc → k ≠ r.succ →
    (pair124 r).delta ≤ min (GeneratorIdentity.reward (3/2) (menu123 r.castSucc) x)
      (GeneratorIdentity.reward (3/2) (menu123 r.succ) x)-GeneratorIdentity.reward (3/2) (menu123 k) x := by
  intro r x hx k hl hu
  fin_cases r <;> fin_cases k <;>
    norm_num [pair124_a, pair124_b, pair124_delta,
      menu123, GeneratorIdentity.reward] at *
  all_goals rw [le_sub_iff_add_le, le_min_iff]
  all_goals constructor <;> linarith [hx.1,hx.2]

private theorem pairTwo_gap : ∀ r x, x ∈ Icc (pairTwo r).a (pairTwo r).b → ∀ k,
    k ≠ r.castSucc → k ≠ r.succ →
    (pairTwo r).delta ≤ min (GeneratorIdentity.reward (61/50) (menuCycle r.castSucc) x)
      (GeneratorIdentity.reward (61/50) (menuCycle r.succ) x)-GeneratorIdentity.reward (61/50) (menuCycle k) x := by
  intro r x hx k hl hu
  fin_cases r <;> fin_cases k <;>
    norm_num [pairTwo_a, pairTwo_b, pairTwo_delta,
      menuCycle, GeneratorIdentity.reward] at *
  all_goals rw [le_sub_iff_add_le, le_min_iff]
  all_goals constructor <;> linarith [hx.1,hx.2]

/-- The whole manuscript interval `(0,0.00233]`, including its right endpoint. -/
theorem shape124_bands {cost : ℝ} (hc : 0 < cost) (hb : cost ≤ 233/100000) :
    SmallCostAdjacentCriteria.Bands (124/45) (3/2) menu123 cost
      (fun r => PairPremiumRegularity.lower (124/45) cost (menu123 r.castSucc) (menu123 r.succ) (3/2))
      (fun r => PairPremiumRegularity.upper (124/45) cost (menu123 r.castSucc) (menu123 r.succ) (3/2))
      (fun r => (pair124 r).delta) :=
  AdjacentIntervalBands.bands pair124 pair124_separation pair124_gap hc hb

/-- The whole shape-two cycle-menu interval `(0,9/40000]`. -/
theorem shapeTwo_bands {cost : ℝ} (hc : 0 < cost) (hb : cost ≤ 9/40000) :
    SmallCostAdjacentCriteria.Bands 2 (61/50) menuCycle cost
      (fun r => PairPremiumRegularity.lower 2 cost (menuCycle r.castSucc) (menuCycle r.succ) (61/50))
      (fun r => PairPremiumRegularity.upper 2 cost (menuCycle r.castSucc) (menuCycle r.succ) (61/50))
      (fun r => (pairTwo r).delta) :=
  AdjacentIntervalBands.bands pairTwo pairTwo_separation pairTwo_gap hc hb

/-- The displayed pair-23 margin at the upper nominal cost is also a literal
kernel-checked inequality for every state in the specified interval. -/
theorem shape124_endpoint_margin {x : ℝ}
    (hx : x ∈ Icc (64343/125000) (684377/1000000)) :
    (x/(124/45))/(233/100000)*
      ((PairArea.curve (124/45) (3/2) 2 3 (3/5)-
        PairPremiumRegularity.value (124/45) (233/100000) 2 3 (3/2))/
          GreenPoisson.flux (124/45) x)^2 < 25979/100000 ∧
      (25979/100000 : ℝ) < 65623/250000 := by
  constructor
  · have h := error_lt_of_test Shape124AdjacentPair2Data.certificate
      Shape124AdjacentPair2Data.certificate.top (by norm_num) hx
      (margin := (25979/100000:ℝ)) (by
        change ((684377/1000000:ℝ)/(124/45))/(233/100000)*
          (((124306597233/3125000000000)-(23946075332375/632477955070627))/
            (3883899839723/100000000000000))^2 < 25979/100000
        norm_num)
    norm_num [PairArea.peak] at h ⊢
    exact h
  · norm_num

end ItoPort.ExplicitAdjacentIntervals
