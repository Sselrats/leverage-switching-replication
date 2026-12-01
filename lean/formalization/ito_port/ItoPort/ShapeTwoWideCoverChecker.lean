import ItoPort.ShapeTwoWideCellChecker
import Switching.CompatibleMeasureCertificate

/-! Combining two finite spatial certificates into the actual three-mode margin. -/

noncomputable section
namespace ItoPort.ShapeTwoWideCoverChecker
open Switching Set ShapeTwoPairBoxChecker ShapeTwoWideCellChecker
open ShapeTwoWideMarginBounds ShapeTwoWideWeightBounds

def gains (cost : ℝ) : Fin 2 → ℝ :=
  ![PairPremiumRegularity.value 2 cost 1 2 (3/2), PairPremiumRegularity.value 2 cost 2 3 (3/2)]
def lowers (cost : ℝ) : Fin 2 → ℝ :=
  ![PairPremiumRegularity.lower 2 cost 1 2 (3/2), PairPremiumRegularity.lower 2 cost 2 3 (3/2)]
def uppers (cost : ℝ) : Fin 2 → ℝ :=
  ![PairPremiumRegularity.upper 2 cost 1 2 (3/2), PairPremiumRegularity.upper 2 cost 2 3 (3/2)]

structure Row where
  costLo : ℝ
  costHi : ℝ
  pair12 : Data
  pair23 : Data

structure Row.Valid (r : Row) (N M : ℕ) : Prop where
  valid12 : r.pair12.Valid N M 1 2 r.costLo r.costHi
  valid23 : r.pair23.Valid N M 2 3 r.costLo r.costHi
  cells12 : SpatialCover r.pair12 N M 1 2 3 r.costLo r.costHi 0 1
  cells23 : SpatialCover r.pair23 N M 2 3 1 r.costLo r.costHi 0 1

theorem Row.Valid.bands {r : Row} {N M : ℕ} (h : r.Valid N M) {c : ℝ}
    (hc : c ∈ Icc r.costLo r.costHi) :
    WideAdjacentHuber.Bands 2 (3/2) c CompatibleMeasureCertificate.levels
      (gains c) (lowers c) (uppers c) := by
  have hcp := h.valid12.parameters.2.2.1.trans_le hc.1
  have h12 := actual_band hcp
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2) (h.valid12.certifies c hc).1
  have h23 := actual_band hcp
    (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)<3) (h.valid23.certifies c hc).1
  intro i
  fin_cases i
  · simpa [CompatibleMeasureCertificate.levels, gains, lowers, uppers] using h12
  · simpa [CompatibleMeasureCertificate.levels, gains, lowers, uppers] using h23

/-- The finite spatial certificates discharge the actual all-state margin,
including arbitrary states in each open active band. -/
theorem Row.Valid.margin {r : Row} {N M : ℕ} (h : r.Valid N M) {c : ℝ}
    (hc : c ∈ Icc r.costLo r.costHi) :
    WideAdjacentHuber.Margin 2 (3/2) c CompatibleMeasureCertificate.levels
      (gains c) (lowers c) (uppers c) := by
  intro i x hx k hk1 hk2
  fin_cases i
  · have hk : k = 2 := by fin_cases k <;> simp_all
    subst k
    have hx' : x ∈ Icc (PairPremiumRegularity.lower 2 c 1 2 (3/2))
        (PairPremiumRegularity.upper 2 c 1 2 (3/2)) := ⟨hx.1.le,hx.2.le⟩
    have hm := h.cells12.margin h.valid12 (by norm_num) hc hx'
    simpa [CompatibleMeasureCertificate.levels, gains, lowers, uppers,
      WideAdjacentHuber.pairDifference, WideAdjacentHuber.weight, pairWeight, rewardGap] using hm
  · have hk : k = 0 := by fin_cases k <;> simp_all
    subst k
    have hx' : x ∈ Icc (PairPremiumRegularity.lower 2 c 2 3 (3/2))
        (PairPremiumRegularity.upper 2 c 2 3 (3/2)) := ⟨hx.1.le,hx.2.le⟩
    have hm := h.cells23.margin h.valid23 (by norm_num) hc hx'
    simpa [CompatibleMeasureCertificate.levels, gains, lowers, uppers,
      WideAdjacentHuber.pairDifference, WideAdjacentHuber.weight, pairWeight, rewardGap] using hm

def Covered (N M : ℕ) (L H : ℝ) : Prop :=
  ∀ c ∈ Icc L H, ∃ r : Row, r.Valid N M ∧ c ∈ Icc r.costLo r.costHi

theorem Row.Valid.covers {r : Row} {N M : ℕ} (h : r.Valid N M) :
    Covered N M r.costLo r.costHi := fun _ hc => ⟨r,h,hc⟩

theorem Covered.trans {N M : ℕ} {L H U : ℝ}
    (h1 : Covered N M L H) (h2 : Covered N M H U) : Covered N M L U := by
  intro c hc
  rcases le_total c H with h | h
  · exact h1 c ⟨hc.1,h⟩
  · exact h2 c ⟨h,hc.2⟩

theorem Covered.bands_and_margin {N M : ℕ} {L H c : ℝ}
    (h : Covered N M L H) (hc : c ∈ Icc L H) :
    WideAdjacentHuber.Bands 2 (3/2) c CompatibleMeasureCertificate.levels
      (gains c) (lowers c) (uppers c) ∧
    WideAdjacentHuber.Margin 2 (3/2) c CompatibleMeasureCertificate.levels
      (gains c) (lowers c) (uppers c) := by
  obtain ⟨r,hr,hrc⟩ := h c hc
  exact ⟨hr.bands hrc,hr.margin hrc⟩

end ItoPort.ShapeTwoWideCoverChecker
