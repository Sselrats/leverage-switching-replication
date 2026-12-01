import ItoPort.ShapeTwoSuccessorDataTools

/-! Computational projections for the proof-carrying finite root-box adapter. -/
noncomputable section
namespace ItoPort.ShapeTwoSuccessorDataTools
open Switching Set ShapeTwoIntervalKernel ShapeTwoCurveBounds FourThresholdRootBoxes

@[simp] theorem pairBox_lowerLo (N : ℕ) (i j gL gU lL lU rL rU : ℝ)
    (hgeo : 0 < lL ∧ lL < lU ∧ lU < PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j < rL ∧ rL < rU)
    (hg : PairCost.meanReward (3 / 2) j ≤ gL ∧ gL ≤ gU)
    (hr : 2 * rU / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : polynomialValue N (3 / 2) i j gL lL < 0 ∧
      0 < polynomialTailValue N (3 / 2) i j gU lU ∧
      0 < polynomialTailValue N (3 / 2) i j gU rL ∧
      polynomialValue N (3 / 2) i j gL rU < 0) :
    (pairBox N i j gL gU lL lU rL rU hgeo hg hr hs).lowerLo = lL := by
  rcases hgeo with ⟨hl, hll, hlp, hpr, hrr⟩
  rfl

@[simp] theorem pairBox_lowerHi (N : ℕ) (i j gL gU lL lU rL rU : ℝ)
    (hgeo : 0 < lL ∧ lL < lU ∧ lU < PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j < rL ∧ rL < rU)
    (hg : PairCost.meanReward (3 / 2) j ≤ gL ∧ gL ≤ gU)
    (hr : 2 * rU / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : polynomialValue N (3 / 2) i j gL lL < 0 ∧
      0 < polynomialTailValue N (3 / 2) i j gU lU ∧
      0 < polynomialTailValue N (3 / 2) i j gU rL ∧
      polynomialValue N (3 / 2) i j gL rU < 0) :
    (pairBox N i j gL gU lL lU rL rU hgeo hg hr hs).lowerHi = lU := by
  rcases hgeo with ⟨hl, hll, hlp, hpr, hrr⟩
  rfl

@[simp] theorem pairBox_upperLo (N : ℕ) (i j gL gU lL lU rL rU : ℝ)
    (hgeo : 0 < lL ∧ lL < lU ∧ lU < PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j < rL ∧ rL < rU)
    (hg : PairCost.meanReward (3 / 2) j ≤ gL ∧ gL ≤ gU)
    (hr : 2 * rU / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : polynomialValue N (3 / 2) i j gL lL < 0 ∧
      0 < polynomialTailValue N (3 / 2) i j gU lU ∧
      0 < polynomialTailValue N (3 / 2) i j gU rL ∧
      polynomialValue N (3 / 2) i j gL rU < 0) :
    (pairBox N i j gL gU lL lU rL rU hgeo hg hr hs).upperLo = rL := by
  rcases hgeo with ⟨hl, hll, hlp, hpr, hrr⟩
  rfl

@[simp] theorem pairBox_upperHi (N : ℕ) (i j gL gU lL lU rL rU : ℝ)
    (hgeo : 0 < lL ∧ lL < lU ∧ lU < PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j < rL ∧ rL < rU)
    (hg : PairCost.meanReward (3 / 2) j ≤ gL ∧ gL ≤ gU)
    (hr : 2 * rU / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : polynomialValue N (3 / 2) i j gL lL < 0 ∧
      0 < polynomialTailValue N (3 / 2) i j gU lU ∧
      0 < polynomialTailValue N (3 / 2) i j gU rL ∧
      polynomialValue N (3 / 2) i j gL rU < 0) :
    (pairBox N i j gL gU lL lU rL rU hgeo hg hr hs).upperHi = rU := by
  rcases hgeo with ⟨hl, hll, hlp, hpr, hrr⟩
  rfl

end ItoPort.ShapeTwoSuccessorDataTools
