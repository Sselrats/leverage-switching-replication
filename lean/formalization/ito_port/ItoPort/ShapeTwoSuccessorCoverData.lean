import ItoPort.ShapeTwoSuccessorCoverData0
import ItoPort.ShapeTwoSuccessorCoverData1
import ItoPort.ShapeTwoSuccessorCoverData2
import ItoPort.ShapeTwoSuccessorCoverData3

/-! The exact rational shooting cells cover the complete successor interval. -/
noncomputable section
namespace ItoPort.ShapeTwoSuccessorCoverData
open Set

/-- Coverage by positive-residual or direct two-sided shooting certificates. -/
theorem covered {c : ℝ} (hc : c ∈ Icc (38 / 625) (17 / 200)) :
    (∃ (cL cU : ℝ) (_C : ShapeTwoSuccessorBoxChecker.PositiveCertificate 24 24 cL cU),
      c ∈ Icc cL cU) ∨
    (∃ (cL cU : ℝ) (_C : ShapeTwoSuccessorBoxChecker.Certificate 24 24 cL cU),
      c ∈ Icc cL cU) := by
  by_cases h0 : c ≤ Cell0.costHi
  · left
    refine ⟨Cell0.costLo, Cell0.costHi, Cell0.certificate, ?_, h0⟩
    simpa only [Cell0.costLo] using hc.1
  by_cases h1 : c ≤ Cell1.costHi
  · left
    refine ⟨Cell1.costLo, Cell1.costHi, Cell1.certificate, ?_, h1⟩
    have hh := lt_of_not_ge h0
    simpa only [Cell1.costLo, Cell0.costHi] using hh.le
  by_cases h2 : c ≤ Cell2.costHi
  · left
    refine ⟨Cell2.costLo, Cell2.costHi, Cell2.certificate, ?_, h2⟩
    have hh := lt_of_not_ge h1
    simpa only [Cell2.costLo, Cell1.costHi] using hh.le
  by_cases h3 : c ≤ Cell3.costHi
  · left
    refine ⟨Cell3.costLo, Cell3.costHi, Cell3.certificate, ?_, h3⟩
    have hh := lt_of_not_ge h2
    simpa only [Cell3.costLo, Cell2.costHi] using hh.le
  by_cases h4 : c ≤ Cell4.costHi
  · left
    refine ⟨Cell4.costLo, Cell4.costHi, Cell4.certificate, ?_, h4⟩
    have hh := lt_of_not_ge h3
    simpa only [Cell4.costLo, Cell3.costHi] using hh.le
  by_cases h5 : c ≤ Cell5.costHi
  · left
    refine ⟨Cell5.costLo, Cell5.costHi, Cell5.certificate, ?_, h5⟩
    have hh := lt_of_not_ge h4
    simpa only [Cell5.costLo, Cell4.costHi] using hh.le
  by_cases h6 : c ≤ Cell6.costHi
  · left
    refine ⟨Cell6.costLo, Cell6.costHi, Cell6.certificate, ?_, h6⟩
    have hh := lt_of_not_ge h5
    simpa only [Cell6.costLo, Cell5.costHi] using hh.le
  by_cases h7 : c ≤ Cell7.costHi
  · left
    refine ⟨Cell7.costLo, Cell7.costHi, Cell7.certificate, ?_, h7⟩
    have hh := lt_of_not_ge h6
    simpa only [Cell7.costLo, Cell6.costHi] using hh.le
  by_cases h8 : c ≤ Cell8.costHi
  · left
    refine ⟨Cell8.costLo, Cell8.costHi, Cell8.certificate, ?_, h8⟩
    have hh := lt_of_not_ge h7
    simpa only [Cell8.costLo, Cell7.costHi] using hh.le
  by_cases h9 : c ≤ Cell9.costHi
  · left
    refine ⟨Cell9.costLo, Cell9.costHi, Cell9.certificate, ?_, h9⟩
    have hh := lt_of_not_ge h8
    simpa only [Cell9.costLo, Cell8.costHi] using hh.le
  by_cases h10 : c ≤ Cell10.costHi
  · left
    refine ⟨Cell10.costLo, Cell10.costHi, Cell10.certificate, ?_, h10⟩
    have hh := lt_of_not_ge h9
    simpa only [Cell10.costLo, Cell9.costHi] using hh.le
  by_cases h11 : c ≤ Cell11.costHi
  · left
    refine ⟨Cell11.costLo, Cell11.costHi, Cell11.certificate, ?_, h11⟩
    have hh := lt_of_not_ge h10
    simpa only [Cell11.costLo, Cell10.costHi] using hh.le
  by_cases h12 : c ≤ Cell12.costHi
  · left
    refine ⟨Cell12.costLo, Cell12.costHi, Cell12.certificate, ?_, h12⟩
    have hh := lt_of_not_ge h11
    simpa only [Cell12.costLo, Cell11.costHi] using hh.le
  by_cases h13 : c ≤ Cell13.costHi
  · right
    refine ⟨Cell13.costLo, Cell13.costHi, Cell13.certificate, ?_, h13⟩
    have hh := lt_of_not_ge h12
    simpa only [Cell13.costLo, Cell12.costHi] using hh.le
  by_cases h14 : c ≤ Cell14.costHi
  · right
    refine ⟨Cell14.costLo, Cell14.costHi, Cell14.certificate, ?_, h14⟩
    have hh := lt_of_not_ge h13
    simpa only [Cell14.costLo, Cell13.costHi] using hh.le
  by_cases h15 : c ≤ Cell15.costHi
  · right
    refine ⟨Cell15.costLo, Cell15.costHi, Cell15.certificate, ?_, h15⟩
    have hh := lt_of_not_ge h14
    simpa only [Cell15.costLo, Cell14.costHi] using hh.le
  by_cases h16 : c ≤ Cell16.costHi
  · right
    refine ⟨Cell16.costLo, Cell16.costHi, Cell16.certificate, ?_, h16⟩
    have hh := lt_of_not_ge h15
    simpa only [Cell16.costLo, Cell15.costHi] using hh.le
  by_cases h17 : c ≤ Cell17.costHi
  · right
    refine ⟨Cell17.costLo, Cell17.costHi, Cell17.certificate, ?_, h17⟩
    have hh := lt_of_not_ge h16
    simpa only [Cell17.costLo, Cell16.costHi] using hh.le
  by_cases h18 : c ≤ Cell18.costHi
  · right
    refine ⟨Cell18.costLo, Cell18.costHi, Cell18.certificate, ?_, h18⟩
    have hh := lt_of_not_ge h17
    simpa only [Cell18.costLo, Cell17.costHi] using hh.le
  by_cases h19 : c ≤ Cell19.costHi
  · right
    refine ⟨Cell19.costLo, Cell19.costHi, Cell19.certificate, ?_, h19⟩
    have hh := lt_of_not_ge h18
    simpa only [Cell19.costLo, Cell18.costHi] using hh.le
  by_cases h20 : c ≤ Cell20.costHi
  · right
    refine ⟨Cell20.costLo, Cell20.costHi, Cell20.certificate, ?_, h20⟩
    have hh := lt_of_not_ge h19
    simpa only [Cell20.costLo, Cell19.costHi] using hh.le
  right
  refine ⟨Cell21.costLo, Cell21.costHi, Cell21.certificate, ?_, ?_⟩
  · have hh := lt_of_not_ge h20
    simpa only [Cell21.costLo, Cell20.costHi] using hh.le
  · simpa only [Cell21.costHi] using hc.2

end ItoPort.ShapeTwoSuccessorCoverData
