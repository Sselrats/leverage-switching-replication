import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells02
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (3430207 / 160000000)
  costHi := (5534863 / 256000000)
  pair12 := {
    gainLo := (1718871 / 1250000)
    gainHi := (27505339 / 20000000)
    shiftedGain := (1375266949 / 1000000000)
    lowerLo := (3721782083 / 5000000000)
    lowerHi := (3725089061 / 5000000000)
    upperLo := (13074229503 / 10000000000)
    upperHi := (13083861587 / 10000000000)
    trialLo := (7450178119 / 10000000000)
    trialHi := (6537114753 / 5000000000)
  }
  pair23 := {
    gainLo := (58505793 / 50000000)
    gainHi := (58515283 / 50000000)
    shiftedGain := (1170305659 / 1000000000)
    lowerLo := (4052379121 / 10000000000)
    lowerHi := (811558869 / 2000000000)
    upperLo := (8021391149 / 10000000000)
    upperHi := (321088271 / 400000000)
    trialLo := (2028897171 / 5000000000)
    trialHi := (501336947 / 625000000)
  }
  aBox := ((6406887273 / 10000000000), (3209260699 / 5000000000))
  bBox := ((53974039 / 62500000), (3378391 / 3906250))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (5534863 / 256000000)
  costHi := (13953487 / 640000000)
  pair12 := {
    gainLo := (137492721 / 100000000)
    gainHi := (137509683 / 100000000)
    shiftedGain := (1375096829 / 1000000000)
    lowerLo := (3718495903 / 5000000000)
    lowerHi := (3721782667 / 5000000000)
    upperLo := (13083859887 / 10000000000)
    upperHi := (13093443473 / 10000000000)
    trialLo := (7443565331 / 10000000000)
    trialHi := (1308385989 / 1000000000)
  }
  pair23 := {
    gainLo := (116992667 / 100000000)
    gainHi := (117011589 / 100000000)
    shiftedGain := (1170115889 / 1000000000)
    lowerLo := (505874361 / 1250000000)
    lowerHi := (4052379979 / 10000000000)
    upperLo := (4013602927 / 5000000000)
    upperHi := (2008247419 / 2500000000)
    trialLo := (506547497 / 1250000000)
    trialHi := (8027205857 / 10000000000)
  }
  aBox := ((639541869 / 1000000000), (1601722301 / 2500000000))
  bBox := ((2162169707 / 2500000000), (1732269271 / 2000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (13953487 / 640000000)
  costHi := (28139633 / 1280000000)
  pair12 := {
    gainLo := (34368953 / 25000000)
    gainHi := (34373181 / 25000000)
    shiftedGain := (1374927239 / 1000000000)
    lowerLo := (7430458363 / 10000000000)
    lowerHi := (743699297 / 1000000000)
    upperLo := (13093441777 / 10000000000)
    upperHi := (818936181 / 625000000)
    trialLo := (7436992967 / 10000000000)
    trialHi := (654672089 / 500000000)
  }
  pair23 := {
    gainLo := (58486903 / 50000000)
    gainHi := (11699267 / 10000000)
    shiftedGain := (1169926699 / 1000000000)
    lowerLo := (808328109 / 2000000000)
    lowerHi := (126468617 / 312500000)
    upperLo := (8032988757 / 10000000000)
    upperHi := (4019370511 / 5000000000)
    trialLo := (4046995741 / 10000000000)
    trialHi := (200824719 / 250000000)
  }
  aBox := ((1276821511 / 2000000000), (6395420601 / 10000000000))
  bBox := ((2165336061 / 2500000000), (8673850819 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (28139633 / 1280000000)
  costHi := (7093073 / 320000000)
  pair12 := {
    gainLo := (137458953 / 100000000)
    gainHi := (27495163 / 20000000)
    shiftedGain := (1374758149 / 1000000000)
    lowerLo := (7423963501 / 10000000000)
    lowerHi := (1857614881 / 2500000000)
    upperLo := (13102977203 / 10000000000)
    upperHi := (655623409 / 500000000)
    trialLo := (7430459521 / 10000000000)
    trialHi := (6551488603 / 5000000000)
  }
  pair23 := {
    gainLo := (116955003 / 100000000)
    gainHi := (116973809 / 100000000)
    shiftedGain := (1169738089 / 1000000000)
    lowerLo := (2018157927 / 5000000000)
    lowerHi := (4041641399 / 10000000000)
    upperLo := (1607748021 / 2000000000)
    upperHi := (8044461053 / 10000000000)
    trialLo := (1010410349 / 2500000000)
    trialHi := (2009685027 / 2500000000)
  }
  aBox := ((6372948981 / 10000000000), (1276821889 / 2000000000))
  bBox := ((1084231091 / 1250000000), (8686199237 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (7093073 / 320000000)
  costHi := (28604951 / 1280000000)
  pair12 := {
    gainLo := (4295067 / 3125000)
    gainHi := (34364739 / 25000000)
    shiftedGain := (1374589559 / 1000000000)
    lowerLo := (741750689 / 1000000000)
    lowerHi := (3711982329 / 5000000000)
    upperLo := (1311246649 / 1000000000)
    upperHi := (13121911643 / 10000000000)
    trialLo := (1484792931 / 2000000000)
    trialHi := (13112466493 / 10000000000)
  }
  pair23 := {
    gainLo := (116936257 / 100000000)
    gainHi := (58477503 / 50000000)
    shiftedGain := (1169550059 / 1000000000)
    lowerLo := (4031020297 / 10000000000)
    lowerHi := (807263341 / 2000000000)
    upperLo := (4022230069 / 5000000000)
    upperHi := (805015031 / 1000000000)
    trialLo := (2018158351 / 5000000000)
    trialHi := (8044460141 / 10000000000)
  }
  aBox := ((6361938033 / 10000000000), (1593237713 / 2500000000))
  bBox := ((4343098583 / 5000000000), (8698396577 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (28604951 / 1280000000)
  costHi := (2883761 / 128000000)
  pair12 := {
    gainLo := (27485077 / 20000000)
    gainHi := (137442147 / 100000000)
    shiftedGain := (1374421469 / 1000000000)
    lowerLo := (7411088207 / 10000000000)
    lowerHi := (1854377011 / 2500000000)
    upperLo := (3280477489 / 2500000000)
    upperHi := (13131309601 / 10000000000)
    trialLo := (7417508041 / 10000000000)
    trialHi := (13121909959 / 10000000000)
  }
  pair23 := {
    gainLo := (58458783 / 50000000)
    gainHi := (5846813 / 5000000)
    shiftedGain := (1169362599 / 1000000000)
    lowerLo := (4025753083 / 10000000000)
    lowerHi := (2015510573 / 5000000000)
    upperLo := (8050149397 / 10000000000)
    upperHi := (8055809629 / 10000000000)
    trialLo := (4031021143 / 10000000000)
    trialHi := (40250747 / 50000000)
  }
  aBox := ((3175534861 / 5000000000), (1590484971 / 2500000000))
  bBox := ((347935781 / 400000000), (2177611973 / 2500000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (2883761 / 128000000)
  costHi := (1831433 / 80000000)
  pair12 := {
    gainLo := (137392011 / 100000000)
    gainHi := (34356347 / 25000000)
    shiftedGain := (1374253879 / 1000000000)
    lowerLo := (7398361069 / 10000000000)
    lowerHi := (7411089357 / 10000000000)
    upperLo := (13131307917 / 10000000000)
    upperHi := (525998943 / 400000000)
    trialLo := (3705544677 / 5000000000)
    trialHi := (164141349 / 125000000)
  }
  pair23 := {
    gainLo := (3652511 / 3125000)
    gainHi := (116917569 / 100000000)
    shiftedGain := (1169175689 / 1000000000)
    lowerLo := (125478239 / 312500000)
    lowerHi := (4025753931 / 10000000000)
    upperLo := (8055808719 / 10000000000)
    upperHi := (4033519221 / 5000000000)
    trialLo := (503219241 / 1250000000)
    trialHi := (4027904361 / 5000000000)
  }
  aBox := ((632974377 / 1000000000), (1270214311 / 2000000000))
  bBox := ((4355222929 / 5000000000), (4367064893 / 5000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (1831433 / 80000000)
  costHi := (14884123 / 640000000)
  pair12 := {
    gainLo := (137358829 / 100000000)
    gainHi := (68696007 / 50000000)
    shiftedGain := (1373920139 / 1000000000)
    lowerLo := (3692889439 / 5000000000)
    lowerHi := (1849590553 / 2500000000)
    upperLo := (13149971897 / 10000000000)
    upperHi := (6584231793 / 5000000000)
    trialLo := (7398362209 / 10000000000)
    trialHi := (131499719 / 100000000)
  }
  pair23 := {
    gainLo := (23368671 / 20000000)
    gainHi := (23376071 / 20000000)
    shiftedGain := (1168803549 / 1000000000)
    lowerLo := (2002482071 / 5000000000)
    lowerHi := (1003826123 / 2500000000)
    upperLo := (252094923 / 312500000)
    upperHi := (4039075523 / 5000000000)
    trialLo := (4015304489 / 10000000000)
    trialHi := (8067037539 / 10000000000)
  }
  aBox := ((630893811 / 1000000000), (6329745569 / 10000000000))
  bBox := ((2183531947 / 2500000000), (1751455639 / 2000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (14884123 / 640000000)
  costHi := (7558391 / 320000000)
  pair12 := {
    gainLo := (137325833 / 100000000)
    gainHi := (8584927 / 6250000)
    shiftedGain := (1373588319 / 1000000000)
    lowerLo := (7373337019 / 10000000000)
    lowerHi := (461611251 / 625000000)
    upperLo := (6584230957 / 5000000000)
    upperHi := (329669631 / 250000000)
    trialLo := (7385780013 / 10000000000)
    trialHi := (13168461917 / 10000000000)
  }
  pair23 := {
    gainLo := (29201643 / 25000000)
    gainHi := (58421679 / 50000000)
    shiftedGain := (1168433579 / 1000000000)
    lowerLo := (1997366039 / 5000000000)
    lowerHi := (2002482491 / 5000000000)
    upperLo := (8078150143 / 10000000000)
    upperHi := (2022287503 / 2500000000)
    trialLo := (4004964979 / 10000000000)
    trialHi := (4039075073 / 5000000000)
  }
  aBox := ((1257724493 / 2000000000), (50471519 / 80000000))
  bBox := ((875727623 / 1000000000), (4389961843 / 5000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (7558391 / 320000000)
  costHi := (15349441 / 640000000)
  pair12 := {
    gainLo := (6864651 / 5000000)
    gainHi := (34331459 / 25000000)
    shiftedGain := (1373258359 / 1000000000)
    lowerLo := (7361032117 / 10000000000)
    lowerHi := (147466763 / 200000000)
    upperLo := (6593391787 / 5000000000)
    upperHi := (13204942369 / 10000000000)
    trialLo := (7373338147 / 10000000000)
    trialHi := (13186783577 / 10000000000)
  }
  pair23 := {
    gainLo := (116769999 / 100000000)
    gainHi := (4672263 / 4000000)
    shiftedGain := (1168065749 / 1000000000)
    lowerLo := (3984604759 / 10000000000)
    lowerHi := (3994732913 / 10000000000)
    upperLo := (4044574557 / 5000000000)
    upperHi := (8100038143 / 10000000000)
    trialLo := (399473291 / 1000000000)
    trialHi := (8089149117 / 10000000000)
  }
  aBox := ((12243691 / 19531250), (6288624199 / 10000000000))
  bBox := ((8779921751 / 10000000000), (8802093527 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (15349441 / 640000000)
  costHi := (155821 / 6400000)
  pair12 := {
    gainLo := (137260387 / 100000000)
    gainHi := (137293023 / 100000000)
    shiftedGain := (1372930229 / 1000000000)
    lowerLo := (3674430447 / 5000000000)
    lowerHi := (3680516621 / 5000000000)
    upperLo := (3301235177 / 2500000000)
    upperHi := (13222938711 / 10000000000)
    trialLo := (7361033239 / 10000000000)
    trialHi := (13204940711 / 10000000000)
  }
  pair23 := {
    gainLo := (11673363 / 10000000)
    gainHi := (58385001 / 50000000)
    shiftedGain := (1167700019 / 1000000000)
    lowerLo := (62102797 / 156250000)
    lowerHi := (3984605591 / 10000000000)
    upperLo := (8100037249 / 10000000000)
    upperHi := (202770469 / 250000000)
    trialLo := (996151397 / 2500000000)
    trialHi := (2025009313 / 2500000000)
  }
  aBox := ((781169349 / 1250000000), (6268771497 / 10000000000))
  bBox := ((8802091621 / 10000000000), (882381331 / 1000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (155821 / 6400000)
  costHi := (15814759 / 640000000)
  pair12 := {
    gainLo := (13722793 / 10000000)
    gainHi := (13726039 / 10000000)
    shiftedGain := (1372603899 / 1000000000)
    lowerLo := (733681979 / 1000000000)
    lowerHi := (7348862013 / 10000000000)
    upperLo := (13222937057 / 10000000000)
    upperHi := (13240778469 / 10000000000)
    trialLo := (734886201 / 1000000000)
    trialHi := (661146853 / 500000000)
  }
  pair23 := {
    gainLo := (58348731 / 50000000)
    gainHi := (116733633 / 100000000)
    shiftedGain := (1167336329 / 1000000000)
    lowerLo := (991163137 / 2500000000)
    lowerHi := (3974579837 / 10000000000)
    upperLo := (811081787 / 1000000000)
    upperHi := (8121494227 / 10000000000)
    trialLo := (1987289917 / 5000000000)
    trialHi := (8110817873 / 10000000000)
  }
  aBox := ((6230354777 / 10000000000), (6249356469 / 10000000000))
  bBox := ((1102976429 / 1250000000), (2211276487 / 2500000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (15814759 / 640000000)
  costHi := (8023709 / 320000000)
  pair12 := {
    gainLo := (68597823 / 50000000)
    gainHi := (137227933 / 100000000)
    shiftedGain := (1372279329 / 1000000000)
    lowerLo := (3662452853 / 5000000000)
    lowerHi := (7336820903 / 10000000000)
    upperLo := (662038841 / 500000000)
    upperHi := (2651693041 / 2000000000)
    trialLo := (73368209 / 100000000)
    trialHi := (13240776823 / 10000000000)
  }
  pair23 := {
    gainLo := (29165373 / 25000000)
    gainHi := (23339493 / 20000000)
    shiftedGain := (1166974649 / 1000000000)
    lowerLo := (790964631 / 2000000000)
    lowerHi := (991163343 / 2500000000)
    upperLo := (406074667 / 500000000)
    upperHi := (4066033423 / 5000000000)
    trialLo := (3964653369 / 10000000000)
    trialHi := (8121493343 / 10000000000)
  }
  aBox := ((3105874563 / 5000000000), (1557589107 / 2500000000))
  bBox := ((276409503 / 312500000), (4432996127 / 5000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (8023709 / 320000000)
  costHi := (16280077 / 640000000)
  pair12 := {
    gainLo := (137163531 / 100000000)
    gainHi := (137195649 / 100000000)
    shiftedGain := (1371956489 / 1000000000)
    lowerLo := (7313115259 / 10000000000)
    lowerHi := (7324906813 / 10000000000)
    upperLo := (13258463561 / 10000000000)
    upperHi := (3319000737 / 2500000000)
    trialLo := (732490681 / 1000000000)
    trialHi := (3314615891 / 2500000000)
  }
  pair23 := {
    gainLo := (29156429 / 25000000)
    gainHi := (23332299 / 20000000)
    shiftedGain := (1166614949 / 1000000000)
    lowerLo := (3945088393 / 10000000000)
    lowerHi := (494352997 / 1250000000)
    upperLo := (8132065963 / 10000000000)
    upperHi := (8142539157 / 10000000000)
    trialLo := (3954823973 / 10000000000)
    trialHi := (4066032983 / 5000000000)
  }
  aBox := ((1238703653 / 2000000000), (194117211 / 312500000))
  bBox := ((2216497607 / 2500000000), (277702877 / 312500000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (16280077 / 640000000)
  costHi := (516023 / 20000000)
  pair12 := {
    gainLo := (137131583 / 100000000)
    gainHi := (68581767 / 50000000)
    shiftedGain := (1371635339 / 1000000000)
    lowerLo := (7301445879 / 10000000000)
    lowerHi := (182827909 / 250000000)
    upperLo := (13276001309 / 10000000000)
    upperHi := (13293394559 / 10000000000)
    trialLo := (7313116357 / 10000000000)
    trialHi := (414875041 / 312500000)
  }
  pair23 := {
    gainLo := (11659013 / 10000000)
    gainHi := (116625719 / 100000000)
    shiftedGain := (1166257189 / 1000000000)
    lowerLo := (983861471 / 2500000000)
    lowerHi := (3945089211 / 10000000000)
    upperLo := (8142538277 / 10000000000)
    upperHi := (203822841 / 250000000)
    trialLo := (493136151 / 1250000000)
    trialHi := (203563457 / 250000000)
  }
  aBox := ((3087822293 / 5000000000), (6193519867 / 10000000000))
  bBox := ((8886490261 / 10000000000), (1113327897 / 1250000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (516023 / 20000000)
  costHi := (3349079 / 128000000)
  pair12 := {
    gainLo := (68549899 / 50000000)
    gainHi := (68565793 / 50000000)
    shiftedGain := (1371315859 / 1000000000)
    lowerLo := (7289894339 / 10000000000)
    lowerHi := (292057879 / 400000000)
    upperLo := (531735717 / 400000000)
    upperHi := (6655321957 / 5000000000)
    trialLo := (1825361743 / 2500000000)
    trialHi := (415418529 / 312500000)
  }
  pair23 := {
    gainLo := (11655473 / 10000000)
    gainHi := (116590133 / 100000000)
    shiftedGain := (1165901329 / 1000000000)
    lowerLo := (490736663 / 1250000000)
    lowerHi := (3935446699 / 10000000000)
    upperLo := (2038228191 / 2500000000)
    upperHi := (8163192719 / 10000000000)
    trialLo := (491930837 / 1250000000)
    trialHi := (8152912767 / 10000000000)
  }
  aBox := ((6158111229 / 10000000000), (3087823083 / 5000000000))
  bBox := ((2226655349 / 2500000000), (4463201357 / 5000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (3349079 / 128000000)
  costHi := (8489027 / 320000000)
  pair12 := {
    gainLo := (137068173 / 100000000)
    gainHi := (137099801 / 100000000)
    shiftedGain := (1370998009 / 1000000000)
    lowerLo := (7278457851 / 10000000000)
    lowerHi := (7289895429 / 10000000000)
    upperLo := (2662128457 / 2000000000)
    upperHi := (6663877137 / 5000000000)
    trialLo := (3644947713 / 5000000000)
    trialHi := (831915143 / 625000000)
  }
  pair23 := {
    gainLo := (58259757 / 50000000)
    gainHi := (116554733 / 100000000)
    shiftedGain := (1165547329 / 1000000000)
    lowerLo := (3916428919 / 10000000000)
    lowerHi := (785178823 / 2000000000)
    upperLo := (8163191847 / 10000000000)
    upperHi := (8173378189 / 10000000000)
    trialLo := (122684191 / 312500000)
    trialHi := (163263837 / 200000000)
  }
  aBox := ((6140903259 / 10000000000), (6158112787 / 10000000000))
  bBox := ((1785280191 / 2000000000), (8945845769 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (8489027 / 320000000)
  costHi := (17210713 / 640000000)
  pair12 := {
    gainLo := (27407341 / 20000000)
    gainHi := (8566761 / 6250000)
    shiftedGain := (1370681759 / 1000000000)
    lowerLo := (7267133697 / 10000000000)
    lowerHi := (909807367 / 1250000000)
    upperLo := (266555053 / 200000000)
    upperHi := (13344728833 / 10000000000)
    trialLo := (7278458933 / 10000000000)
    trialHi := (13327752653 / 10000000000)
  }
  pair23 := {
    gainLo := (58242239 / 50000000)
    gainHi := (116519517 / 100000000)
    shiftedGain := (1165195169 / 1000000000)
    lowerLo := (1953525251 / 5000000000)
    lowerHi := (1958214863 / 5000000000)
    upperLo := (204334433 / 250000000)
    upperHi := (65467779 / 80000000)
    trialLo := (3916429723 / 10000000000)
    trialHi := (8173377323 / 10000000000)
  }
  aBox := ((979841 / 1600000), (6140904797 / 10000000000))
  bBox := ((8945844031 / 10000000000), (2241241749 / 2500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (17210713 / 640000000)
  costHi := (4360843 / 160000000)
  pair12 := {
    gainLo := (8562837 / 6250000)
    gainHi := (34259177 / 25000000)
    shiftedGain := (1370367079 / 1000000000)
    lowerLo := (7255919579 / 10000000000)
    lowerHi := (7267134777 / 10000000000)
    upperLo := (6672363607 / 5000000000)
    upperHi := (6680785093 / 5000000000)
    trialLo := (3633567387 / 5000000000)
    trialHi := (13344727217 / 10000000000)
  }
  pair23 := {
    gainLo := (58224809 / 50000000)
    gainHi := (116484481 / 100000000)
    shiftedGain := (1164844809 / 1000000000)
    lowerLo := (1948877939 / 5000000000)
    lowerHi := (3907051307 / 10000000000)
    upperLo := (818347151 / 1000000000)
    upperHi := (8193477553 / 10000000000)
    trialLo := (488381413 / 1250000000)
    trialHi := (8183471513 / 10000000000)
  }
  aBox := ((6107406963 / 10000000000), (765500971 / 1250000000))
  bBox := ((4482482639 / 5000000000), (2245944957 / 2500000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (4360843 / 160000000)
  costHi := (17676031 / 640000000)
  pair12 := {
    gainLo := (136974231 / 100000000)
    gainHi := (27401079 / 20000000)
    shiftedGain := (1370053949 / 1000000000)
    lowerLo := (905601613 / 1250000000)
    lowerHi := (3627960327 / 5000000000)
    upperLo := (13361568571 / 10000000000)
    upperHi := (3344570351 / 2500000000)
    trialLo := (7255920651 / 10000000000)
    trialHi := (6680784287 / 5000000000)
  }
  pair23 := {
    gainLo := (116414933 / 100000000)
    gainHi := (116449621 / 100000000)
    shiftedGain := (1164496209 / 1000000000)
    lowerLo := (3888543711 / 10000000000)
    lowerHi := (3897756679 / 10000000000)
    upperLo := (8193476691 / 10000000000)
    upperHi := (1640679019 / 2000000000)
    trialLo := (974439169 / 2500000000)
    trialHi := (4096738347 / 5000000000)
  }
  aBox := ((609109349 / 1000000000), (3053704231 / 5000000000))
  bBox := ((8983778129 / 10000000000), (90022963 / 100000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (17676031 / 640000000)
  costHi := (1790869 / 64000000)
  pair12 := {
    gainLo := (6847161 / 5000000)
    gainHi := (68487117 / 50000000)
    shiftedGain := (1369742339 / 1000000000)
    lowerLo := (723381149 / 1000000000)
    lowerHi := (3622406987 / 5000000000)
    upperLo := (2675655959 / 2000000000)
    upperHi := (13394864971 / 10000000000)
    trialLo := (7244813971 / 10000000000)
    trialHi := (6689139899 / 5000000000)
  }
  pair23 := {
    gainLo := (116380419 / 100000000)
    gainHi := (14551867 / 12500000)
    shiftedGain := (1164149359 / 1000000000)
    lowerLo := (969852977 / 2500000000)
    lowerHi := (3888544509 / 10000000000)
    upperLo := (2050848559 / 2500000000)
    upperHi := (4106613597 / 5000000000)
    trialLo := (1944272253 / 5000000000)
    trialHi := (8203394239 / 10000000000)
  }
  aBox := ((6075054179 / 10000000000), (6091094971 / 10000000000))
  bBox := ((4501147309 / 5000000000), (9020528257 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (1790869 / 64000000)
  costHi := (18141349 / 640000000)
  pair12 := {
    gainLo := (27382471 / 20000000)
    gainHi := (136943223 / 100000000)
    shiftedGain := (1369432229 / 1000000000)
    lowerLo := (7222912503 / 10000000000)
    lowerHi := (3616906277 / 5000000000)
    upperLo := (6697431683 / 5000000000)
    upperHi := (670566219 / 500000000)
    trialLo := (7233812551 / 10000000000)
    trialHi := (13394863369 / 10000000000)
  }
  pair23 := {
    gainLo := (116346073 / 100000000)
    gainHi := (58190211 / 50000000)
    shiftedGain := (1163804219 / 1000000000)
    lowerLo := (3870358681 / 10000000000)
    lowerHi := (3879412703 / 10000000000)
    upperLo := (4106613169 / 5000000000)
    upperHi := (256967991 / 312500000)
    trialLo := (38794127 / 100000000)
    trialHi := (8213226341 / 10000000000)
  }
  aBox := ((1211855567 / 2000000000), (3037527821 / 5000000000))
  bBox := ((9020526593 / 10000000000), (2259621781 / 2500000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (18141349 / 640000000)
  costHi := (2296751 / 80000000)
  pair12 := {
    gainLo := (27376327 / 20000000)
    gainHi := (68456179 / 50000000)
    shiftedGain := (1369123579 / 1000000000)
    lowerLo := (3606057113 / 5000000000)
    lowerHi := (7222913563 / 10000000000)
    upperLo := (13411322779 / 10000000000)
    upperHi := (13427661473 / 10000000000)
    trialLo := (180572839 / 250000000)
    trialHi := (6705661391 / 5000000000)
  }
  pair23 := {
    gainLo := (29077973 / 25000000)
    gainHi := (29086519 / 25000000)
    shiftedGain := (1163460759 / 1000000000)
    lowerLo := (3861382283 / 10000000000)
    lowerHi := (1935179737 / 5000000000)
    upperLo := (8222974859 / 10000000000)
    upperHi := (8232642477 / 10000000000)
    trialLo := (3870359471 / 10000000000)
    trialHi := (4111487431 / 5000000000)
  }
  aBox := ((6043754627 / 10000000000), (3029639641 / 5000000000))
  bBox := ((9038485477 / 10000000000), (4528091429 / 5000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (2296751 / 80000000)
  costHi := (18606667 / 640000000)
  pair12 := {
    gainLo := (8553191 / 6250000)
    gainHi := (68440819 / 50000000)
    shiftedGain := (1368816379 / 1000000000)
    lowerLo := (3600706967 / 5000000000)
    lowerHi := (7212115281 / 10000000000)
    upperLo := (13427659877 / 10000000000)
    upperHi := (13443879641 / 10000000000)
    trialLo := (3606057639 / 5000000000)
    trialHi := (335691497 / 250000000)
  }
  pair23 := {
    gainLo := (58138937 / 50000000)
    gainHi := (23262379 / 20000000)
    shiftedGain := (1163118949 / 1000000000)
    lowerLo := (1926240631 / 5000000000)
    lowerHi := (3861383073 / 10000000000)
    upperLo := (8232641627 / 10000000000)
    upperHi := (4121114497 / 5000000000)
    trialLo := (386138307 / 1000000000)
    trialHi := (823264163 / 1000000000)
  }
  aBox := ((1205694963 / 2000000000), (6043756057 / 10000000000))
  bBox := ((2264045307 / 2500000000), (1814725079 / 2000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (3430207 / 160000000) (18606667 / 640000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells02
