import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells05
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (57454667 / 1280000000)
  costHi := (28843663 / 640000000)
  pair12 := {
    gainLo := (16952403 / 12500000)
    gainHi := (33908049 / 25000000)
    shiftedGain := (1356321959 / 1000000000)
    lowerLo := (1360910407 / 2000000000)
    lowerHi := (6808432369 / 10000000000)
    upperLo := (14060527229 / 10000000000)
    upperHi := (7033413997 / 5000000000)
    trialLo := (3404216183 / 5000000000)
    trialHi := (109847869 / 78125000)
  }
  pair23 := {
    gainLo := (114911667 / 100000000)
    gainHi := (14365751 / 12500000)
    shiftedGain := (1149260079 / 1000000000)
    lowerLo := (879403091 / 2500000000)
    lowerHi := (3520933051 / 10000000000)
    upperLo := (1719932349 / 2000000000)
    upperHi := (344129677 / 400000000)
    trialLo := (440116631 / 1250000000)
    trialHi := (2149915437 / 2500000000)
  }
  aBox := ((5512528643 / 10000000000), (1103445393 / 2000000000))
  bBox := ((483561809 / 500000000), (9676855061 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (28843663 / 640000000)
  costHi := (11583997 / 256000000)
  pair12 := {
    gainLo := (5424251 / 4000000)
    gainHi := (135619227 / 100000000)
    shiftedGain := (1356192269 / 1000000000)
    lowerLo := (6800684073 / 10000000000)
    lowerHi := (1360910587 / 2000000000)
    upperLo := (7033413267 / 5000000000)
    upperHi := (3518278239 / 2500000000)
    trialLo := (1701138233 / 2500000000)
    trialHi := (14066826537 / 10000000000)
  }
  pair23 := {
    gainLo := (114897353 / 100000000)
    gainHi := (11491167 / 10000000)
    shiftedGain := (1149116699 / 1000000000)
    lowerLo := (351430143 / 1000000000)
    lowerHi := (3517613061 / 10000000000)
    upperLo := (4301620587 / 5000000000)
    upperHi := (8606811527 / 10000000000)
    trialLo := (1758806529 / 5000000000)
    trialHi := (8603241177 / 10000000000)
  }
  aBox := ((5507850383 / 10000000000), (5512529677 / 10000000000))
  bBox := ((387074153 / 400000000), (302576633 / 312500000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (11583997 / 256000000)
  costHi := (14538161 / 320000000)
  pair12 := {
    gainLo := (67796673 / 50000000)
    gainHi := (67803139 / 50000000)
    shiftedGain := (1356062779 / 1000000000)
    lowerLo := (6796827533 / 10000000000)
    lowerHi := (6800684971 / 10000000000)
    upperLo := (7036555749 / 5000000000)
    upperHi := (14079383621 / 10000000000)
    trialLo := (850085621 / 1250000000)
    trialHi := (14073111501 / 10000000000)
  }
  pair23 := {
    gainLo := (5744153 / 5000000)
    gainHi := (28724339 / 25000000)
    shiftedGain := (1148973559 / 1000000000)
    lowerLo := (140439953 / 400000000)
    lowerHi := (1757151063 / 5000000000)
    upperLo := (1075851347 / 1250000000)
    upperHi := (2152593021 / 2500000000)
    trialLo := (3514302123 / 10000000000)
    trialHi := (8606810779 / 10000000000)
  }
  aBox := ((2751595247 / 5000000000), (2753925707 / 5000000000))
  bBox := ((4841225511 / 5000000000), (9688029757 / 10000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (14538161 / 320000000)
  costHi := (58385303 / 1280000000)
  pair12 := {
    gainLo := (33895109 / 25000000)
    gainHi := (135593349 / 100000000)
    shiftedGain := (1355933489 / 1000000000)
    lowerLo := (679298207 / 1000000000)
    lowerHi := (679682843 / 1000000000)
    upperLo := (14079382163 / 10000000000)
    upperHi := (3521410129 / 2500000000)
    trialLo := (6796828427 / 10000000000)
    trialHi := (7039691083 / 5000000000)
  }
  pair23 := {
    gainLo := (114868791 / 100000000)
    gainHi := (114883063 / 100000000)
    shiftedGain := (1148830629 / 1000000000)
    lowerLo := (3507705211 / 10000000000)
    lowerHi := (3510999521 / 10000000000)
    upperLo := (4305185667 / 5000000000)
    upperHi := (4306961441 / 5000000000)
    trialLo := (1755499759 / 5000000000)
    trialHi := (8610371337 / 10000000000)
  }
  aBox := ((1099709837 / 2000000000), (5503191523 / 10000000000))
  bBox := ((4844014263 / 5000000000), (969358729 / 1000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (58385303 / 1280000000)
  costHi := (29308981 / 640000000)
  pair12 := {
    gainLo := (67783773 / 50000000)
    gainHi := (135580439 / 100000000)
    shiftedGain := (1355804389 / 1000000000)
    lowerLo := (212160873 / 312500000)
    lowerHi := (3396491483 / 5000000000)
    upperLo := (14085639059 / 10000000000)
    upperHi := (8807427 / 6250000)
    trialLo := (6792982963 / 10000000000)
    trialHi := (7042819531 / 5000000000)
  }
  pair23 := {
    gainLo := (7178409 / 6250000)
    gainHi := (57434397 / 50000000)
    shiftedGain := (1148687939 / 1000000000)
    lowerLo := (3504420093 / 10000000000)
    lowerHi := (1753852953 / 5000000000)
    upperLo := (8613922133 / 10000000000)
    upperHi := (8617464453 / 10000000000)
    trialLo := (3507705903 / 10000000000)
    trialHi := (1076740267 / 1250000000)
  }
  aBox := ((5493926149 / 10000000000), (5498550211 / 10000000000))
  bBox := ((9693586061 / 10000000000), (9699125193 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (29308981 / 640000000)
  costHi := (58850621 / 1280000000)
  pair12 := {
    gainLo := (5422187 / 4000000)
    gainHi := (135567549 / 100000000)
    shiftedGain := (1355675489 / 1000000000)
    lowerLo := (1696331197 / 2500000000)
    lowerHi := (6789148831 / 10000000000)
    upperLo := (2818376349 / 2000000000)
    upperHi := (70490561 / 50000000)
    trialLo := (1697287207 / 2500000000)
    trialHi := (3522970437 / 2500000000)
  }
  pair23 := {
    gainLo := (89719 / 78125)
    gainHi := (114854547 / 100000000)
    shiftedGain := (1148545469 / 1000000000)
    lowerLo := (350114367 / 1000000000)
    lowerHi := (3504420787 / 10000000000)
    upperLo := (1723492741 / 2000000000)
    upperHi := (8620996581 / 10000000000)
    trialLo := (219026299 / 625000000)
    trialHi := (2154365927 / 2500000000)
  }
  aBox := ((2744660627 / 5000000000), (5493927173 / 10000000000))
  bBox := ((9699123967 / 10000000000), (4852321799 / 5000000000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (58850621 / 1280000000)
  costHi := (738541 / 16000000)
  pair12 := {
    gainLo := (135541823 / 100000000)
    gainHi := (67777339 / 50000000)
    shiftedGain := (1355546779 / 1000000000)
    lowerLo := (339075629 / 500000000)
    lowerHi := (6785325681 / 10000000000)
    upperLo := (7049055373 / 5000000000)
    upperHi := (14104327559 / 10000000000)
    trialLo := (3392662839 / 5000000000)
    trialHi := (14098110749 / 10000000000)
  }
  pair23 := {
    gainLo := (114826117 / 100000000)
    gainHi := (114840323 / 100000000)
    shiftedGain := (1148403229 / 1000000000)
    lowerLo := (69957509 / 200000000)
    lowerHi := (875286091 / 2500000000)
    upperLo := (8620995833 / 10000000000)
    upperHi := (4312259897 / 5000000000)
    trialLo := (3501144361 / 10000000000)
    trialHi := (2155248959 / 2500000000)
  }
  aBox := ((342795877 / 625000000), (1372330569 / 2500000000))
  bBox := ((4852321187 / 5000000000), (9710143041 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (738541 / 16000000)
  costHi := (59315939 / 1280000000)
  pair12 := {
    gainLo := (13552899 / 10000000)
    gainHi := (67770913 / 50000000)
    shiftedGain := (1355418259 / 1000000000)
    lowerLo := (1694427817 / 2500000000)
    lowerHi := (26490287 / 39062500)
    upperLo := (2820865221 / 2000000000)
    upperHi := (3527632329 / 2500000000)
    trialLo := (6781513469 / 10000000000)
    trialHi := (3526081527 / 2500000000)
  }
  pair23 := {
    gainLo := (57405969 / 50000000)
    gainHi := (2870653 / 2500000)
    shiftedGain := (1148261199 / 1000000000)
    lowerLo := (873654023 / 2500000000)
    lowerHi := (3497876143 / 10000000000)
    upperLo := (8624519047 / 10000000000)
    upperHi := (8628033381 / 10000000000)
    trialLo := (174893807 / 500000000)
    trialHi := (172490381 / 200000000)
  }
  aBox := ((5480164863 / 10000000000), (5484735051 / 10000000000))
  bBox := ((485507091 / 500000000), (15180661 / 15625000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (59315939 / 1280000000)
  costHi := (29774299 / 640000000)
  pair12 := {
    gainLo := (135516177 / 100000000)
    gainHi := (135528993 / 100000000)
    shiftedGain := (1355289929 / 1000000000)
    lowerLo := (6773921103 / 10000000000)
    lowerHi := (6777712159 / 10000000000)
    upperLo := (1763815983 / 1250000000)
    upperHi := (14116717031 / 10000000000)
    trialLo := (1694428039 / 2500000000)
    trialHi := (14110527867 / 10000000000)
  }
  pair23 := {
    gainLo := (5739889 / 5000000)
    gainHi := (114811941 / 100000000)
    shiftedGain := (1148119409 / 1000000000)
    lowerLo := (872841219 / 2500000000)
    lowerHi := (698923357 / 2000000000)
    upperLo := (1725606527 / 2000000000)
    upperHi := (2157884529 / 2500000000)
    trialLo := (1747308391 / 5000000000)
    trialHi := (4314016319 / 5000000000)
  }
  aBox := ((2737806641 / 5000000000), (137004147 / 250000000))
  bBox := ((9715621821 / 10000000000), (303783879 / 312500000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (29774299 / 640000000)
  costHi := (59781257 / 1280000000)
  pair12 := {
    gainLo := (67751691 / 50000000)
    gainHi := (6775809 / 5000000)
    shiftedGain := (1355161799 / 1000000000)
    lowerLo := (135402829 / 200000000)
    lowerHi := (6773921993 / 10000000000)
    upperLo := (705835779 / 500000000)
    upperHi := (14122891711 / 10000000000)
    trialLo := (677392199 / 1000000000)
    trialHi := (14116715583 / 10000000000)
  }
  pair23 := {
    gainLo := (28695911 / 25000000)
    gainHi := (114797783 / 100000000)
    shiftedGain := (1147977829 / 1000000000)
    lowerLo := (3488122001 / 10000000000)
    lowerHi := (54552587 / 156250000)
    upperLo := (863153737 / 1000000000)
    upperHi := (8635033783 / 10000000000)
    trialLo := (698273113 / 2000000000)
    trialHi := (8631537373 / 10000000000)
  }
  aBox := ((5471078997 / 10000000000), (5475614297 / 10000000000))
  bBox := ((9721082911 / 10000000000), (9726526629 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (59781257 / 1280000000)
  costHi := (15003479 / 320000000)
  pair12 := {
    gainLo := (135490607 / 100000000)
    gainHi := (27100677 / 20000000)
    shiftedGain := (1355033849 / 1000000000)
    lowerLo := (845796607 / 1250000000)
    lowerHi := (6770142339 / 10000000000)
    upperLo := (14122890261 / 10000000000)
    upperHi := (1412905243 / 1000000000)
    trialLo := (52891737 / 78125000)
    trialHi := (1765361283 / 1250000000)
  }
  pair23 := {
    gainLo := (11476953 / 10000000)
    gainHi := (114783647 / 100000000)
    shiftedGain := (1147836469 / 1000000000)
    lowerLo := (3484887437 / 10000000000)
    lowerHi := (872030673 / 2500000000)
    upperLo := (8635033039 / 10000000000)
    upperHi := (4319260207 / 5000000000)
    trialLo := (3488122689 / 10000000000)
    trialHi := (4317516521 / 5000000000)
  }
  aBox := ((5466562223 / 10000000000), (5471080009 / 10000000000))
  bBox := ((4863262707 / 5000000000), (9731950261 / 10000000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (15003479 / 320000000)
  costHi := (2409863 / 51200000)
  pair12 := {
    gainLo := (2709557 / 2000000)
    gainHi := (13549061 / 10000000)
    shiftedGain := (1354906099 / 1000000000)
    lowerLo := (211331709 / 312500000)
    lowerHi := (422898359 / 625000000)
    upperLo := (14129050981 / 10000000000)
    upperHi := (14135200193 / 10000000000)
    trialLo := (6766373741 / 10000000000)
    trialHi := (1766131373 / 1250000000)
  }
  pair23 := {
    gainLo := (57377719 / 50000000)
    gainHi := (114769533 / 100000000)
    shiftedGain := (1147695329 / 1000000000)
    lowerLo := (1740830577 / 5000000000)
    lowerHi := (3484888127 / 10000000000)
    upperLo := (863851967 / 1000000000)
    upperHi := (4320999019 / 5000000000)
    trialLo := (871222031 / 2500000000)
    trialHi := (8638519673 / 10000000000)
  }
  aBox := ((5462062501 / 10000000000), (170830101 / 312500000))
  bBox := ((9731949049 / 10000000000), (9737355549 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (2409863 / 51200000)
  costHi := (30239617 / 640000000)
  pair12 := {
    gainLo := (16933139 / 12500000)
    gainHi := (135477853 / 100000000)
    shiftedGain := (1354778529 / 1000000000)
    lowerLo := (3379433599 / 5000000000)
    lowerHi := (3381307787 / 5000000000)
    upperLo := (2827039749 / 2000000000)
    upperHi := (7070667279 / 5000000000)
    trialLo := (6762615571 / 10000000000)
    trialHi := (3533799687 / 2500000000)
  }
  pair23 := {
    gainLo := (14342671 / 12500000)
    gainHi := (114755441 / 100000000)
    shiftedGain := (1147554409 / 1000000000)
    lowerLo := (1739221561 / 5000000000)
    lowerHi := (3481661843 / 10000000000)
    upperLo := (1728399459 / 2000000000)
    upperHi := (8645466687 / 10000000000)
    trialLo := (43520773 / 125000000)
    trialHi := (4320998649 / 5000000000)
  }
  aBox := ((2728789941 / 5000000000), (5462063509 / 10000000000))
  bBox := ((9737354339 / 10000000000), (974274241 / 1000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (30239617 / 640000000)
  costHi := (60711893 / 1280000000)
  pair12 := {
    gainLo := (16931549 / 12500000)
    gainHi := (27093023 / 20000000)
    shiftedGain := (1354651149 / 1000000000)
    lowerLo := (6755130049 / 10000000000)
    lowerHi := (6758868083 / 10000000000)
    upperLo := (14141333111 / 10000000000)
    upperHi := (2829491209 / 2000000000)
    trialLo := (84485851 / 125000000)
    trialHi := (7070666557 / 5000000000)
  }
  pair23 := {
    gainLo := (114727319 / 100000000)
    gainHi := (114741371 / 100000000)
    shiftedGain := (1147413709 / 1000000000)
    lowerLo := (868808271 / 2500000000)
    lowerHi := (3478443811 / 10000000000)
    upperLo := (1729093189 / 2000000000)
    upperHi := (8648926637 / 10000000000)
    trialLo := (108701369 / 312500000)
    trialHi := (2161366487 / 2500000000)
  }
  aBox := ((2726556957 / 5000000000), (5457580887 / 10000000000))
  bBox := ((4871370601 / 5000000000), (9748111361 / 10000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (60711893 / 1280000000)
  costHi := (7618069 / 160000000)
  pair12 := {
    gainLo := (135439691 / 100000000)
    gainHi := (27090479 / 20000000)
    shiftedGain := (1354523949 / 1000000000)
    lowerLo := (1350280699 / 2000000000)
    lowerHi := (6755130933 / 10000000000)
    upperLo := (7073727299 / 5000000000)
    upperHi := (1415356421 / 1000000000)
    trialLo := (675513093 / 1000000000)
    trialHi := (14147454601 / 10000000000)
  }
  pair23 := {
    gainLo := (28678323 / 25000000)
    gainHi := (57363661 / 50000000)
    shiftedGain := (1147273219 / 1000000000)
    lowerLo := (86800781 / 250000000)
    lowerHi := (868808443 / 2500000000)
    upperLo := (1081115737 / 1250000000)
    upperHi := (1081547209 / 1250000000)
    trialLo := (3475233769 / 10000000000)
    trialHi := (8648925899 / 10000000000)
  }
  aBox := ((5448664817 / 10000000000), (5453114917 / 10000000000))
  bBox := ((2437027539 / 2500000000), (2438365529 / 2500000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (7618069 / 160000000)
  costHi := (61177211 / 1280000000)
  pair12 := {
    gainLo := (135427009 / 100000000)
    gainHi := (67719847 / 50000000)
    shiftedGain := (1354396939 / 1000000000)
    lowerLo := (6747687493 / 10000000000)
    lowerHi := (3375702189 / 5000000000)
    upperLo := (2830712553 / 2000000000)
    upperHi := (7079829547 / 5000000000)
    trialLo := (10802247 / 16000000)
    trialHi := (884597673 / 625000000)
  }
  pair23 := {
    gainLo := (57349643 / 50000000)
    gainHi := (22942659 / 20000000)
    shiftedGain := (1147132949 / 1000000000)
    lowerLo := (3468837331 / 10000000000)
    lowerHi := (3472031927 / 10000000000)
    upperLo := (8652376931 / 10000000000)
    upperHi := (8655820067 / 10000000000)
    trialLo := (868007981 / 2500000000)
    trialHi := (4326188467 / 5000000000)
  }
  aBox := ((1361058077 / 2500000000), (5448665817 / 10000000000))
  bBox := ((9753460913 / 10000000000), (975879499 / 1000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (61177211 / 1280000000)
  costHi := (6140987 / 128000000)
  pair12 := {
    gainLo := (27082869 / 20000000)
    gainHi := (33856753 / 25000000)
    shiftedGain := (1354270119 / 1000000000)
    lowerLo := (6743981709 / 10000000000)
    lowerHi := (53981507 / 80000000)
    upperLo := (283193153 / 200000000)
    upperHi := (7082870607 / 5000000000)
    trialLo := (1686922093 / 2500000000)
    trialHi := (14159657653 / 10000000000)
  }
  pair23 := {
    gainLo := (114685301 / 100000000)
    gainHi := (114699289 / 100000000)
    shiftedGain := (1146992889 / 1000000000)
    lowerLo := (3465651331 / 10000000000)
    lowerHi := (1734419009 / 5000000000)
    upperLo := (8655819327 / 10000000000)
    upperHi := (173185077 / 200000000)
    trialLo := (693767603 / 2000000000)
    trialHi := (865581933 / 1000000000)
  }
  aBox := ((5439816111 / 10000000000), (5444233307 / 10000000000))
  bBox := ((9758793789 / 10000000000), (9764110293 / 10000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (6140987 / 128000000)
  costHi := (61642529 / 1280000000)
  pair12 := {
    gainLo := (135401699 / 100000000)
    gainHi := (33853587 / 25000000)
    shiftedGain := (1354143479 / 1000000000)
    lowerLo := (6740286103 / 10000000000)
    lowerHi := (6743982589 / 10000000000)
    upperLo := (14165739771 / 10000000000)
    upperHi := (885738163 / 625000000)
    trialLo := (3371991293 / 5000000000)
    trialHi := (7082869887 / 5000000000)
  }
  pair23 := {
    gainLo := (114671337 / 100000000)
    gainHi := (14335663 / 12500000)
    shiftedGain := (1146853039 / 1000000000)
    lowerLo := (865618303 / 2500000000)
    lowerHi := (3465652017 / 10000000000)
    upperLo := (8659253111 / 10000000000)
    upperHi := (2165669763 / 2500000000)
    trialLo := (1732826007 / 5000000000)
    trialHi := (4329626557 / 5000000000)
  }
  aBox := ((1358854029 / 2500000000), (1359954277 / 2500000000))
  bBox := ((4882054547 / 5000000000), (1953881627 / 2000000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (61642529 / 1280000000)
  costHi := (15468797 / 320000000)
  pair12 := {
    gainLo := (135389071 / 100000000)
    gainHi := (67700851 / 50000000)
    shiftedGain := (1354017019 / 1000000000)
    lowerLo := (1684150159 / 2500000000)
    lowerHi := (6740286983 / 10000000000)
    upperLo := (7085904583 / 5000000000)
    upperHi := (886116707 / 625000000)
    trialLo := (337014349 / 500000000)
    trialHi := (14171809169 / 10000000000)
  }
  pair23 := {
    gainLo := (22931479 / 20000000)
    gainHi := (5733567 / 5000000)
    shiftedGain := (1146713399 / 1000000000)
    lowerLo := (3459303173 / 10000000000)
    lowerHi := (3462473897 / 10000000000)
    upperLo := (8662678313 / 10000000000)
    upperHi := (4333047727 / 5000000000)
    trialLo := (1731236947 / 5000000000)
    trialHi := (2165669579 / 2500000000)
  }
  aBox := ((271551619 / 500000000), (543541711 / 1000000000))
  bBox := ((4884703469 / 5000000000), (390987537 / 400000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (15468797 / 320000000)
  costHi := (62107847 / 1280000000)
  pair12 := {
    gainLo := (135376461 / 100000000)
    gainHi := (67694537 / 50000000)
    shiftedGain := (1353890739 / 1000000000)
    lowerLo := (1683231317 / 2500000000)
    lowerHi := (3368300757 / 5000000000)
    upperLo := (14177865871 / 10000000000)
    upperHi := (3545977841 / 2500000000)
    trialLo := (6736601511 / 10000000000)
    trialHi := (7088932937 / 5000000000)
  }
  pair23 := {
    gainLo := (114643473 / 100000000)
    gainHi := (57328699 / 50000000)
    shiftedGain := (1146573979 / 1000000000)
    lowerLo := (3456140731 / 10000000000)
    lowerHi := (3459303857 / 10000000000)
    upperLo := (2166523679 / 2500000000)
    upperHi := (1083687947 / 1250000000)
    trialLo := (1729651927 / 5000000000)
    trialHi := (8666094719 / 10000000000)
  }
  aBox := ((1085332893 / 2000000000), (1357758343 / 2500000000))
  bBox := ((9774687231 / 10000000000), (9779951667 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (62107847 / 1280000000)
  costHi := (31170253 / 640000000)
  pair12 := {
    gainLo := (135363869 / 100000000)
    gainHi := (8461029 / 6250000)
    shiftedGain := (1353764639 / 1000000000)
    lowerLo := (6729259959 / 10000000000)
    lowerHi := (1346585229 / 2000000000)
    upperLo := (14183909923 / 10000000000)
    upperHi := (7094971399 / 5000000000)
    trialLo := (3366463071 / 5000000000)
    trialHi := (7091954963 / 5000000000)
  }
  pair23 := {
    gainLo := (114629573 / 100000000)
    gainHi := (28660869 / 25000000)
    shiftedGain := (1146434759 / 1000000000)
    lowerLo := (690597263 / 2000000000)
    lowerHi := (432017677 / 1250000000)
    upperLo := (8669502839 / 10000000000)
    upperHi := (1734580591 / 2000000000)
    trialLo := (3456141413 / 10000000000)
    trialHi := (4334751421 / 5000000000)
  }
  aBox := ((1084462519 / 2000000000), (2713332727 / 5000000000))
  bBox := ((391198019 / 400000000), (9785197571 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (31170253 / 640000000)
  costHi := (12514633 / 256000000)
  pair12 := {
    gainLo := (27070259 / 20000000)
    gainHi := (4230121 / 3125000)
    shiftedGain := (1353638719 / 1000000000)
    lowerLo := (6725604671 / 10000000000)
    lowerHi := (1345852167 / 2000000000)
    upperLo := (7094970679 / 5000000000)
    upperHi := (14195961651 / 10000000000)
    trialLo := (210289401 / 312500000)
    trialHi := (14189941361 / 10000000000)
  }
  pair23 := {
    gainLo := (114615693 / 100000000)
    gainHi := (14328697 / 12500000)
    shiftedGain := (1146295759 / 1000000000)
    lowerLo := (862459861 / 2500000000)
    lowerHi := (3452986999 / 10000000000)
    upperLo := (8672902219 / 10000000000)
    upperHi := (8676294109 / 10000000000)
    trialLo := (863246749 / 2500000000)
    trialHi := (4336451111 / 5000000000)
  }
  aBox := ((5417976337 / 10000000000), (2711156791 / 5000000000))
  bBox := ((9785196381 / 10000000000), (1958085327 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (12514633 / 256000000)
  costHi := (981341 / 20000000)
  pair12 := {
    gainLo := (135338739 / 100000000)
    gainHi := (67675649 / 50000000)
    shiftedGain := (1353512979 / 1000000000)
    lowerLo := (3360979683 / 5000000000)
    lowerHi := (3362802773 / 5000000000)
    upperLo := (3548990053 / 2500000000)
    upperHi := (14201967959 / 10000000000)
    trialLo := (6725605543 / 10000000000)
    trialHi := (2839192043 / 2000000000)
  }
  pair23 := {
    gainLo := (57300917 / 50000000)
    gainHi := (7163481 / 6250000)
    shiftedGain := (1146156959 / 1000000000)
    lowerLo := (3446700317 / 10000000000)
    lowerHi := (3449840127 / 10000000000)
    upperLo := (4338146687 / 5000000000)
    upperHi := (8679676821 / 10000000000)
    trialLo := (862460031 / 2500000000)
    trialHi := (8676293377 / 10000000000)
  }
  aBox := ((676706969 / 1250000000), (2708988661 / 5000000000))
  bBox := ((9790425447 / 10000000000), (1959127753 / 2000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (981341 / 20000000)
  costHi := (63038483 / 1280000000)
  pair12 := {
    gainLo := (135326201 / 100000000)
    gainHi := (67669371 / 50000000)
    shiftedGain := (1353387419 / 1000000000)
    lowerLo := (1679581001 / 2500000000)
    lowerHi := (6721960239 / 10000000000)
    upperLo := (14201966521 / 10000000000)
    upperHi := (3551990439 / 2500000000)
    trialLo := (1680490059 / 2500000000)
    trialHi := (3550491631 / 2500000000)
  }
  pair23 := {
    gainLo := (22917599 / 20000000)
    gainHi := (114601837 / 100000000)
    shiftedGain := (1146018369 / 1000000000)
    lowerLo := (3443568683 / 10000000000)
    lowerHi := (3446700999 / 10000000000)
    upperLo := (4339838043 / 5000000000)
    upperHi := (4341525681 / 5000000000)
    trialLo := (861675249 / 2500000000)
    trialHi := (8679676089 / 10000000000)
  }
  aBox := ((5409350577 / 10000000000), (169176773 / 312500000))
  bBox := ((9795637579 / 10000000000), (9800834259 / 10000000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (57454667 / 1280000000) (63038483 / 1280000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells05
