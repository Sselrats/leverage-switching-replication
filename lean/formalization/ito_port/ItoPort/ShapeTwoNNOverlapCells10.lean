import ItoPort.ShapeTwoNNBoxChecker

/-! Kernel-checked rational overlap cells. Candidate endpoints were proposed
by a numerical script; every bound below is proved by finite exact arithmetic. -/

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace ItoPort.ShapeTwoNNOverlapCells10
open Switching ShapeTwoNNBoxChecker ShapeTwoPairBoxChecker
open ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

def row0 : Row where
  costLo := (300779663 / 5120000000)
  costHi := (150506161 / 2560000000)
  pair12 := {
    gainLo := (134690883 / 100000000)
    gainHi := (134693813 / 100000000)
    shiftedGain := (1346938129 / 1000000000)
    lowerLo := (163497707 / 250000000)
    lowerHi := (6540706581 / 10000000000)
    upperLo := (14505607739 / 10000000000)
    upperHi := (14506967123 / 10000000000)
    trialLo := (3270353289 / 5000000000)
    trialHi := (7252803871 / 5000000000)
  }
  pair23 := {
    gainLo := (28472047 / 25000000)
    gainHi := (7118213 / 6250000)
    shiftedGain := (1138914079 / 1000000000)
    lowerLo := (657758527 / 2000000000)
    lowerHi := (1644744919 / 5000000000)
    upperLo := (4424459621 / 5000000000)
    upperHi := (110620861 / 125000000)
    trialLo := (657897967 / 2000000000)
    trialHi := (1769783849 / 2000000000)
  }
  aBox := ((520221867 / 1000000000), (2601564507 / 5000000000))
  bBox := ((2512995799 / 2500000000), (10053101759 / 10000000000))

theorem valid0 : row0.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row0, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row1 : Row where
  costLo := (150506161 / 2560000000)
  costHi := (301244981 / 5120000000)
  pair12 := {
    gainLo := (134687957 / 100000000)
    gainHi := (67345443 / 50000000)
    shiftedGain := (1346908859 / 1000000000)
    lowerLo := (6539111287 / 10000000000)
    lowerHi := (6539909101 / 10000000000)
    upperLo := (14506965729 / 10000000000)
    upperHi := (14508324481 / 10000000000)
    trialLo := (3269954549 / 5000000000)
    trialHi := (3626741433 / 2500000000)
  }
  pair23 := {
    gainLo := (113884971 / 100000000)
    gainHi := (113888191 / 100000000)
    shiftedGain := (1138881909 / 1000000000)
    lowerLo := (822024053 / 2500000000)
    lowerHi := (3288793287 / 10000000000)
    upperLo := (8849668179 / 10000000000)
    upperHi := (8850417669 / 10000000000)
    trialLo := (822198321 / 2500000000)
    trialHi := (4424834091 / 5000000000)
  }
  aBox := ((5201309731 / 10000000000), (5202219561 / 10000000000))
  bBox := ((1256637583 / 1250000000), (10054218681 / 10000000000))

theorem valid1 : row1.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row1, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row2 : Row where
  costLo := (301244981 / 5120000000)
  costHi := (7536941 / 128000000)
  pair12 := {
    gainLo := (134685033 / 100000000)
    gainHi := (3367199 / 2500000)
    shiftedGain := (1346879599 / 1000000000)
    lowerLo := (6538315051 / 10000000000)
    lowerHi := (6539112107 / 10000000000)
    upperLo := (14508323087 / 10000000000)
    upperHi := (2901936149 / 2000000000)
    trialLo := (817389013 / 1250000000)
    trialHi := (1450832309 / 1000000000)
  }
  pair23 := {
    gainLo := (28470439 / 25000000)
    gainHi := (56942487 / 50000000)
    shiftedGain := (1138849739 / 1000000000)
    lowerLo := (3287400351 / 10000000000)
    lowerHi := (657619373 / 2000000000)
    upperLo := (1106302121 / 1250000000)
    upperHi := (2212791461 / 2500000000)
    trialLo := (1644048431 / 5000000000)
    trialHi := (8850416971 / 10000000000)
  }
  aBox := ((5200401749 / 10000000000), (5201310621 / 10000000000))
  bBox := ((10054217587 / 10000000000), (5027667257 / 5000000000))

theorem valid2 : row2.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row2, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row3 : Row where
  costLo := (7536941 / 128000000)
  costHi := (301710299 / 5120000000)
  pair12 := {
    gainLo := (134682109 / 100000000)
    gainHi := (33671259 / 25000000)
    shiftedGain := (1346850359 / 1000000000)
    lowerLo := (1634379757 / 2500000000)
    lowerHi := (6538315871 / 10000000000)
    upperLo := (290193587 / 200000000)
    upperHi := (14511036841 / 10000000000)
    trialLo := (1634578967 / 2500000000)
    trialHi := (14509679353 / 10000000000)
  }
  pair23 := {
    gainLo := (56939271 / 50000000)
    gainHi := (113881759 / 100000000)
    shiftedGain := (1138817589 / 1000000000)
    lowerLo := (1643352417 / 5000000000)
    lowerHi := (3287401003 / 10000000000)
    upperLo := (8851165143 / 10000000000)
    upperHi := (8851913639 / 10000000000)
    trialLo := (3287401 / 10000000)
    trialHi := (4425582573 / 5000000000)
  }
  aBox := ((5199494279 / 10000000000), (5200402639 / 10000000000))
  bBox := ((502766671 / 500000000), (10056449803 / 10000000000))

theorem valid3 : row3.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row3, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row4 : Row where
  costLo := (301710299 / 5120000000)
  costHi := (150971479 / 2560000000)
  pair12 := {
    gainLo := (67339593 / 50000000)
    gainHi := (526102 / 390625)
    shiftedGain := (1346821119 / 1000000000)
    lowerLo := (653672349 / 1000000000)
    lowerHi := (817189981 / 1250000000)
    upperLo := (14511035447 / 10000000000)
    upperHi := (3628098077 / 2500000000)
    trialLo := (1307503969 / 2000000000)
    trialHi := (290220709 / 200000000)
  }
  pair23 := {
    gainLo := (113875329 / 100000000)
    gainHi := (22775709 / 20000000)
    shiftedGain := (1138785449 / 1000000000)
    lowerLo := (1643004831 / 5000000000)
    lowerHi := (1643352743 / 5000000000)
    upperLo := (4425956469 / 5000000000)
    upperHi := (4426330527 / 5000000000)
    trialLo := (3286705483 / 10000000000)
    trialHi := (8851912941 / 10000000000)
  }
  aBox := ((5198587469 / 10000000000), (5199495169 / 10000000000))
  bBox := ((1005644871 / 1000000000), (10057564367 / 10000000000))

theorem valid4 : row4.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row4, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row5 : Row where
  costLo := (150971479 / 2560000000)
  costHi := (302175617 / 5120000000)
  pair12 := {
    gainLo := (16834533 / 12500000)
    gainHi := (134679189 / 100000000)
    shiftedGain := (1346791889 / 1000000000)
    lowerLo := (6535928437 / 10000000000)
    lowerHi := (653672431 / 1000000000)
    upperLo := (7256195457 / 5000000000)
    upperHi := (1814218393 / 1250000000)
    trialLo := (6536724307 / 10000000000)
    trialHi := (14512390917 / 10000000000)
  }
  pair23 := {
    gainLo := (113872117 / 100000000)
    gainHi := (28468833 / 25000000)
    shiftedGain := (1138753319 / 1000000000)
    lowerLo := (3285314833 / 10000000000)
    lowerHi := (1643005157 / 5000000000)
    upperLo := (8852660353 / 10000000000)
    upperHi := (885340809 / 1000000000)
    trialLo := (3286010311 / 10000000000)
    trialHi := (2213165089 / 2500000000)
  }
  aBox := ((2598840659 / 5000000000), (5198588359 / 10000000000))
  bBox := ((402302531 / 400000000), (157166847 / 156250000))

theorem valid5 : row5.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row5, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row6 : Row where
  costLo := (302175617 / 5120000000)
  costHi := (75602069 / 1280000000)
  pair12 := {
    gainLo := (67336671 / 50000000)
    gainHi := (134676267 / 100000000)
    shiftedGain := (1346762669 / 1000000000)
    lowerLo := (1633783399 / 2500000000)
    lowerHi := (816991157 / 1250000000)
    upperLo := (58054983 / 40000000)
    upperHi := (2903020363 / 2000000000)
    trialLo := (6535929253 / 10000000000)
    trialHi := (14513745753 / 10000000000)
  }
  pair23 := {
    gainLo := (56934453 / 50000000)
    gainHi := (2846803 / 2500000)
    shiftedGain := (1138721199 / 1000000000)
    lowerLo := (821155087 / 2500000000)
    lowerHi := (657063097 / 2000000000)
    upperLo := (8853407389 / 10000000000)
    upperHi := (1770830949 / 2000000000)
    trialLo := (1642657741 / 5000000000)
    trialHi := (276668981 / 312500000)
  }
  aBox := ((2598387839 / 5000000000), (162427569 / 312500000))
  bBox := ((2514669279 / 2500000000), (10059791507 / 10000000000))

theorem valid6 : row6.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row6, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row7 : Row where
  costLo := (75602069 / 1280000000)
  costHi := (60528187 / 1024000000)
  pair12 := {
    gainLo := (67335211 / 50000000)
    gainHi := (26934669 / 20000000)
    shiftedGain := (1346733449 / 1000000000)
    lowerLo := (653433951 / 1000000000)
    lowerHi := (1307026883 / 2000000000)
    upperLo := (14515100421 / 10000000000)
    upperHi := (453639231 / 312500000)
    trialLo := (1633783603 / 2500000000)
    trialHi := (1814387553 / 1250000000)
  }
  pair23 := {
    gainLo := (3558303 / 3125000)
    gainHi := (113868909 / 100000000)
    shiftedGain := (1138689089 / 1000000000)
    lowerLo := (1641963103 / 5000000000)
    lowerHi := (3284621 / 10000000)
    upperLo := (1770830809 / 2000000000)
    upperHi := (4427450511 / 5000000000)
    trialLo := (3284620997 / 10000000000)
    trialHi := (138346157 / 156250000)
  }
  aBox := ((2597935421 / 5000000000), (5196776567 / 10000000000))
  bBox := ((2011958083 / 2000000000), (10060903903 / 10000000000))

theorem valid7 : row7.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row7, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row8 : Row where
  costLo := (60528187 / 1024000000)
  costHi := (605514529 / 10240000000)
  pair12 := {
    gainLo := (67334481 / 50000000)
    gainHi := (5386817 / 4000000)
    shiftedGain := (1346704249 / 1000000000)
    lowerLo := (6533942547 / 10000000000)
    lowerHi := (6534340329 / 10000000000)
    upperLo := (14516453999 / 10000000000)
    upperHi := (14517132119 / 10000000000)
    trialLo := (3267170163 / 5000000000)
    trialHi := (7258227001 / 5000000000)
  }
  pair23 := {
    gainLo := (28466023 / 25000000)
    gainHi := (113865699 / 100000000)
    shiftedGain := (1138656989 / 1000000000)
    lowerLo := (3283579399 / 10000000000)
    lowerHi := (1641963429 / 5000000000)
    upperLo := (4427450161 / 5000000000)
    upperHi := (8855273873 / 10000000000)
    trialLo := (656785371 / 2000000000)
    trialHi := (354196013 / 400000000)
  }
  aBox := ((1298854677 / 2500000000), (5195871731 / 10000000000))
  bBox := ((10060902811 / 10000000000), (2012291957 / 2000000000))

theorem valid8 : row8.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row8, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row9 : Row where
  costLo := (605514529 / 10240000000)
  costHi := (151436797 / 2560000000)
  pair12 := {
    gainLo := (67333751 / 50000000)
    gainHi := (26933793 / 20000000)
    shiftedGain := (1346689649 / 1000000000)
    lowerLo := (1633386409 / 2500000000)
    lowerHi := (1306788673 / 2000000000)
    upperLo := (580685229 / 400000000)
    upperHi := (3629452201 / 2500000000)
    trialLo := (3266971681 / 5000000000)
    trialHi := (1814641341 / 1250000000)
  }
  pair23 := {
    gainLo := (14232811 / 12500000)
    gainHi := (22772819 / 20000000)
    shiftedGain := (1138640949 / 1000000000)
    lowerLo := (205202039 / 625000000)
    lowerHi := (3283580051 / 10000000000)
    upperLo := (8855273173 / 10000000000)
    upperHi := (8855646687 / 10000000000)
    trialLo := (205223753 / 625000000)
    trialHi := (1106909147 / 1250000000)
  }
  aBox := ((5194966663 / 10000000000), (1298854899 / 2500000000))
  bBox := ((10061458693 / 10000000000), (10062015577 / 10000000000))

theorem valid9 : row9.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row9, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row10 : Row where
  costLo := (151436797 / 2560000000)
  costHi := (605979847 / 10240000000)
  pair12 := {
    gainLo := (134666043 / 100000000)
    gainHi := (26933501 / 20000000)
    shiftedGain := (1346675049 / 1000000000)
    lowerLo := (130662981 / 200000000)
    lowerHi := (1306709291 / 2000000000)
    upperLo := (14517807411 / 10000000000)
    upperHi := (2903696997 / 2000000000)
    trialLo := (1633386613 / 2500000000)
    trialHi := (7258903707 / 5000000000)
  }
  pair23 := {
    gainLo := (113860883 / 100000000)
    gainHi := (113862491 / 100000000)
    shiftedGain := (1138624909 / 1000000000)
    lowerLo := (656577133 / 2000000000)
    lowerHi := (820808319 / 2500000000)
    upperLo := (8855645987 / 10000000000)
    upperHi := (4428009849 / 5000000000)
    trialLo := (3283233273 / 10000000000)
    trialHi := (885564599 / 1000000000)
  }
  aBox := ((5194514709 / 10000000000), (5194967551 / 10000000000))
  bBox := ((5031007243 / 5000000000), (125782141 / 125000000))

theorem valid10 : row10.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row10, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row11 : Row where
  costLo := (605979847 / 10240000000)
  costHi := (303106253 / 5120000000)
  pair12 := {
    gainLo := (16833073 / 12500000)
    gainHi := (67333023 / 50000000)
    shiftedGain := (1346660459 / 1000000000)
    lowerLo := (6532752517 / 10000000000)
    lowerHi := (6533149869 / 10000000000)
    upperLo := (14518483591 / 10000000000)
    upperHi := (3629790281 / 2500000000)
    trialLo := (3266574933 / 5000000000)
    trialHi := (7259241797 / 5000000000)
  }
  pair23 := {
    gainLo := (1423241 / 1250000)
    gainHi := (56930443 / 50000000)
    shiftedGain := (1138608859 / 1000000000)
    lowerLo := (3282539169 / 10000000000)
    lowerHi := (820721579 / 2500000000)
    upperLo := (8856018997 / 10000000000)
    upperHi := (4428196103 / 5000000000)
    trialLo := (3282886313 / 10000000000)
    trialHi := (8856019 / 10000000)
  }
  aBox := ((5194063139 / 10000000000), (5194515597 / 10000000000))
  bBox := ((10062570189 / 10000000000), (10063126531 / 10000000000))

theorem valid11 : row11.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row11, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row12 : Row where
  costLo := (303106253 / 5120000000)
  costHi := (121289033 / 2048000000)
  pair12 := {
    gainLo := (215461 / 160000)
    gainHi := (134664587 / 100000000)
    shiftedGain := (1346645869 / 1000000000)
    lowerLo := (6532356037 / 10000000000)
    lowerHi := (1306550667 / 2000000000)
    upperLo := (14519159731 / 10000000000)
    upperHi := (7259918611 / 5000000000)
    trialLo := (1633188333 / 2500000000)
    trialHi := (7259579867 / 5000000000)
  }
  pair23 := {
    gainLo := (28464419 / 25000000)
    gainHi := (113859283 / 100000000)
    shiftedGain := (1138592829 / 1000000000)
    lowerLo := (3282192489 / 10000000000)
    lowerHi := (164126991 / 500000000)
    upperLo := (4428195753 / 5000000000)
    upperHi := (8856764911 / 10000000000)
    trialLo := (3282539817 / 10000000000)
    trialHi := (8856391509 / 10000000000)
  }
  aBox := ((5193611513 / 10000000000), (5194064027 / 10000000000))
  bBox := ((31447267 / 31250000), (5031840937 / 5000000000))

theorem valid12 : row12.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row12, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row13 : Row where
  costLo := (121289033 / 2048000000)
  costHi := (9479341 / 160000000)
  pair12 := {
    gainLo := (67330833 / 50000000)
    gainHi := (16832891 / 12500000)
    shiftedGain := (1346631279 / 1000000000)
    lowerLo := (6531959609 / 10000000000)
    lowerHi := (1306471371 / 2000000000)
    upperLo := (14519835829 / 10000000000)
    upperHi := (14520513279 / 10000000000)
    trialLo := (1633089213 / 2500000000)
    trialHi := (1814979479 / 1250000000)
  }
  pair23 := {
    gainLo := (113856073 / 100000000)
    gainHi := (113857679 / 100000000)
    shiftedGain := (1138576789 / 1000000000)
    lowerLo := (410230757 / 1250000000)
    lowerHi := (164109657 / 500000000)
    upperLo := (8856764211 / 10000000000)
    upperHi := (8857137347 / 10000000000)
    trialLo := (3282193137 / 10000000000)
    trialHi := (4428382107 / 5000000000)
  }
  aBox := ((5193160123 / 10000000000), (12984031 / 25000000))
  bBox := ((10063680783 / 10000000000), (5032118473 / 5000000000))

theorem valid13 : row13.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row13, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row14 : Row where
  costLo := (9479341 / 160000000)
  costHi := (606910483 / 10240000000)
  pair12 := {
    gainLo := (134660207 / 100000000)
    gainHi := (134661669 / 100000000)
    shiftedGain := (1346616689 / 1000000000)
    lowerLo := (3265781617 / 5000000000)
    lowerHi := (6531960427 / 10000000000)
    upperLo := (7260255943 / 5000000000)
    upperHi := (2904237859 / 2000000000)
    trialLo := (816495053 / 1250000000)
    trialHi := (14520511889 / 10000000000)
  }
  pair23 := {
    gainLo := (11385447 / 10000000)
    gainHi := (28464019 / 25000000)
    shiftedGain := (1138560759 / 1000000000)
    lowerLo := (656299931 / 2000000000)
    lowerHi := (3281846707 / 10000000000)
    upperLo := (8857136647 / 10000000000)
    upperHi := (4428754873 / 5000000000)
    trialLo := (205115419 / 625000000)
    trialHi := (177142733 / 200000000)
  }
  aBox := ((649088603 / 1250000000), (5193161011 / 10000000000))
  bBox := ((629014741 / 625000000), (10064791929 / 10000000000))

theorem valid14 : row14.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row14, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row15 : Row where
  costLo := (606910483 / 10240000000)
  costHi := (303571571 / 5120000000)
  pair12 := {
    gainLo := (134658749 / 100000000)
    gainHi := (13466021 / 10000000)
    shiftedGain := (1346602099 / 1000000000)
    lowerLo := (6531167183 / 10000000000)
    lowerHi := (1632891013 / 2500000000)
    upperLo := (7260593951 / 5000000000)
    upperHi := (14521864807 / 10000000000)
    trialLo := (6531564049 / 10000000000)
    trialHi := (2904237581 / 2000000000)
  }
  pair23 := {
    gainLo := (113852867 / 100000000)
    gainHi := (113854473 / 100000000)
    shiftedGain := (1138544729 / 1000000000)
    lowerLo := (1640576643 / 5000000000)
    lowerHi := (3281500307 / 10000000000)
    upperLo := (4428754523 / 5000000000)
    upperHi := (8857882109 / 10000000000)
    trialLo := (205093769 / 625000000)
    trialHi := (8857509049 / 10000000000)
  }
  aBox := ((5192257761 / 10000000000), (5192709711 / 10000000000))
  bBox := ((10064790839 / 10000000000), (5032673321 / 5000000000))

theorem valid15 : row15.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row15, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row16 : Row where
  costLo := (303571571 / 5120000000)
  costHi := (607375801 / 10240000000)
  pair12 := {
    gainLo := (134657291 / 100000000)
    gainHi := (2104043 / 1562500)
    shiftedGain := (1346587519 / 1000000000)
    lowerLo := (1306154237 / 2000000000)
    lowerHi := (6531168001 / 10000000000)
    upperLo := (7260931707 / 5000000000)
    upperHi := (14522540277 / 10000000000)
    trialLo := (3265583999 / 5000000000)
    trialHi := (14521863417 / 10000000000)
  }
  pair23 := {
    gainLo := (889463 / 781250)
    gainHi := (11385287 / 10000000)
    shiftedGain := (1138528699 / 1000000000)
    lowerLo := (820201737 / 2500000000)
    lowerHi := (3281153937 / 10000000000)
    upperLo := (8857881409 / 10000000000)
    upperHi := (2214563609 / 2500000000)
    trialLo := (1640576967 / 5000000000)
    trialHi := (2214470353 / 2500000000)
  }
  aBox := ((1297951697 / 2500000000), (649032331 / 1250000000))
  bBox := ((629084097 / 625000000), (5032950633 / 5000000000))

theorem valid16 : row16.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row16, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row17 : Row where
  costLo := (607375801 / 10240000000)
  costHi := (30380423 / 512000000)
  pair12 := {
    gainLo := (134655833 / 100000000)
    gainHi := (67328647 / 50000000)
    shiftedGain := (1346572939 / 1000000000)
    lowerLo := (6530375239 / 10000000000)
    lowerHi := (3265386001 / 5000000000)
    upperLo := (3630634721 / 2500000000)
    upperHi := (7261607853 / 5000000000)
    trialLo := (6530771999 / 10000000000)
    trialHi := (14522538887 / 10000000000)
  }
  pair23 := {
    gainLo := (56924831 / 50000000)
    gainHi := (113851267 / 100000000)
    shiftedGain := (1138512669 / 1000000000)
    lowerLo := (1640230429 / 5000000000)
    lowerHi := (3280807599 / 10000000000)
    upperLo := (1107281717 / 1250000000)
    upperHi := (4429313247 / 5000000000)
    trialLo := (820201899 / 2500000000)
    trialHi := (8858253739 / 10000000000)
  }
  aBox := ((1297839013 / 2500000000), (207672307 / 400000000))
  bBox := ((629118761 / 625000000), (503322781 / 500000000))

theorem valid17 : row17.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row17, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row18 : Row where
  costLo := (30380423 / 512000000)
  costHi := (607841119 / 10240000000)
  pair12 := {
    gainLo := (215447 / 160000)
    gainHi := (33663959 / 25000000)
    shiftedGain := (1346558359 / 1000000000)
    lowerLo := (3264989673 / 5000000000)
    lowerHi := (6530376057 / 10000000000)
    upperLo := (14523214313 / 10000000000)
    upperHi := (7261945547 / 5000000000)
    trialLo := (3265188027 / 5000000000)
    trialHi := (3630803579 / 2500000000)
  }
  pair23 := {
    gainLo := (5692403 / 5000000)
    gainHi := (22769933 / 20000000)
    shiftedGain := (1138496649 / 1000000000)
    lowerLo := (3280114799 / 10000000000)
    lowerHi := (3280461509 / 10000000000)
    upperLo := (4429312897 / 5000000000)
    upperHi := (1771799703 / 2000000000)
    trialLo := (1640230753 / 5000000000)
    trialHi := (8858625797 / 10000000000)
  }
  aBox := ((2595452703 / 5000000000), (5191356939 / 10000000000))
  bBox := ((1006645453 / 1000000000), (2013401977 / 2000000000))

theorem valid18 : row18.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row18, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row19 : Row where
  costLo := (607841119 / 10240000000)
  costHi := (304036889 / 5120000000)
  pair12 := {
    gainLo := (67326459 / 50000000)
    gainHi := (67327189 / 50000000)
    shiftedGain := (1346543779 / 1000000000)
    lowerLo := (6529583777 / 10000000000)
    lowerHi := (6529980163 / 10000000000)
    upperLo := (7261944851 / 5000000000)
    upperHi := (7262282989 / 5000000000)
    trialLo := (5101547 / 7812500)
    trialHi := (2904777941 / 2000000000)
  }
  pair23 := {
    gainLo := (56923229 / 50000000)
    gainHi := (113848063 / 100000000)
    shiftedGain := (1138480629 / 1000000000)
    lowerLo := (819942193 / 2500000000)
    lowerHi := (65602309 / 200000000)
    upperLo := (1771799563 / 2000000000)
    upperHi := (17718741 / 20000000)
    trialLo := (3280115447 / 10000000000)
    trialHi := (4429498909 / 5000000000)
  }
  aBox := ((1297613749 / 2500000000), (1297726573 / 2500000000))
  bBox := ((2516752199 / 2500000000), (10067563881 / 10000000000))

theorem valid19 : row19.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row19, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row20 : Row where
  costLo := (304036889 / 5120000000)
  costHi := (608306437 / 10240000000)
  pair12 := {
    gainLo := (6732573 / 5000000)
    gainHi := (134652921 / 100000000)
    shiftedGain := (1346529209 / 1000000000)
    lowerLo := (1632296997 / 2500000000)
    lowerHi := (3264792297 / 5000000000)
    upperLo := (7262282293 / 5000000000)
    upperHi := (2905048257 / 2000000000)
    trialLo := (6529584591 / 10000000000)
    trialHi := (14524564589 / 10000000000)
  }
  pair23 := {
    gainLo := (113844857 / 100000000)
    gainHi := (113846461 / 100000000)
    shiftedGain := (1138464609 / 1000000000)
    lowerLo := (204963937 / 625000000)
    lowerHi := (3279769423 / 10000000000)
    upperLo := (8859369801 / 10000000000)
    upperHi := (8859742217 / 10000000000)
    trialLo := (163988471 / 500000000)
    trialHi := (2214842451 / 2500000000)
  }
  aBox := ((207600187 / 400000000), (2595227941 / 5000000000))
  bBox := ((10067562791 / 10000000000), (10068117787 / 10000000000))

theorem valid20 : row20.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row20, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row21 : Row where
  costLo := (608306437 / 10240000000)
  costHi := (76067387 / 1280000000)
  pair12 := {
    gainLo := (134650003 / 100000000)
    gainHi := (134651463 / 100000000)
    shiftedGain := (1346514629 / 1000000000)
    lowerLo := (1632198131 / 2500000000)
    lowerHi := (3264594403 / 5000000000)
    upperLo := (3631309973 / 2500000000)
    upperHi := (14525916087 / 10000000000)
    trialLo := (6529188803 / 10000000000)
    trialHi := (2905047979 / 2000000000)
  }
  pair23 := {
    gainLo := (22768651 / 20000000)
    gainHi := (5692243 / 5000000)
    shiftedGain := (1138448599 / 1000000000)
    lowerLo := (819769257 / 2500000000)
    lowerHi := (3279423643 / 10000000000)
    upperLo := (8859741517 / 10000000000)
    upperHi := (8860114129 / 10000000000)
    trialLo := (81985591 / 250000000)
    trialHi := (110746769 / 125000000)
  }
  aBox := ((1297388611 / 2500000000), (5190005561 / 10000000000))
  bBox := ((5034058349 / 5000000000), (2013734321 / 2000000000))

theorem valid21 : row21.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row21, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row22 : Row where
  costLo := (76067387 / 1280000000)
  costHi := (121754351 / 2048000000)
  pair12 := {
    gainLo := (134648547 / 100000000)
    gainHi := (67325003 / 50000000)
    shiftedGain := (1346500059 / 1000000000)
    lowerLo := (6528397383 / 10000000000)
    lowerHi := (6528793341 / 10000000000)
    upperLo := (7262957347 / 5000000000)
    upperHi := (2905318077 / 2000000000)
    trialLo := (3264396669 / 5000000000)
    trialHi := (14525914697 / 10000000000)
  }
  pair23 := {
    gainLo := (56920827 / 50000000)
    gainHi := (56921629 / 50000000)
    shiftedGain := (1138432579 / 1000000000)
    lowerLo := (3278731311 / 10000000000)
    lowerHi := (3279077679 / 10000000000)
    upperLo := (886011343 / 1000000000)
    upperHi := (8860485773 / 10000000000)
    trialLo := (819769419 / 2500000000)
    trialHi := (8860113433 / 10000000000)
  }
  aBox := ((1297276149 / 2500000000), (518955533 / 1000000000))
  bBox := ((2517167629 / 2500000000), (10069224973 / 10000000000))

theorem valid22 : row22.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row22, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

def row23 : Row where
  costLo := (121754351 / 2048000000)
  costHi := (304502207 / 5120000000)
  pair12 := {
    gainLo := (13464709 / 10000000)
    gainHi := (2692971 / 2000000)
    shiftedGain := (1346485499 / 1000000000)
    lowerLo := (816000253 / 1250000000)
    lowerHi := (6528398201 / 10000000000)
    upperLo := (14526588993 / 10000000000)
    upperHi := (2905453021 / 2000000000)
    trialLo := (3264199099 / 5000000000)
    trialHi := (3631647249 / 2500000000)
  }
  pair23 := {
    gainLo := (56920027 / 50000000)
    gainHi := (113841657 / 100000000)
    shiftedGain := (1138416569 / 1000000000)
    lowerLo := (3278385841 / 10000000000)
    lowerHi := (1639365981 / 5000000000)
    upperLo := (4430242537 / 5000000000)
    upperHi := (8860857149 / 10000000000)
    trialLo := (3278731959 / 10000000000)
    trialHi := (8860485077 / 10000000000)
  }
  aBox := ((5188654837 / 10000000000), (2594552741 / 5000000000))
  bBox := ((2517305971 / 2500000000), (2517444563 / 2500000000))

theorem valid23 : row23.Valid 20 20 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [row23, Row.gainLo, Row.gainHi, Data.gainBox, Data.lowerBox, Data.upperBox,
      polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, PairArea.peak,
      areaLower, areaUpper, couplingBoxUpper, reverseBoxUpper,
      durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.poly, ThetaPolynomial.term, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem covered : Covered 20 20 (300779663 / 5120000000) (304502207 / 5120000000) := by
  exact valid0.covered.trans (valid1.covered.trans (valid2.covered.trans (valid3.covered.trans (valid4.covered.trans (valid5.covered.trans (valid6.covered.trans (valid7.covered.trans (valid8.covered.trans (valid9.covered.trans (valid10.covered.trans (valid11.covered.trans (valid12.covered.trans (valid13.covered.trans (valid14.covered.trans (valid15.covered.trans (valid16.covered.trans (valid17.covered.trans (valid18.covered.trans (valid19.covered.trans (valid20.covered.trans (valid21.covered.trans (valid22.covered.trans (valid23.covered)))))))))))))))))))))))

end ItoPort.ShapeTwoNNOverlapCells10
