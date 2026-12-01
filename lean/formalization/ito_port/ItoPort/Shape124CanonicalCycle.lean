import ItoPort.Shape124CanonicalTable
import ItoPort.Shape124CanonicalCycleNumbers
import ItoPort.PolicyInitializationGain
import ItoPort.Shape124NominalControl
import ItoPort.CIRBranchedCycleMeans

/-!
# The actual canonical improving cycle at physical premium 0.060

The entry is the descending root of K23=k for the canonical fixed-outer
shooting solution. Its literal excess and clock coefficient have certified
point enclosures. The actual admissible policy's expected-average gain is
proved by the existing calibrated clock theorem, independently of any claim
that this improving cycle attains the full-menu optimum.
-/
noncomputable section
namespace ItoPort.Shape124CanonicalCycle
open Switching Set MeasureTheory ProbabilityTheory Filter
open CanonicalFixedGainShooting Shape124CanonicalTable CompatibleAreas
open scoped NNReal ENNReal Topology
local notation "F" => (124/45:ℝ)
local notation "eta" => (3/2:ℝ)
local notation "c" => NominalLogCost.cost
private theorem parameter : (1:ℝ)<124/45 := by norm_num

def entry (W : HighSpecification) : ℝ := zeta F eta c W.k
def duration (W : HighSpecification) : ℝ :=
  CanonicalEntryClock.entryJump F (gamma F eta c W.k) (a F eta c)
    (entry W) (beta F eta c W.k)
def middle : ℝ → ℝ := CanonicalMiddleRegularity.middle parameter eta c 1 2 3
def delta (W : HighSpecification) : ℝ :=
  CanonicalFiniteImprovement.excess F eta c 1 3 (gain F eta c) (b F eta c) (entry W) middle

theorem delta_eq (W : HighSpecification) : delta W =
    area23 F eta W.k (gamma F eta c W.k) (zeta F eta c W.k)-2*c := by
  have hi := high_identified W
  exact CanonicalFixedGainMiddle.entry_excess_eq W NominalLogCost.cost_pos
    Shape124CanonicalHighNumerics.active (Shape124CanonicalHighNumerics.ordered hi.1)
    hi.2.1 (Shape124CanonicalHighNumerics.area12_lt_cost hi.1).le

theorem delta_bounds (W : HighSpecification) :
    delta W ∈ Ioo (15323/1000000) (3830751/250000000) := by
  have h := Shape124CanonicalHighNumerics.area23_bounds (high_identified W).1
  dsimp only [Shape124CanonicalHighBoxes.eta] at h
  have hc := NominalLogCost.cost_bounds
  rw [delta_eq]
  constructor <;> linarith [h.1,h.2,hc.1,hc.2]

theorem duration_bounds (W : HighSpecification) :
    duration W ∈ Ioo (3661597/1000000) (1830799/500000) :=
  Shape124CanonicalCycleNumbers.entryJump_bounds
    (Shape124CanonicalHighNumerics.gamma_bounds (high_identified W).1)
    Shape124CanonicalHighNumerics.a_bounds
    (Shape124CanonicalHighNumerics.zeta_bounds (high_identified W).1)
    (Shape124CanonicalHighNumerics.beta_bounds (high_identified W).1)

theorem entry_bounds (W : HighSpecification) :
    entry W ∈ Ioo (1847195/2000000) (1847197/2000000) := by
  have h := Shape124CanonicalHighNumerics.zeta_bounds (high_identified W).1
  change zeta F eta c W.k ∈ Icc (923597800120321/1000000000000000)
    (230899450038297/250000000000000) at h
  change zeta F eta c W.k ∈ _
  constructor <;> linarith [h.1,h.2]

/-- The printed 1.6739 bp is the improving cycle increment, distinct from
approximately 1.6952 bp for the full optimum. -/
theorem physical_basis_points (W : HighSpecification) :
    400*delta W/duration W ∈ Ioo (33477/20000) (33479/20000) := by
  have hd := delta_bounds W
  have ht := duration_bounds W
  have htpos : 0 < duration W := lt_trans (by norm_num) ht.1
  constructor
  · apply (lt_div_iff₀ htpos).mpr
    linarith [hd.1,ht.2]
  · apply (div_lt_iff₀ htpos).mpr
    linarith [hd.2,ht.1]

/-- At this maximizing entry the cheaper outer bias is the high label
(level 3), deriving the printed choice s=3 rather than assuming it. -/
theorem entry_selects_upper (W : HighSpecification) :
    ActivePairBias.upperBias F eta 1 3 (gain F eta c) (b F eta c) (entry W) <
      ActivePairBias.lowerBias F eta c 1 3 (gain F eta c) (a F eta c) (entry W) := by
  have hi := high_identified W
  have h := Shape124CanonicalHighNumerics.ordered hi.1
  have h12 := Shape124CanonicalHighNumerics.area12_bounds hi.1
  have h23 := Shape124CanonicalHighNumerics.area23_bounds hi.1
  dsimp only [Shape124CanonicalHighBoxes.eta] at h12 h23
  have hL := (CanonicalFixedGainMiddle.lowerExcess_isGreatest W NominalLogCost.cost_pos
    Shape124CanonicalHighNumerics.active h hi.2.1
    (Shape124CanonicalHighNumerics.area12_lt_cost hi.1).le).2 ⟨entry W,h.zeta_pos,rfl⟩
  have hU := CanonicalFixedGainMiddle.upperExcess_at_zeta W NominalLogCost.cost_pos
    Shape124CanonicalHighNumerics.active h hi.2.1
    (Shape124CanonicalHighNumerics.area12_lt_cost hi.1).le
  change middle (entry W)-ActivePairBias.lowerBias F eta c 1 3 (gain F eta c)
    (a F eta c) (entry W)-c ≤ _ at hL
  change middle (entry W)-ActivePairBias.upperBias F eta 1 3 (gain F eta c)
    (b F eta c) (entry W)-c = _ at hU
  linarith [h12.2,h23.1]

private theorem outerBand : ActivePairHuber.Band F eta c 1 3 (gain F eta c) (a F eta c) (b F eta c) := by
  obtain ⟨ha,hap,hpb,hea,heb,harea⟩ := PairPremiumRegularity.roots_spec parameter
    NominalLogCost.cost_pos (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
    Shape124CanonicalHighNumerics.active
  exact ⟨parameter,by norm_num,NominalLogCost.cost_pos,by norm_num,by norm_num,
    ha,hap,hpb,hea,heb,harea⟩

private def regularity (W : HighSpecification) : CanonicalDeletionVerification.MiddleRegularity F middle :=
  ⟨W.certificate.knots,W.certificate.measurable,W.certificate.first,W.certificate.second,
    W.certificate.slopeConstant,W.certificate.slope_nonneg,W.certificate.slope_bound,
    W.certificate.generatorConstant,W.certificate.generator_nonneg,W.certificate.generator_bound⟩

section ActualPolicy
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hB hcont hnull F x parameter hx

private theorem entry_pos (W : HighSpecification) : 0 < entry W :=
  (by norm_num : (0:ℝ)<1847195/2000000).trans (entry_bounds W).1

/-- The actual return time of the endpoint-branched cycle started at its
canonical entry, with upper-exit waypoint a and immediate lower-exit return. -/
def cycleStoppingTime (W : HighSpecification) : Ω → WithTop ℝ≥0 :=
  CIRBranchedCycleTimes.returnTime
    (ActualCIRControl.solution hB hcont hnull F (entry W) parameter (entry_pos W)).process
    (gamma F eta c W.k) (entry W) (beta F eta c W.k) (entry W) (a F eta c)

theorem cycle_finite (W : HighSpecification) :
    ∀ᵐ ω ∂μ, cycleStoppingTime hB hcont hnull W ω ≠ ⊤ := by
  have h := Shape124CanonicalHighNumerics.ordered (high_identified W).1
  have ht := CIRBranchedCycleTimes.return_finite_state hB hcont hnull
    F (gamma F eta c W.k) (entry W) (beta F eta c W.k) parameter h.gamma_pos
    h.gamma_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta) (entry W) (a F eta c)
    (entry_pos W) h.a_pos
  exact ht.mono (fun _ hω => hω.1)

/-- Genuine expected duration: finiteness and integrability follow from
actual hitting/restart theorems, not from a postulated mean-time formula. -/
theorem cycle_mean (W : HighSpecification) :
    Integrable (StoppingTimeFiniteMean.realTime (cycleStoppingTime hB hcont hnull W)) μ ∧
    (∫ ω, StoppingTimeFiniteMean.realTime (cycleStoppingTime hB hcont hnull W) ω ∂μ) =
      duration W := by
  have h := Shape124CanonicalHighNumerics.ordered (high_identified W).1
  exact CIRBranchedCycleMeans.nonmirror_mean hB hcont hnull
    F (gamma F eta c W.k) (entry W) (beta F eta c W.k) parameter h.gamma_pos
    h.gamma_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta) (a F eta c) h.a_pos
    (h.a_lt_u.trans h.u_lt_zeta)

theorem expected_duration_bounds (W : HighSpecification) :
    (∫ ω, StoppingTimeFiniteMean.realTime (cycleStoppingTime hB hcont hnull W) ω ∂μ) ∈
      Ioo (3661597/1000000) (1830799/500000) := by
  rw [(cycle_mean hB hcont hnull W).2]
  exact duration_bounds W

/-- A genuine policy attains the certified cycle gain from every initial
label. Count integrability and the expected-average limit are conclusions. -/
theorem policy_gain (W : HighSpecification) (initial : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S
        (ControlMenuMonotonicity.tripleLevels 1 2 3) (fun _ => 0) eta c NominalLogCost.cost_pos.le
        p t.toNNReal / (t : EReal)) atTop (𝓝 ((gain F eta c+delta W/duration W : ℝ):EReal)) ∧
      CIRSwitchingControl.gain S (ControlMenuMonotonicity.tripleLevels 1 2 3) (fun _ => 0)
        eta c NominalLogCost.cost_pos.le p = ((gain F eta c+delta W/duration W : ℝ):EReal) := by
  have hi := high_identified W
  have h := Shape124CanonicalHighNumerics.ordered hi.1
  have hmiddle : ∀ y, 0 < y → gamma F eta c W.k < y → y < beta F eta c W.k →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta 2 y = gain F eta c := by
    intro y _ hgy hyb
    rw [hi.2.2.1] at hgy
    rw [hi.2.2.2] at hyb
    exact W.interior_generator y hgy hyb
  have hgamma : middle (gamma F eta c W.k) =
      ActivePairBias.upperBias F eta 1 3 (gain F eta c) (b F eta c) (gamma F eta c W.k)-c := by
    exact W.left_contact _ h.gamma_pos (by rw [hi.2.2.1]; exact le_rfl)
  have hbeta : middle (beta F eta c W.k) =
      ActivePairBias.lowerBias F eta c 1 3 (gain F eta c) (a F eta c) (beta F eta c W.k)-c := by
    exact W.right_contact _ h.beta_pos (by rw [hi.2.2.2]; exact le_rfl)
  let p := CanonicalFiniteImprovement.actualPolicy
    (ActualCIRControl.driver_filtered hB hcont hnull) (ActualCIRControl.driver_measurable hB)
    ActualCIRControl.driver_continuous hnull F x parameter hx
    h.gamma_lt_zeta (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta)
  have hp := CanonicalFiniteImprovement.policy_gain
    (ActualCIRControl.driver_filtered hB hcont hnull) (ActualCIRControl.driver_measurable hB)
    ActualCIRControl.driver_continuous hnull F x parameter hx outerBand (regularity W)
    h.gamma_pos h.gamma_lt_zeta (h.a_lt_u.trans h.u_lt_zeta) h.zeta_lt_b
    (h.zeta_lt_b.trans h.b_lt_beta) hmiddle hgamma hbeta
  change (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S
      (ControlMenuMonotonicity.tripleLevels 1 2 3) (fun _ => 0) eta c NominalLogCost.cost_pos.le
      p t.toNNReal/(t:EReal)) atTop (𝓝 ((gain F eta c+delta W/duration W:ℝ):EReal)) ∧
    CIRSwitchingControl.gain S (ControlMenuMonotonicity.tripleLevels 1 2 3) (fun _ => 0)
      eta c NominalLogCost.cost_pos.le p=((gain F eta c+delta W/duration W:ℝ):EReal) at hp
  refine ⟨PolicyInitializationGain.transfer p initial,?_,?_,?_⟩
  · intro T
    exact (PolicyInitializationGain.transfer_count_integrable_iff p initial T).2 (hp.1 T)
  · exact PolicyInitializationGain.average_transfer_tendsto S _ (fun _ => 0) eta c
      NominalLogCost.cost_pos.le p initial hp.2.1
  · rw [PolicyInitializationGain.gain_transfer S _ (fun _ => 0) eta c NominalLogCost.cost_pos.le]
    exact hp.2.2
/-- The literal physical gain of this actual initialized cycle exceeds the
actual outer-pair control supremum by a number rounding to 1.6739 bp. -/
theorem physical_policy_increment (W : HighSpecification) (initial : Fin 3) (outerInitial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ)
        (PhysicalCIRControl.filtration Shape124NominalControl.clockRate
          Shape124NominalControl.clockRate_pos 𝓕) initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      PhysicalCIRControl.gain S (1/25) Shape124NominalControl.clockRate
          Shape124NominalControl.clockRate_pos (ControlMenuMonotonicity.tripleLevels 1 2 3)
          (fun _ => 0) (3/50) Shape124NominalControl.logLoss
          Shape124NominalControl.logLoss_pos.le p -
        PhysicalCIRControl.value S (1/25) Shape124NominalControl.clockRate
          Shape124NominalControl.clockRate_pos (PairBandValue.levels 1 3) (fun _ => 0)
          (3/50) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le 𝓕 outerInitial ∈
          Ioo (33477/200000000 : EReal) (33479/200000000 : EReal) := by
  obtain ⟨p,hN,_,hp⟩ := policy_gain hB hcont hnull x hx W initial
  let q := PhysicalCIRControl.toPhysical Shape124NominalControl.clockRate
    Shape124NominalControl.clockRate_pos p
  have hc : (Shape124NominalControl.clockRate:ℝ)*Shape124NominalControl.logLoss/(1/25) = c := by
    change (31/10:ℝ)*Shape124NominalControl.logLoss/(1/25) = c
    norm_num [Shape124NominalControl.logLoss,NominalLogCost.cost,NominalLogCost.kappa,
      NominalLogCost.theta,NominalLogCost.wealthLoss]
    ring
  have hq := PhysicalCIRControl.gain_toPhysical S (1/25) Shape124NominalControl.clockRate
    Shape124NominalControl.clockRate_pos (ControlMenuMonotonicity.tripleLevels 1 2 3)
    (fun _ => 0) (3/50) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le
    (by norm_num) p
  simp only [hc,zero_div,show (3/50:ℝ)/(1/25)=3/2 by norm_num] at hq
  have hv := PhysicalCIRControl.value_eq_normalized S (1/25) Shape124NominalControl.clockRate
    Shape124NominalControl.clockRate_pos (PairBandValue.levels 1 3) (fun _ => 0)
    (3/50) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le
    (by norm_num) 𝓕 outerInitial
  simp only [hc,zero_div,show (3/50:ℝ)/(1/25)=3/2 by norm_num] at hv
  have ho := PairControl.value_eq_measure (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous hnull
    F x parameter hx (by norm_num : (0:ℝ)<3/2)
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) NominalLogCost.cost_pos outerInitial
  change CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
    eta c NominalLogCost.cost_pos.le 𝓕 outerInitial=(gain F eta c:EReal) at ho
  refine ⟨q,?_,?_⟩
  · intro T
    simpa only [q,PhysicalCIRControl.toPhysical_count] using hN (Shape124NominalControl.clockRate*T)
  · change PhysicalCIRControl.gain S (1/25) Shape124NominalControl.clockRate
      Shape124NominalControl.clockRate_pos (ControlMenuMonotonicity.tripleLevels 1 2 3)
      (fun _ => 0) (3/50) Shape124NominalControl.logLoss Shape124NominalControl.logLoss_pos.le
      (PhysicalCIRControl.toPhysical _ _ p)-_ ∈ _
    rw [hq,hp,hv,ho,←EReal.coe_mul,←EReal.coe_mul,←EReal.coe_sub]
    have he : (1/25:ℝ)*(gain F eta c+delta W/duration W)-(1/25)*gain F eta c =
        (400*delta W/duration W)/10000 := by ring
    rw [he]
    have hb := physical_basis_points W
    constructor <;> apply EReal.coe_lt_coe_iff.mpr <;> linarith [hb.1,hb.2]

end ActualPolicy
end ItoPort.Shape124CanonicalCycle
