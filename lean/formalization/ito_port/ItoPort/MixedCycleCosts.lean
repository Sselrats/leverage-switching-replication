import ItoPort.SigmaEndpoints
import Switching.PathCycle

/-!
# Mixed costs for the one-jump-entry, stepdown cycle family

The intervention marks are the literal costs lambda + rho * |new-old|.
Their deterministic sum, the actual residual-integral numerator, its
small-entry limit, and the proportional-cost edge criterion are proved.
These are statements about this particular cycle family. They do not
rename the existing flat-fee stochastic value as a mixed-fee value and do
not assert a mixed-cost upper certificate for arbitrary policies.
-/

noncomputable section
namespace ItoPort.MixedCycleCosts
open Switching Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Literal mixed intervention charge, valid also for the initial long jump. -/
def intervention (flat proportional old new : ℝ) : ℝ :=
  flat + proportional * |new - old|

/-- One jump from the first to the last level, followed by all path edges
in reverse order. The intended policy uses a nonempty path. -/
def cycleCost {k : ℕ} (flat proportional : ℝ) (level : Fin (k + 1) → ℝ) : ℝ :=
  intervention flat proportional (level 0) (level (Fin.last k)) +
    ∑ r : Fin k, intervention flat proportional (level r.succ) (level r.castSucc)

theorem gap_sum {k : ℕ} (level : Fin (k + 1) → ℝ) :
    (∑ r : Fin k, (level r.succ - level r.castSucc)) = level (Fin.last k) - level 0 := by
  have hfirst := Fin.sum_univ_succ level
  have hlast := Fin.sum_univ_castSucc level
  rw [Finset.sum_sub_distrib]
  linarith

/-- The proportional charge counts the total span exactly twice. -/
theorem cycleCost_eq {k : ℕ} (flat proportional : ℝ) {level : Fin (k + 1) → ℝ}
    (hlevel : Monotone level) :
    cycleCost flat proportional level =
      ((k : ℝ) + 1) * flat + 2 * proportional * (level (Fin.last k) - level 0) := by
  have htop : level 0 ≤ level (Fin.last k) := hlevel (Fin.zero_le _)
  have hedge : ∀ r : Fin k, level r.castSucc ≤ level r.succ :=
    fun r => hlevel (by change r.val ≤ r.val + 1; omega)
  have hterm (r : Fin k) : intervention flat proportional (level r.succ) (level r.castSucc) =
      flat + proportional * (level r.succ - level r.castSucc) := by
    rw [intervention, abs_of_nonpos (sub_nonpos.mpr (hedge r))]
    ring
  unfold cycleCost
  simp_rw [hterm]
  rw [intervention, abs_of_nonneg (sub_nonneg.mpr htop), Finset.sum_add_distrib,
    ← Finset.mul_sum, gap_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cycleCost_nonneg {k : ℕ} {flat proportional : ℝ}
    (hflat : 0 ≤ flat) (hprop : 0 ≤ proportional) (level : Fin (k + 1) → ℝ) :
    0 ≤ cycleCost flat proportional level := by
  unfold cycleCost intervention
  exact add_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

/-- The manuscript's adjusted actual edge weight. -/
def edgeWeight (F eta proportional i j : ℝ) : ℝ :=
  (j - i) * (CIRRatio.sigma F eta ((i + j) / 2) - 2 * proportional)

theorem edgeWeight_eq_cost {F eta proportional i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2) :
    edgeWeight F eta proportional i j =
      2 * PairCost.gammaCost F eta i j - 2 * proportional * (j - i) := by
  rw [PairCost.twice_gammaCost_eq_sigma hF hij hm]
  rw [edgeWeight, CIRRatio.sigma_eq_theta hF eta]
  ring

/-- Actual analytic residual reward less the literal mixed cycle cost. -/
def numerator {k : ℕ} (F eta flat proportional : ℝ)
    (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ) (entry : ℝ) : ℝ :=
  (∑ r : Fin k, ∫ y in entry..crossing r,
    CycleNumerator.pairResidual F eta (level r.castSucc) (level r.succ) y) -
      cycleCost flat proportional level

theorem numerator_eq_flat {k : ℕ} (F eta flat proportional : ℝ)
    {level : Fin (k + 1) → ℝ} (hlevel : Monotone level) (crossing : Fin k → ℝ) (entry : ℝ) :
    numerator F eta flat proportional level crossing entry =
      CycleNumerator.numerator F eta flat (fun r : Fin k => level r.castSucc)
        (fun r => level r.succ) crossing entry -
          2 * proportional * (level (Fin.last k) - level 0) := by
  rw [numerator, cycleCost_eq flat proportional hlevel]
  simp only [CycleNumerator.numerator, Fintype.card_fin]
  ring

theorem numerator_continuous {k : ℕ} {F : ℝ} (hF : 1 < F)
    (eta flat proportional : ℝ) (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ) :
    Continuous (numerator F eta flat proportional level crossing) := by
  unfold numerator
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro r _
  have hi := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (CycleNumerator.pairResidual_continuous hF eta
      (level r.castSucc) (level r.succ)).intervalIntegrable a b) (crossing r)
  convert hi.neg using 1
  funext a
  exact intervalIntegral.integral_symm (crossing r) a

/-- No stochastic cycle-reward premise is needed for this actual integral identity. -/
theorem numerator_zero {k : ℕ} {F eta flat proportional : ℝ}
    (hF : 1 < F) (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ)
    (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hz : ∀ r, 0 ≤ crossing r)
    (hcross : ∀ r, ThetaKernel.theta F (crossing r) =
      ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta)) :
    numerator F eta flat proportional level crossing 0 =
      (∑ r : Fin k, edgeWeight F eta proportional (level r.castSucc) (level r.succ)) -
        ((k : ℝ) + 1) * flat := by
  have hlt : ∀ r : Fin k, level r.castSucc < level r.succ :=
    fun r => hlevel (by change r.val < r.val + 1; omega)
  rw [numerator_eq_flat F eta flat proportional hlevel.monotone crossing 0,
    CycleNumerator.numerator_at_zero hF _ _ _ hlt hm hz hcross]
  simp_rw [edgeWeight_eq_cost hF (hlt _) (hm _)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gap_sum]
  simp only [Fintype.card_fin]
  ring

/-- The entry-zero limit is the adjusted edge surplus, on the original
state coordinate and with the full one-jump intervention charge. -/
theorem numerator_tendsto_zero {k : ℕ} {F eta flat proportional : ℝ}
    (hF : 1 < F) (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ)
    (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hz : ∀ r, 0 ≤ crossing r)
    (hcross : ∀ r, ThetaKernel.theta F (crossing r) =
      ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta)) :
    Tendsto (numerator F eta flat proportional level crossing) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ r : Fin k, edgeWeight F eta proportional (level r.castSucc) (level r.succ)) -
        ((k : ℝ) + 1) * flat)) := by
  rw [← numerator_zero hF level crossing hlevel hm hz hcross]
  exact (numerator_continuous hF eta flat proportional level crossing).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

/-- A strict adjusted path surplus gives a strictly positive actual numerator
at every sufficiently small positive entry state. -/
theorem eventually_positive_entry {k : ℕ} {F eta flat proportional : ℝ}
    (hF : 1 < F) (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ)
    (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hz : ∀ r, 0 < crossing r)
    (hcross : ∀ r, ThetaKernel.theta F (crossing r) =
      ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta))
    (hsurplus : ((k : ℝ) + 1) * flat <
      ∑ r : Fin k, edgeWeight F eta proportional (level r.castSucc) (level r.succ)) :
    ∀ᶠ entry in 𝓝[>] (0 : ℝ), 0 < entry ∧ (∀ r, entry < crossing r) ∧
      0 < numerator F eta flat proportional level crossing entry := by
  have ht := numerator_tendsto_zero (flat := flat) (proportional := proportional) hF level crossing hlevel hm (fun r => (hz r).le) hcross
  have hpos := ht.eventually (eventually_gt_nhds (sub_pos.mpr hsurplus))
  have hcross' : ∀ᶠ entry : ℝ in 𝓝 0, ∀ r, entry < crossing r :=
    eventually_all.mpr (fun r => eventually_lt_nhds (hz r))
  filter_upwards [self_mem_nhdsWithin, hpos, hcross'.filter_mono nhdsWithin_le_nhds]
    with entry he hp hr
  exact ⟨he, hr, hp⟩

/-- Both the crossings and the profitable positive entry are constructed
from the actual Theta kernel and the strict adjusted edge surplus. -/
theorem exists_positive_ratio {k : ℕ} (hk : 0 < k) {F eta flat proportional : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (level : Fin (k + 1) → ℝ)
    (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hsurplus : ((k : ℝ) + 1) * flat <
      ∑ r : Fin k, edgeWeight F eta proportional (level r.castSucc) (level r.succ)) :
    ∃ crossing : Fin k → ℝ,
      (∀ r, 0 < crossing r ∧ ThetaKernel.theta F (crossing r) =
        ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta)) ∧
      ∃ entry : ℝ, 0 < entry ∧ (∀ r, entry < crossing r) ∧
        0 < numerator F eta flat proportional level crossing entry /
          CycleNumerator.duration F entry (crossing ⟨0, hk⟩) := by
  choose crossing hroot using fun r =>
    (ThetaKernel.exists_unique_positive_crossing hF heta (hm r)).exists
  obtain ⟨entry, he, hlt, hn⟩ := (eventually_positive_entry hF level crossing hlevel hm
    (fun r => (hroot r).1) (fun r => (hroot r).2) hsurplus).exists
  exact ⟨crossing, hroot, entry, he, hlt,
    div_pos hn (CycleNumerator.duration_pos hF he (hlt ⟨0, hk⟩))⟩

/-- The unique actual inverse-sigma midpoint at the proportional charge. -/
def cutoff {F eta proportional : ℝ} (hF : 1 < F) (heta : 0 < eta) (hprop : 0 < proportional) : ℝ :=
  Classical.choose (SigmaEndpoints.exists_unique_sigma_eq hF heta (by positivity : 0 < 2 * proportional))

theorem cutoff_spec {F eta proportional : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hprop : 0 < proportional) :
    eta < cutoff hF heta hprop ∧ CIRRatio.sigma F eta (cutoff hF heta hprop) = 2 * proportional :=
  (Classical.choose_spec (SigmaEndpoints.exists_unique_sigma_eq hF heta
    (by positivity : 0 < 2 * proportional))).1

/-- Exactly the edges strictly below the inverse-sigma midpoint have positive weight. -/
theorem edgeWeight_pos_iff {F eta proportional i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hprop : 0 < proportional)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    0 < edgeWeight F eta proportional i j ↔ (i + j) / 2 < cutoff hF heta hprop := by
  have hs := cutoff_spec hF heta hprop
  rw [edgeWeight, mul_pos_iff_of_pos_left (sub_pos.mpr hij), sub_pos, ← hs.2]
  constructor
  · intro h
    by_contra hn
    have hle := (CIRRatio.sigma_properties hF heta).1.antitoneOn hs.1 hm (le_of_not_gt hn)
    exact (not_lt_of_ge hle) h
  · intro h
    exact (CIRRatio.sigma_properties hF heta).1 hm hs.1 h

/-- The actual cutoff obeys the manuscript's strict explicit ceiling. -/
theorem cutoff_lt_ceiling {F eta proportional : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hprop : 0 < proportional) :
    cutoff hF heta hprop < eta + ((1 + 1 / F) * eta ^ 2) / (4 * proportional) := by
  have hs := cutoff_spec hF heta hprop
  have hk := ThetaKernel.tangent_coefficient_pos hF
  have hb := (CIRRatio.sigma_properties hF heta).2.2.1 _ hs.1
  rw [hs.2] at hb
  have hnum := (lt_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk)
    (sub_pos.mpr hs.1))).mp hb
  have hbound : 4 * proportional * (cutoff hF heta hprop - eta) < eta ^ 2 / (F / (F + 1)) :=
    (lt_div_iff₀ hk).mpr (by nlinarith)
  rw [CIRRatio.ceiling_eq_paperW hF eta] at hbound
  have hfinal : cutoff hF heta hprop - eta < ((1 + 1 / F) * eta ^ 2) / (4 * proportional) :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

/-- An individual adjusted edge is positive precisely when its actual
pair cost exceeds its proportional one-way charge. -/
theorem edgeWeight_pos_iff_pairCost {F eta proportional i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2) :
    0 < edgeWeight F eta proportional i j ↔
      proportional * (j - i) < PairCost.gammaCost F eta i j := by
  rw [edgeWeight_eq_cost hF hij hm]
  constructor <;> intro h <;> linarith

/-- Every increasing menu edge has midpoint no smaller than the first edge. -/
private theorem first_midpoint_le {N : ℕ} {level : Fin (N + 2) → ℝ}
    (hlevel : Monotone level) {a b : Fin (N + 2)} (hab : a < b) :
    (level 0 + level 1) / 2 ≤ (level a + level b) / 2 := by
  have h0 := hlevel (Fin.zero_le a)
  have h1 := hlevel (show (1 : Fin (N + 2)) ≤ b by
    rw [Fin.le_iff_val_le_val, Fin.val_one]
    omega)
  linarith

/-- The purely proportional criterion concerns precisely the anchored
one-jump, stepdown cycle family, not arbitrary switching strategies. -/
theorem exists_profitable_path_iff {N : ℕ} {F eta proportional : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (level : Fin (N + 2) → ℝ)
    (hlevel : StrictMono level) (hm : eta < (level 0 + level 1) / 2) :
    (∃ k : ℕ, 0 < k ∧ ∃ v : Fin (k + 1) → Fin (N + 2),
      v 0 = 0 ∧ StrictMono v ∧
        0 < ∑ r : Fin k, edgeWeight F eta proportional (level (v r.castSucc)) (level (v r.succ))) ↔
      proportional * (level 1 - level 0) < PairCost.gammaCost F eta (level 0) (level 1) := by
  have h01 : level 0 < level 1 := hlevel (by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_one]
    norm_num)
  constructor
  · rintro ⟨k, _, v, _, hv, hsum⟩
    by_contra hn
    have hc : PairCost.gammaCost F eta (level 0) (level 1) ≤
        proportional * (level 1 - level 0) := le_of_not_gt hn
    have hfirst : CIRRatio.sigma F eta ((level 0 + level 1) / 2) ≤ 2 * proportional := by
      have he := edgeWeight_eq_cost (proportional := proportional) hF h01 hm
      have hnw : edgeWeight F eta proportional (level 0) (level 1) ≤ 0 := by linarith
      dsimp [edgeWeight] at hnw
      by_contra hn
      exact (not_lt_of_ge hnw) (mul_pos (sub_pos.mpr h01) (sub_pos.mpr (lt_of_not_ge hn)))
    have hnonpos : ∀ r : Fin k,
        edgeWeight F eta proportional (level (v r.castSucc)) (level (v r.succ)) ≤ 0 := by
      intro r
      have hvr : v r.castSucc < v r.succ := hv (by change r.val < r.val + 1; omega)
      have hmid := first_midpoint_le hlevel.monotone hvr
      have hanti := (CIRRatio.sigma_properties hF heta).1.antitoneOn hm (hm.trans_le hmid) hmid
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlevel hvr).le)
        (sub_nonpos.mpr (hanti.trans hfirst))
    have hs := Finset.sum_nonpos (fun r (_ : r ∈ (Finset.univ : Finset (Fin k))) => hnonpos r)
    linarith
  · intro hc
    let v : Fin 2 → Fin (N + 2) := fun r => ⟨r.val, by omega⟩
    refine ⟨1, by omega, v, rfl, ?_, ?_⟩
    · intro a b hab
      exact hab
    · rw [Fin.sum_univ_one]
      have hvone : v 1 = 1 := by apply Fin.ext; simp [v]
      have hvzero : v 0 = 0 := rfl
      change 0 < edgeWeight F eta proportional (level (v 0)) (level (v 1))
      rw [hvzero, hvone]
      exact (edgeWeight_pos_iff_pairCost hF h01 hm).2 hc

/-- The crossing states have the reverse order required by the actual
one-jump-entry, stepdown construction. -/
theorem crossings_strictAnti {k : ℕ} {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta)
    {level : Fin (k + 1) → ℝ} (hlevel : StrictMono level) {crossing : Fin k → ℝ}
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hcross : ∀ r, ThetaKernel.theta F (crossing r) =
      ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta)) :
    StrictAnti crossing := by
  intro r s hrs
  have hleft := hlevel (show r.castSucc < s.castSucc from hrs)
  have hright := hlevel (show r.succ < s.succ by change r.val + 1 < s.val + 1; omega)
  exact CycleNumerator.crossing_reverse_order hF heta (hm r) (by linarith)
    (hcross r) (hcross s)

/-- Moving the entry into the positive state space cannot increase the
pre-crossing reward integral. This gives the necessary half of the
pure-proportional cycle criterion, not just a sufficient limiting test. -/
theorem numerator_le_zero {k : ℕ} {F eta flat proportional entry : ℝ}
    (hF : 1 < F) (level : Fin (k + 1) → ℝ) (crossing : Fin k → ℝ)
    (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (he : 0 ≤ entry) (hecross : ∀ r, entry ≤ crossing r)
    (hcross : ∀ r, ThetaKernel.theta F (crossing r) =
      ((level r.castSucc + level r.succ) / 2) / ((level r.castSucc + level r.succ) / 2 - eta)) :
    numerator F eta flat proportional level crossing entry ≤
      numerator F eta flat proportional level crossing 0 := by
  unfold numerator
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro r _
  have hi := CycleNumerator.pairResidual_continuous hF eta (level r.castSucc) (level r.succ)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 entry) (hi.intervalIntegrable (μ := volume) entry (crossing r))
  have hn : 0 ≤ ∫ y in (0 : ℝ)..entry,
      CycleNumerator.pairResidual F eta (level r.castSucc) (level r.succ) y := by
    apply intervalIntegral.integral_nonneg he
    intro y hy
    exact mul_nonneg (sub_nonneg.mpr (hlevel (show r.castSucc < r.succ by
      change r.val < r.val + 1; omega)).le)
      (EdgeCeiling.residual_nonneg_before _ eta _ (crossing r) y (hm r)
        (he.trans (hecross r)) ⟨hy.1, hy.2.trans (hecross r)⟩
        (ThetaKernel.theta_monotoneOn hF) (hcross r))
  linarith

/-- Exact iff for a genuinely positive-entry numerator in the specified
cycle family. It makes no all-strategy inactivity claim. -/
theorem exists_positive_entry_iff {N : ℕ} {F eta proportional : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (level : Fin (N + 2) → ℝ)
    (hlevel : StrictMono level) (hm : eta < (level 0 + level 1) / 2) :
    (∃ k : ℕ, 0 < k ∧ ∃ v : Fin (k + 1) → Fin (N + 2),
      v 0 = 0 ∧ StrictMono v ∧ ∃ crossing : Fin k → ℝ,
      (∀ r, 0 < crossing r ∧ ThetaKernel.theta F (crossing r) =
        ((level (v r.castSucc) + level (v r.succ)) / 2) /
          ((level (v r.castSucc) + level (v r.succ)) / 2 - eta)) ∧
      ∃ entry : ℝ, 0 < entry ∧ (∀ r, entry < crossing r) ∧
        0 < numerator F eta 0 proportional (level ∘ v) crossing entry) ↔
      proportional * (level 1 - level 0) < PairCost.gammaCost F eta (level 0) (level 1) := by
  constructor
  · rintro ⟨k, hk, v, hv0, hv, crossing, hr, entry, he, her, hn⟩
    have hp : ∀ r : Fin k, eta < ((level ∘ v) r.castSucc + (level ∘ v) r.succ) / 2 := by
      intro r
      exact hm.trans_le (first_midpoint_le hlevel.monotone (hv (by
        change r.val < r.val + 1; omega)))
    have hle := numerator_le_zero (flat := 0) (proportional := proportional) hF (level ∘ v) crossing (hlevel.comp hv) hp he.le
      (fun r => (her r).le) (fun r => (hr r).2)
    have hzero := numerator_zero (flat := 0) (proportional := proportional) hF
      (level ∘ v) crossing (hlevel.comp hv) hp (fun r => (hr r).1.le) (fun r => (hr r).2)
    have hsum : 0 < ∑ r : Fin k,
        edgeWeight F eta proportional (level (v r.castSucc)) (level (v r.succ)) := by
      simpa only [mul_zero, sub_zero, Function.comp_apply] using hn.trans_le (hle.trans_eq hzero)
    exact (exists_profitable_path_iff hF heta level hlevel hm).1 ⟨k, hk, v, hv0, hv, hsum⟩
  · intro hc
    obtain ⟨k, hk, v, hv0, hv, hsum⟩ := (exists_profitable_path_iff hF heta level hlevel hm).2 hc
    have hp : ∀ r : Fin k, eta < ((level ∘ v) r.castSucc + (level ∘ v) r.succ) / 2 := by
      intro r
      exact hm.trans_le (first_midpoint_le hlevel.monotone (hv (by
        change r.val < r.val + 1; omega)))
    obtain ⟨crossing, hr, entry, he, her, hn⟩ := exists_positive_ratio hk hF heta
      (level ∘ v) (hlevel.comp hv) hp (show ((k : ℝ) + 1) * 0 < _ by simpa using hsum)
    exact ⟨k, hk, v, hv0, hv, crossing, hr, entry, he, her,
      (div_pos_iff_of_pos_right (CycleNumerator.duration_pos hF he (her ⟨0, hk⟩))).1 hn⟩

end ItoPort.MixedCycleCosts
