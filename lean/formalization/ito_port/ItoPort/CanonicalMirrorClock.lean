import ItoPort.CanonicalEntryClock
import ItoPort.CIRSwitchingIto
import Switching.ContactArea

/-!
# A mirror-policy clock on the original CIR state

The transitions are 2 to 0 at b, 0 to 1 at z, 1 to 0 at beta,
and (only when gamma is positive) 1 to 2 at gamma. The two exit
thresholds b and beta need not be ordered. The derivative-based CIR
generator is -1 on every holding domain. Only the entry jump at z
is positive. No reflected-state SDE, renewal law, expected count or
positive entry frequency is assumed.

At gamma = 0 the positive-state process never takes the lower exit;
the recurrent clock is the 0/1 band, while mode 2 is transient.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalMirrorClock
open Switching Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

structure Ordered (gamma z b beta : ℝ) : Prop where
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_entry : gamma < z
  entry_lt_upper : z < b
  entry_lt_exit : z < beta

theorem Ordered.entry_pos {gamma z b beta : ℝ} (ho : Ordered gamma z b beta) : 0 < z :=
  ho.gamma_nonneg.trans_lt ho.gamma_lt_entry

theorem Ordered.upper_pos {gamma z b beta : ℝ} (ho : Ordered gamma z b beta) : 0 < b :=
  ho.entry_pos.trans ho.entry_lt_upper

theorem Ordered.exit_pos {gamma z b beta : ℝ} (ho : Ordered gamma z b beta) : 0 < beta :=
  ho.entry_pos.trans ho.entry_lt_exit

def up (F r : ℝ) : ℝ → ℝ := PathCyclePoisson.upBias F 0 0 (-1) r
def down (F r : ℝ) : ℝ → ℝ := PathCyclePoisson.downBias F 0 0 (-1) r

def coefficient (F gamma b beta : ℝ) : ℝ :=
  (ContactArea.E F beta - ContactArea.E F b) /
    (ContactArea.E F beta - ContactArea.E F gamma)

def middle (F gamma beta k : ℝ) (x : ℝ) : ℝ :=
  if 0 < gamma then k * down F gamma x + (1 - k) * up F beta x else up F beta x

def bias (F gamma z b beta : ℝ) : Fin 3 → ℝ → ℝ :=
  let M := middle F gamma beta (coefficient F gamma b beta)
  ![down F z,
    (fun x => (down F z beta - M beta) + M x),
    (fun x => (down F z b - up F b b) + up F b x)]

def entryJump (F gamma z b beta : ℝ) : ℝ :=
  if 0 < gamma then
    (ContactArea.E F beta - ContactArea.E F z) *
      (ContactArea.E F b - ContactArea.E F gamma) /
        (ContactArea.E F beta - ContactArea.E F gamma)
  else ContactArea.E F beta - ContactArea.E F z

def knots (gamma z b beta : ℝ) : Finset ℝ := {gamma, z, b, beta}

theorem bias_zero (F gamma z b beta : ℝ) : bias F gamma z b beta 0 = down F z := rfl
theorem bias_one (F gamma z b beta : ℝ) : bias F gamma z b beta 1 = fun x =>
    (down F z beta - middle F gamma beta (coefficient F gamma b beta) beta) +
      middle F gamma beta (coefficient F gamma b beta) x := rfl
theorem bias_two (F gamma z b beta : ℝ) : bias F gamma z b beta 2 = fun x =>
    (down F z b - up F b b) + up F b x := rfl

theorem not_mem_knots {gamma z b beta x : ℝ} (hx : x ∉ knots gamma z b beta) :
    x ≠ gamma ∧ x ≠ z ∧ x ≠ b ∧ x ≠ beta := by
  simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hx

theorem middle_C1 {F : ℝ} (hF : 1 < F) (gamma beta k : ℝ) :
    ContDiff ℝ 1 (middle F gamma beta k) := by
  by_cases hg : 0 < gamma
  · unfold middle
    simp only [ite_eq_left hg]
    exact (contDiff_const.mul (PathCyclePoisson.downBias_C1 hF hg 0 0 (-1))).add
      (contDiff_const.mul (PathCyclePoisson.upBias_C1 hF 0 0 (-1) beta))
  · unfold middle
    simp only [ite_eq_right hg]
    exact PathCyclePoisson.upBias_C1 hF 0 0 (-1) beta

theorem bias_C1 {F gamma z b beta : ℝ} (hF : 1 < F) (hz : 0 < z) (i : Fin 3) :
    ContDiff ℝ 1 (bias F gamma z b beta i) := by
  fin_cases i
  · exact PathCyclePoisson.downBias_C1 hF hz 0 0 (-1)
  · exact contDiff_const.add (middle_C1 hF gamma beta _)
  · exact contDiff_const.add (PathCyclePoisson.upBias_C1 hF 0 0 (-1) b)

theorem middle_C2_away {F gamma beta x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hxg : x ≠ gamma) (hxb : x ≠ beta) (k : ℝ) :
    ContDiffAt ℝ 2 (middle F gamma beta k) x := by
  by_cases hg : 0 < gamma
  · unfold middle
    simp only [ite_eq_left hg]
    exact (contDiffAt_const.mul (PathCyclePoisson.downBias_C2At hF hg hxg 0 0 (-1))).add
      (contDiffAt_const.mul (PathCyclePoisson.upBias_C2At hF hx hxb 0 0 (-1)))
  · unfold middle
    simp only [ite_eq_right hg]
    exact PathCyclePoisson.upBias_C2At hF hx hxb 0 0 (-1)

theorem bias_C2_away {F gamma z b beta x : ℝ} (hF : 1 < F) (hz : 0 < z)
    (hx : 0 < x) (hn : x ∉ knots gamma z b beta) (i : Fin 3) :
    ContDiffAt ℝ 2 (bias F gamma z b beta i) x := by
  obtain ⟨hxg, hxz, hxb, hxe⟩ := not_mem_knots hn
  fin_cases i
  · exact PathCyclePoisson.downBias_C2At hF hz hxz 0 0 (-1)
  · exact contDiffAt_const.add (middle_C2_away hF hx hxg hxe _)
  · exact contDiffAt_const.add (PathCyclePoisson.upBias_C2At hF hx hxb 0 0 (-1))

theorem entryJump_pos {F gamma z b beta : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) : 0 < entryJump F gamma z b beta := by
  have hzb : ContactArea.E F z < ContactArea.E F beta := by
    rw [← sub_pos]
    rw [ContactArea.E_sub_eq_duration hF ho.entry_pos ho.exit_pos]
    exact CycleNumerator.duration_pos hF ho.entry_pos ho.entry_lt_exit
  by_cases hg : 0 < gamma
  · have hgb : ContactArea.E F gamma < ContactArea.E F b := by
      rw [← sub_pos, ContactArea.E_sub_eq_duration hF hg ho.upper_pos]
      exact CycleNumerator.duration_pos hF hg (ho.gamma_lt_entry.trans ho.entry_lt_upper)
    have hge : ContactArea.E F gamma < ContactArea.E F beta := by
      rw [← sub_pos, ContactArea.E_sub_eq_duration hF hg ho.exit_pos]
      exact CycleNumerator.duration_pos hF hg (ho.gamma_lt_entry.trans ho.entry_lt_exit)
    rw [entryJump, ite_eq_left hg]
    exact div_pos (mul_pos (sub_pos.mpr hzb) (sub_pos.mpr hgb)) (sub_pos.mpr hge)
  · simpa only [entryJump, ite_eq_right hg] using sub_pos.mpr hzb

theorem middle_increment {F gamma beta x y : ℝ} (hF : 1 < F) (hg : 0 < gamma)
    (hgx : gamma ≤ x) (hgy : gamma ≤ y) (hxb : x ≤ beta) (hyb : y ≤ beta) (k : ℝ) :
    middle F gamma beta k y - middle F gamma beta k x =
      k * (ContactArea.E F y - ContactArea.E F x) -
        (ContactArea.A F y - ContactArea.A F x) := by
  simpa only [middle, ite_eq_left hg, CanonicalEntryClock.middle,
    up, down, CanonicalEntryClock.up, CanonicalEntryClock.down] using
    CanonicalEntryClock.middle_increment hF hg hgx hgy hxb hyb k

theorem generator_eq_of_holding {F gamma z b beta x : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) (i : Fin 3) (hx : 0 < x)
    (hn : x ∉ knots gamma z b beta)
    (hzero : i = 0 → z ≤ x) (hone : i = 1 → gamma ≤ x ∧ x ≤ beta)
    (htwo : i = 2 → x ≤ b) :
    GeneratorIdentity.generator F (bias F gamma z b beta i) x = -1 := by
  obtain ⟨hxg, hxz, hxb, hxe⟩ := not_mem_knots hn
  fin_cases i
  · exact CanonicalEntryClock.down_generator hF ho.entry_pos
      (lt_of_le_of_ne (hzero rfl) hxz.symm)
  · change GeneratorIdentity.generator F (bias F gamma z b beta 1) x = -1
    rw [bias_one, GeneratorIntegrability.generator_const_add]
    by_cases hg : 0 < gamma
    · unfold middle
      simp only [ite_eq_left hg]
      exact CanonicalEntryClock.middle_generator hF hg
        (lt_of_le_of_ne (hone rfl).1 hxg.symm)
        (lt_of_le_of_ne (hone rfl).2 hxe) _
    · unfold middle
      simp only [ite_eq_right hg]
      exact CanonicalEntryClock.up_generator hF hx (lt_of_le_of_ne (hone rfl).2 hxe)
  · change GeneratorIdentity.generator F (bias F gamma z b beta 2) x = -1
    rw [bias_two, GeneratorIntegrability.generator_const_add]
    exact CanonicalEntryClock.up_generator hF hx (lt_of_le_of_ne (htwo rfl) hxb)

/-- The boundary at zero is not included as a switching contact: the original
constructed CIR state is strictly positive. All attainable non-entry jumps
vanish in both branches. -/
theorem jump_calibration {F gamma z b beta : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) :
    bias F gamma z b beta 0 b - bias F gamma z b beta 2 b = 0 ∧
    bias F gamma z b beta 0 beta - bias F gamma z b beta 1 beta = 0 ∧
    (0 < gamma → bias F gamma z b beta 2 gamma - bias F gamma z b beta 1 gamma = 0) ∧
    bias F gamma z b beta 1 z - bias F gamma z b beta 0 z = entryJump F gamma z b beta := by
  have hd := CanonicalEntryClock.down_increment (r := z) hF ho.entry_pos
    ho.entry_lt_upper.le ho.entry_lt_exit.le
  have hdz := CanonicalEntryClock.down_increment (r := z) hF ho.entry_pos le_rfl ho.entry_lt_exit.le
  change down F z beta - down F z b = _ at hd
  change down F z beta - down F z z = _ at hdz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bias_zero, bias_two]
    dsimp only
    ring
  · rw [bias_zero, bias_one]
    dsimp only
    ring
  · intro hg
    have hge : 0 < ContactArea.E F beta - ContactArea.E F gamma := by
      rw [ContactArea.E_sub_eq_duration hF hg ho.exit_pos]
      exact CycleNumerator.duration_pos hF hg (ho.gamma_lt_entry.trans ho.entry_lt_exit)
    have hu := CanonicalEntryClock.up_increment (r := b) hF hg ho.upper_pos
      (ho.gamma_lt_entry.trans ho.entry_lt_upper).le le_rfl
    change up F b b - up F b gamma = _ at hu
    have hm := middle_increment hF hg le_rfl
      (ho.gamma_lt_entry.trans ho.entry_lt_exit).le
      (ho.gamma_lt_entry.trans ho.entry_lt_exit).le le_rfl (coefficient F gamma b beta)
    have hk : coefficient F gamma b beta *
        (ContactArea.E F beta - ContactArea.E F gamma) =
          ContactArea.E F beta - ContactArea.E F b := div_mul_cancel₀ _ hge.ne'
    rw [bias_two, bias_one]
    dsimp only
    linear_combination -hd -hu +hm +hk
  · rw [bias_one, bias_zero]
    dsimp only
    by_cases hg : 0 < gamma
    · have hm := middle_increment hF hg ho.gamma_lt_entry.le
        (ho.gamma_lt_entry.trans ho.entry_lt_exit).le ho.entry_lt_exit.le le_rfl
        (coefficient F gamma b beta)
      have hge : 0 < ContactArea.E F beta - ContactArea.E F gamma := by
        rw [ContactArea.E_sub_eq_duration hF hg ho.exit_pos]
        exact CycleNumerator.duration_pos hF hg (ho.gamma_lt_entry.trans ho.entry_lt_exit)
      have hJ : entryJump F gamma z b beta =
          (1 - coefficient F gamma b beta) * (ContactArea.E F beta - ContactArea.E F z) := by
        rw [entryJump, ite_eq_left hg, coefficient]
        field_simp [hge.ne']
        ring
      rw [hJ]
      linear_combination hdz - hm
    · have hu := CanonicalEntryClock.up_increment (r := beta) hF ho.entry_pos ho.exit_pos
        ho.entry_lt_exit.le le_rfl
      change up F beta beta - up F beta z = _ at hu
      simp only [middle, ite_eq_right hg, entryJump]
      linear_combination hdz - hu

theorem middle_bounds {F gamma beta : ℝ} (hF : 1 < F) (hb : 0 ≤ beta) (k : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (middle F gamma beta k) x| ≤ K ∧
      |middle F gamma beta k x| ≤ K * |x| := by
  by_cases hg : 0 < gamma
  · have he : middle F gamma beta k = CanonicalEntryClock.middle F k gamma beta := by
      funext x
      simp only [middle, ite_eq_left hg, CanonicalEntryClock.middle]
      rfl
    rw [he]
    exact CanonicalEntryClock.middle_bounds hF hg hb k
  · have he : middle F gamma beta k = up F beta := by
      funext x
      exact ite_eq_right hg
    rw [he]
    exact CanonicalEntryClock.up_bounds hF hb

theorem bias_bounds {F gamma z b beta : ℝ} (hF : 1 < F) (ho : Ordered gamma z b beta)
    (i : Fin 3) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (bias F gamma z b beta i) x| ≤ K ∧
      |bias F gamma z b beta i x| ≤ K * (1 + |x|) := by
  fin_cases i
  · change ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv (down F z) x| ≤ K ∧
        |down F z x| ≤ K * (1 + |x|)
    simpa only [zero_add, down, CanonicalEntryClock.down] using
      CanonicalEntryClock.shift_bounds 0 (CanonicalEntryClock.down_bounds hF ho.entry_pos)
  · exact CanonicalEntryClock.shift_bounds _ (middle_bounds hF ho.exit_pos.le _)
  · exact CanonicalEntryClock.shift_bounds _ (CanonicalEntryClock.up_bounds hF ho.upper_pos.le)

theorem uniform_bounds {F gamma z b beta : ℝ} (hF : 1 < F) (ho : Ordered gamma z b beta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, ∀ x : ℝ, 0 ≤ x →
      |deriv (bias F gamma z b beta i) x| ≤ K ∧
      |bias F gamma z b beta i x| ≤ K * (1 + x) := by
  choose K hK hb using bias_bounds hF ho
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x hx => ?_⟩
  have hi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  refine ⟨(hb i x).1.trans hi, ?_⟩
  have h := (hb i x).2
  rw [abs_of_nonneg hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right hi (by positivity))

theorem middle_generator_bound {F gamma beta : ℝ} (hF : 1 < F) (hb : 0 ≤ beta) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≠ gamma → x ≠ beta →
      |GeneratorIdentity.generator F (middle F gamma beta k) x| ≤ C * (1 + x) := by
  by_cases hg : 0 < gamma
  · have he : middle F gamma beta k = CanonicalEntryClock.middle F k gamma beta := by
      funext x
      simp only [middle, ite_eq_left hg, CanonicalEntryClock.middle]
      rfl
    rw [he]
    exact CanonicalEntryClock.middle_generator_bound hF hg hb k
  · have he : middle F gamma beta k = up F beta := by
      funext x
      exact ite_eq_right hg
    rw [he]
    obtain ⟨C, hC, hbnd⟩ := CanonicalEntryClock.up_generator_bound hF hb
    exact ⟨C, hC, fun x hx _ hxb => hbnd x hx hxb⟩

theorem bias_generator_bound {F gamma z b beta : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ∉ knots gamma z b beta →
      |GeneratorIdentity.generator F (bias F gamma z b beta i) x| ≤ C * (1 + x) := by
  fin_cases i
  · obtain ⟨C, hC, hbnd⟩ := CanonicalEntryClock.down_generator_bound hF ho.entry_pos
    exact ⟨C, hC, fun x hx hn => hbnd x hx (not_mem_knots hn).2.1⟩
  · obtain ⟨C, hC, hbnd⟩ := middle_generator_bound (gamma := gamma) hF ho.exit_pos.le
      (coefficient F gamma b beta)
    refine ⟨C, hC, fun x hx hn => ?_⟩
    change |GeneratorIdentity.generator F (bias F gamma z b beta 1) x| ≤ C * (1 + x)
    rw [bias_one, GeneratorIntegrability.generator_const_add]
    exact hbnd x hx (not_mem_knots hn).1 (not_mem_knots hn).2.2.2
  · obtain ⟨C, hC, hbnd⟩ := CanonicalEntryClock.up_generator_bound hF ho.upper_pos.le
    refine ⟨C, hC, fun x hx hn => ?_⟩
    change |GeneratorIdentity.generator F (bias F gamma z b beta 2) x| ≤ C * (1 + x)
    rw [bias_two, GeneratorIntegrability.generator_const_add]
    exact hbnd x hx (not_mem_knots hn).2.2.1

theorem generator_bound {F gamma z b beta : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 3, ∀ x, 0 < x → x ∉ knots gamma z b beta →
      |GeneratorIdentity.generator F (bias F gamma z b beta i) x| ≤ C * (1 + x) := by
  choose C hC hbnd using bias_generator_bound hF ho
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun i x hx hn => ?_⟩
  have hi : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  exact (hbnd i x hx hn).trans (mul_le_mul_of_nonneg_right hi (by positivity))

theorem bias_regularity {F gamma z b beta : ℝ} (hF : 1 < F)
    (ho : Ordered gamma z b beta) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F gamma z b beta)) := by
  obtain ⟨K, hK, hb⟩ := uniform_bounds hF ho
  obtain ⟨C, hC, hg⟩ := generator_bound hF ho
  exact ⟨{
    knots := fun _ => knots gamma z b beta
    first := fun i => (bias_C1 hF ho.entry_pos i).contDiffOn
    second := fun i x hx => (bias_C2_away hF ho.entry_pos hx.1 hx.2 i).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i x hx => (hb i x hx.le).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := hg
  }⟩

/-- Contacts of the original-state mirror policy. The gamma contact is
present only for a strictly positive threshold. -/
def Contact (gamma z b beta : ℝ) (i j : Fin 3) (x : ℝ) : Prop :=
  (i = 2 ∧ j = 0 ∧ x = b) ∨ (i = 0 ∧ j = 1 ∧ x = z) ∨
    (i = 1 ∧ j = 0 ∧ x = beta) ∨ (0 < gamma ∧ i = 1 ∧ j = 2 ∧ x = gamma)

theorem jump_eq_of_contact {F gamma z b beta x : ℝ} {i j : Fin 3}
    (hF : 1 < F) (ho : Ordered gamma z b beta) (h : Contact gamma z b beta i j x) :
    bias F gamma z b beta j x - bias F gamma z b beta i x =
      if i = 0 ∧ j = 1 then entryJump F gamma z b beta else 0 := by
  obtain ⟨h20, h10, h12, h01⟩ := jump_calibration hF ho
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hg, rfl, rfl, rfl⟩
  · simpa using h20
  · simpa using h01
  · simpa using h10
  · simpa using h12 hg

/-- The actual relaxed mirror policy's transition relation has a clock jump
depending only on whether the new mode is the middle mode. -/
theorem jump_eq_of_transition {F gamma z b beta x : ℝ} {i j : Fin 3}
    (hF : 1 < F) (ho : Ordered gamma z b beta) (hx : 0 < x)
    (h : RelaxedFourThresholdPolicy.MirrorTransition gamma z b beta i j x) :
    bias F gamma z b beta j x - bias F gamma z b beta i x =
      if j = 1 then entryJump F gamma z b beta else 0 := by
  obtain ⟨h20, h10, h12, h01⟩ := jump_calibration hF ho
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa only [ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)] using h20
  · simpa using h01
  · simpa only [ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)] using h10
  · simpa only [ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)] using h12 hx

theorem generator_eq_of_open_holding {F gamma z b beta x : ℝ} {i : Fin 3}
    (hF : 1 < F) (ho : Ordered gamma z b beta) (hx : 0 < x)
    (h : RelaxedFourThresholdPolicy.MirrorContinuationOpen gamma z b beta i x) :
    GeneratorIdentity.generator F (bias F gamma z b beta i) x = -1 := by
  fin_cases i
  · exact CanonicalEntryClock.down_generator hF ho.entry_pos (h.1 rfl)
  · change GeneratorIdentity.generator F (bias F gamma z b beta 1) x = -1
    rw [bias_one, GeneratorIntegrability.generator_const_add]
    by_cases hg : 0 < gamma
    · unfold middle
      simp only [ite_eq_left hg]
      exact CanonicalEntryClock.middle_generator hF hg (h.2.1 rfl).1 (h.2.1 rfl).2 _
    · unfold middle
      simp only [ite_eq_right hg]
      exact CanonicalEntryClock.up_generator hF hx (h.2.1 rfl).2
  · change GeneratorIdentity.generator F (bias F gamma z b beta 2) x = -1
    rw [bias_two, GeneratorIntegrability.generator_const_add]
    exact CanonicalEntryClock.up_generator hF hx (h.2.2 rfl)

end ItoPort.CanonicalMirrorClock
