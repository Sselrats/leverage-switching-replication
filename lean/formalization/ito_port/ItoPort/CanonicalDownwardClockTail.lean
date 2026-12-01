import ItoPort.CanonicalEntryClock

/-!
# Sublinear growth of the actual downward CIR clock

The tail-to-flux ratio tends to zero. Splitting its actual Green integral at
a sufficiently large finite point gives an arbitrarily small linear bound
for the downward clock. This is the extra tail control needed in the stopped
hitting-time limit; bounded slopes alone would not suffice.
-/

noncomputable section
namespace ItoPort.CanonicalDownwardClockTail
open Switching Set Filter MeasureTheory
open scoped Topology

/-- The bounded-slope extension agrees with the actual downward Green clock
on its holding half-line, up to the boundary value. -/
theorem clock_difference {F b y : ℝ} (hF : 1 < F) (hb : 0 < b) (hby : b ≤ y) :
    CanonicalEntryClock.down F b y - CanonicalEntryClock.down F b b =
      GreenPoisson.downward F b y := by
  have hi := GreenPoisson.downwardDensity_intervalIntegrable hF hb (hb.trans_le hby)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := b) (b := y) (f := CanonicalEntryClock.down F b)
    (f' := GreenPoisson.downwardDensity F)
    (fun t ht => by
      rw [uIcc_of_le hby] at ht
      convert CanonicalEntryClock.down_hasDerivAt hF hb ht.1 using 1
      simp [GreenPoisson.downwardDensity, sub_div, one_div]) hi
  exact he.symm

theorem downward_nonneg {F b y : ℝ} (hF : 1 < F) (hb : 0 < b) (hby : b ≤ y) :
    0 ≤ GreenPoisson.downward F b y := by
  apply intervalIntegral.integral_nonneg hby
  intro t ht
  exact (GreenPoisson.downwardDensity_pos hF (hb.trans_le ht.1)).le

/-- Actual Green integral sublinearity, in the precise epsilon form used for
terminal expectations on shrinking survival events. -/
theorem downward_small_linear_bound {F b : ℝ} (hF : 1 < F) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, b ≤ y → GreenPoisson.downward F b y ≤ ε * y + C := by
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((GammaTailRatio.downwardDensity_tendsto_zero hF).eventually_lt_const he)
  let R := max b r
  have hbR : b ≤ R := le_max_left _ _
  have hR : 0 < R := hb.trans_le hbR
  refine ⟨GreenPoisson.downward F b R, downward_nonneg hF hb hbR, ?_⟩
  intro y hby
  have hy : 0 < y := hb.trans_le hby
  by_cases hyR : y ≤ R
  · have hn : 0 ≤ ∫ t in y..R, GreenPoisson.downwardDensity F t :=
      intervalIntegral.integral_nonneg hyR fun t ht =>
        (GreenPoisson.downwardDensity_pos hF (hy.trans_le ht.1)).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (GreenPoisson.downwardDensity_intervalIntegrable hF hb hy)
      (GreenPoisson.downwardDensity_intervalIntegrable hF hy hR)
    change GreenPoisson.downward F b y + _ = GreenPoisson.downward F b R at hadd
    nlinarith
  · have hRy := (lt_of_not_ge hyR).le
    have hsmall := intervalIntegral.integral_mono_on hRy
      (GreenPoisson.downwardDensity_intervalIntegrable hF hR hy)
      (intervalIntegrable_const (c := ε)) (fun t ht => (hr t ((le_max_right b r).trans ht.1)).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsmall
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (GreenPoisson.downwardDensity_intervalIntegrable hF hb hR)
      (GreenPoisson.downwardDensity_intervalIntegrable hF hR hy)
    change GreenPoisson.downward F b R + _ = GreenPoisson.downward F b y at hadd
    nlinarith

theorem clock_small_linear_bound {F b : ℝ} (hF : 1 < F) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, b ≤ y →
      CanonicalEntryClock.down F b y - CanonicalEntryClock.down F b b ≤ ε * y + C := by
  obtain ⟨C, hC, hbound⟩ := downward_small_linear_bound hF hb he
  exact ⟨C, hC, fun y hy => (clock_difference hF hb hy).trans_le (hbound y hy)⟩

end ItoPort.CanonicalDownwardClockTail
