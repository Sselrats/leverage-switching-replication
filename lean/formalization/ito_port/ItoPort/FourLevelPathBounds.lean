import Switching.SubmenuReindex
import Mathlib.Tactic.IntervalCases

/-!
# Exact path comparisons on four levels

The bounds cover all starting labels. In particular, proper submenus which
remove the original anchor are included. These are finite-path statements;
actual CIR control is connected in the concrete example modules.
-/

noncomputable section
namespace ItoPort.FourLevelPathBounds
open Switching PathCertificate SubmenuThreshold Set

/-- Every path of at most two edges is controlled by the six single-edge
scores and the four strictly increasing two-edge scores. -/
theorem restricted_short_score_le {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {U : ℝ}
    (hzero : 0 ≤ U)
    (hedge : ∀ a b : ℕ, a < b → b ≤ 3 → c a b ≤ U)
    (htwo : ∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (c a b + c b d) ≤ U)
    {b k : ℕ} {s : ℝ} (hp : RestrictedPath c M b k s) (hb : b ≤ 3) (hk : k ≤ 2) :
    2 * s / ((k : ℝ) + 1) ≤ U := by
  cases hp with
  | zero a _ => simpa using hzero
  | @step a b k s hab _ hp =>
      cases hp with
      | zero a _ =>
          have h := hedge a b hab hb
          norm_num
          linarith
      | @step d a l t hda _ hprev =>
          cases hprev with
          | zero d _ =>
              have h := htwo d a b hda hab hb
              norm_num at h ⊢
              linarith
          | step _ _ _ => omega

/-- Missing any of the four labels rules out the three-edge path. -/
theorem proper_threshold_le {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {U : ℝ}
    (hzero : 0 ≤ U)
    (hedge : ∀ a b : ℕ, a < b → b ≤ 3 → c a b ≤ U)
    (htwo : ∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (c a b + c b d) ≤ U)
    (hM : M ⊂ Finset.range 4) : SubmenuThreshold.threshold c M 3 ≤ U := by
  apply SubmenuThreshold.threshold_le_iff.mpr
  refine ⟨hzero, ?_⟩
  intro b k s hb hp
  exact restricted_short_score_le hzero hedge htwo hp hb
    (by have := hp.length_lt_of_proper hM; omega)

/-- The full consecutive path, with its actual intervention normalization. -/
theorem full_score_le_threshold (c : ℕ → ℕ → ℝ) :
    (c 0 1 + c 1 2 + c 2 3) / 2 ≤ FiniteMenuThreshold.threshold c 3 := by
  have h01 : CostPath c 1 1 (c 0 1) := by
    simpa using CostPath.step (c := c) (show 0 < 1 by omega) CostPath.zero
  have hp := CostPath.step (show 2 < 3 by omega)
    (CostPath.step (show 1 < 2 by omega) h01)
  have h := FiniteMenuThreshold.score_le_threshold (show 3 ≤ 3 by omega) hp
  norm_num at h
  linarith

/-- A full threshold upper bound from precisely the single/two/three-edge cases. -/
theorem threshold_le {c : ℕ → ℕ → ℝ} {U : ℝ}
    (hzero : 0 ≤ U)
    (hedge : ∀ a b : ℕ, a < b → b ≤ 3 → c a b ≤ U)
    (htwo : ∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (c a b + c b d) ≤ U)
    (hfull : (c 0 1 + c 1 2 + c 2 3) / 2 ≤ U) :
    FiniteMenuThreshold.threshold c 3 ≤ U := by
  apply FiniteMenuThreshold.threshold_le_iff.mpr
  intro b k s hb hp
  have hscore : 2 * s / ((k : ℝ) + 1) ≤ U := by
    by_cases hk : k ≤ 2
    · exact restricted_short_score_le hzero hedge htwo
        (costPath_restricted_full hp hb) hb hk
    · have hlen := hp.length_le_end
      have hk3 : k = 3 := by omega
      have hb3 : b = 3 := by omega
      have hs := GeometricMenu.costPath_full_length hp (by omega)
      subst k
      subst b
      norm_num [Finset.sum_range_succ] at hs
      rw [hs]
      norm_num
      linarith
  have h := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp hscore
  simpa only [mul_comm] using h

/-- Actual finite maximum over anchored paths of at most two edges. -/
def shortRecords (c : ℕ → ℕ → ℝ) : Finset (ℕ × ℕ × ℝ) :=
  (GeometricMenu.allPaths c 3).filter (fun p => p.2.1 ≤ 2)

theorem shortRecords_nonempty (c : ℕ → ℕ → ℝ) : (shortRecords c).Nonempty := by
  refine ⟨(0, 0, 0), Finset.mem_filter.mpr ⟨?_, by norm_num⟩⟩
  exact (GeometricMenu.mem_allPaths_iff c 3 0 0 0).mpr ⟨by omega, CostPath.zero⟩

def shortThreshold (c : ℕ → ℕ → ℝ) : ℝ :=
  (shortRecords c).sup' (shortRecords_nonempty c) GeometricMenu.recordScore

theorem shortThreshold_le {c : ℕ → ℕ → ℝ} {U : ℝ}
    (hzero : 0 ≤ U)
    (hedge : ∀ a b : ℕ, a < b → b ≤ 3 → c a b ≤ U)
    (htwo : ∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (c a b + c b d) ≤ U) : shortThreshold c ≤ U := by
  apply Finset.sup'_le
  rintro ⟨b, k, s⟩ hmem
  obtain ⟨hmem, hk⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hb, hp⟩ := (GeometricMenu.mem_allPaths_iff c 3 b k s).mp hmem
  exact restricted_short_score_le hzero hedge htwo (costPath_restricted_full hp hb) hb hk

theorem score013_le_shortThreshold (c : ℕ → ℕ → ℝ) :
    (2 / 3 : ℝ) * (c 0 1 + c 1 3) ≤ shortThreshold c := by
  have h01 : CostPath c 1 1 (c 0 1) := by
    simpa using CostPath.step (c := c) (show 0 < 1 by omega) CostPath.zero
  have hp := CostPath.step (show 1 < 3 by omega) h01
  have h := Finset.le_sup' GeometricMenu.recordScore
    (s := shortRecords c) (b := (3, 2, c 0 1 + c 1 3))
    (Finset.mem_filter.mpr ⟨(GeometricMenu.mem_allPaths_iff c 3 3 2 _).mpr
      ⟨le_rfl, hp⟩, by norm_num⟩)
  change 2 * (c 0 1 + c 1 3) / ((2 : ℝ) + 1) ≤ shortThreshold c at h
  linarith

end ItoPort.FourLevelPathBounds
