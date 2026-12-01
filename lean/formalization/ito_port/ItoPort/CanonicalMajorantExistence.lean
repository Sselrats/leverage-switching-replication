import ItoPort.LeastConcaveMajorant
import ItoPort.ConcaveTailMajorant
import ItoPort.CanonicalObstacleLimits
import Mathlib.Tactic.Linarith

/-!
# Existence of the actual canonical concave majorant

The scale-coordinate envelope is constructed from the actual canonical CIR
obstacle. Its analytic upper bound is supplied by the proved obstacle
boundary data and the explicit concave-tail construction. The generic helper
below transports a finite entrance limit and an actual upper bound to a
bounded least majorant near the entrance.

No contact-interval shape or state-space verification regularity is asserted
by this module.
-/

noncomputable section
namespace ItoPort.CanonicalMajorantExistence
open Set Filter
open scoped Topology

/-- A finite obstacle limit and one bounded-above concave majorant yield an
actual absolute bound on the least envelope near negative infinity. -/
private theorem envelope_left_bounded {v U : ℝ → ℝ} {L M : ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ y, v y ≤ U y) (hUM : ∀ y, U y ≤ M)
    (hlim : Tendsto v atBot (𝓝 L)) :
    ∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |LeastConcaveMajorant.envelope v y| ≤ K := by
  have hl : ∀ᶠ y in atBot, L - 1 < v y :=
    hlim.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨A, hA⟩ := eventually_atBot.1 hl
  refine ⟨A, |L| + |M| + 1, ?_, ?_⟩
  · linarith [abs_nonneg L, abs_nonneg M]
  · intro y hy
    have hlo := LeastConcaveMajorant.le_envelope hU hvU y
    have hhi := (LeastConcaveMajorant.envelope_le hU hvU y).trans (hUM y)
    have hlv := hA y hy
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le L, le_abs_self M, abs_nonneg L, abs_nonneg M]

private theorem envelope_spec_of_upper {v U : ℝ → ℝ} {L M Y : ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ y, v y ≤ U y) (hUM : ∀ y, U y ≤ M)
    (htail : ∀ y, Y ≤ y → U y = v y) (hlim : Tendsto v atBot (𝓝 L)) :
    IsLeast (LeastConcaveMajorant.Majorants v) (LeastConcaveMajorant.envelope v) ∧
      Continuous (LeastConcaveMajorant.envelope v) ∧
      LocallyLipschitz (LeastConcaveMajorant.envelope v) ∧
      BddAbove (range (LeastConcaveMajorant.envelope v)) ∧
      (∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |LeastConcaveMajorant.envelope v y| ≤ K) ∧
      (∃ Z : ℝ, ∀ y, Z ≤ y → LeastConcaveMajorant.envelope v y = v y) := by
  refine ⟨LeastConcaveMajorant.envelope_isLeast hU hvU,
    LeastConcaveMajorant.envelope_continuous hU hvU,
    LeastConcaveMajorant.envelope_locallyLipschitz hU hvU, ?_, ?_, ?_⟩
  · refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (LeastConcaveMajorant.envelope_le hU hvU y).trans (hUM y)
  · exact envelope_left_bounded hU hvU hUM hlim
  · exact ⟨Y, fun y hy => LeastConcaveMajorant.envelope_eq_at_of_upper_eq hU hvU (htail y hy)⟩

open Switching

/-- The canonical least concave majorant is the actual pointwise infimum
applied to the actual obstacle in the actual CIR scale coordinate. -/
def majorant {F : ℝ} (hF : 1 < F) (eta cost r i j : ℝ) : ℝ → ℝ :=
  LeastConcaveMajorant.envelope (CanonicalScaleShape.scaled hF eta cost r i j)

variable {F eta cost r i j : ℝ}
  (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
  (hactive : PairPremiumRegularity.Active F cost r j eta)
  (hD : PairPremiumRegularity.value F cost r i eta -
    PairPremiumRegularity.value F cost r j eta ≤ 0)

local notation "V" => CanonicalScaleShape.scaled hF eta cost r i j
local notation "C" => majorant hF eta cost r i j
include hc hr hri hij hactive hD

/-- An explicit concave upper function follows from the actual CIR boundary
data. No finite-majorant or asymptotic premise is required from the caller. -/
theorem exists_upper :
    ∃ U : ℝ → ℝ, ∃ M A Y : ℝ, ConcaveOn ℝ univ U ∧ Continuous U ∧
      (∀ y, V y ≤ U y) ∧ (∀ y, U y ≤ M) ∧
      (∀ y, y ≤ A → U y = M) ∧ (∀ y, Y ≤ y → U y = V y) := by
  obtain ⟨R, hconc, hdiff, hbounded, hnegative, hintercept⟩ :=
    CanonicalObstacleLimits.scaled_majorant_data hF hc hr hri hij hactive hD
  obtain ⟨U, M, Y, hU, hUc, hvU, hUM, hleft, hright⟩ :=
    ConcaveTailMajorant.exists_majorant hbounded hconc hdiff hnegative hintercept
  exact ⟨U, M, max R 0, Y, hU, hUc, hvU, hUM, hleft, hright⟩

/-- All existence and boundary conclusions for the actual least majorant.
The single-interval noncontact geometry and state-space smoothness are not
part of this statement. -/
theorem majorant_spec :
    IsLeast (LeastConcaveMajorant.Majorants V) C ∧ Continuous C ∧ LocallyLipschitz C ∧
      BddAbove (range C) ∧
      (∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |C y| ≤ K) ∧
      (∃ Y : ℝ, ∀ y, Y ≤ y → C y = V y) := by
  obtain ⟨U, M, _, Y, hU, _, hvU, hUM, _, htail⟩ :=
    exists_upper hF hc hr hri hij hactive hD
  obtain ⟨L, hL⟩ := CanonicalObstacleLimits.exists_scaled_entrance_limit
    (i := i) hF hc hr (hri.trans hij) hactive
  exact envelope_spec_of_upper hU hvU hUM htail hL

theorem majorant_isLeast : IsLeast (LeastConcaveMajorant.Majorants V) C :=
  (majorant_spec hF hc hr hri hij hactive hD).1

theorem majorant_concave : ConcaveOn ℝ univ C :=
  (majorant_isLeast hF hc hr hri hij hactive hD).1.1

theorem le_majorant (y : ℝ) : V y ≤ C y :=
  (majorant_isLeast hF hc hr hri hij hactive hD).1.2 y

/-- Leastness against every candidate; its existence is already proved above. -/
theorem majorant_le {W : ℝ → ℝ} (hW : ConcaveOn ℝ univ W)
    (hvW : ∀ y, V y ≤ W y) (y : ℝ) : C y ≤ W y :=
  (majorant_isLeast hF hc hr hri hij hactive hD).2 ⟨hW, hvW⟩ y

theorem majorant_continuous : Continuous C :=
  (majorant_spec hF hc hr hri hij hactive hD).2.1

theorem majorant_locallyLipschitz : LocallyLipschitz C :=
  (majorant_spec hF hc hr hri hij hactive hD).2.2.1

theorem majorant_bddAbove : BddAbove (range C) :=
  (majorant_spec hF hc hr hri hij hactive hD).2.2.2.1

theorem majorant_left_bounded :
    ∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |C y| ≤ K :=
  (majorant_spec hF hc hr hri hij hactive hD).2.2.2.2.1

theorem majorant_right_contact : ∃ Y : ℝ, ∀ y, Y ≤ y → C y = V y :=
  (majorant_spec hF hc hr hri hij hactive hD).2.2.2.2.2

theorem isOpen_noncontact : IsOpen {y | V y < C y} :=
  isOpen_lt (CanonicalScaleShape.scaled_continuous (i := i) hF hc hr (hri.trans hij) hactive)
    (majorant_continuous hF hc hr hri hij hactive hD)

theorem isClosed_contact : IsClosed {y | C y = V y} :=
  isClosed_eq (majorant_continuous hF hc hr hri hij hactive hD)
    (CanonicalScaleShape.scaled_continuous (i := i) hF hc hr (hri.trans hij) hactive)

end ItoPort.CanonicalMajorantExistence
