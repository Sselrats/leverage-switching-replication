import Mathlib.Analysis.Convex.Continuous

/-!
# The least finite concave majorant on the real line

For a real-valued obstacle, take the pointwise infimum of the values of all
real-valued concave majorants. One explicit concave upper bound guarantees
nonemptiness; the obstacle itself bounds every value set below. Thus the
conditional real infimum is genuine at every point. Its concavity is proved
directly from the concavity inequalities of all majorants.

This is a generic construction. Existence of a suitable upper bound for a
particular CIR obstacle, and affinity on noncontact intervals, are separate
results and are not assumed as conclusions here.
-/

noncomputable section
namespace ItoPort.LeastConcaveMajorant

open Set
open scoped Topology

/-- All finite, real-valued concave functions lying above the obstacle. -/
def Majorants (v : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {u | ConcaveOn ℝ univ u ∧ ∀ x, v x ≤ u x}

/-- The actual set of admissible values at one point. -/
def values (v : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  (fun u : ℝ → ℝ => u x) '' Majorants v

/-- Pointwise real infimum over all finite concave majorants. Its meaningful
use is justified below by a single concave upper bound. -/
def envelope (v : ℝ → ℝ) (x : ℝ) : ℝ := sInf (values v x)

variable {v U : ℝ → ℝ}

/-- An explicit upper majorant makes the family nonempty. -/
theorem majorants_nonempty (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    (Majorants v).Nonempty := ⟨U, hU, hvU⟩

theorem values_nonempty (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) (x : ℝ) :
    (values v x).Nonempty := ⟨U x, U, ⟨hU, hvU⟩, rfl⟩

/-- The obstacle bounds the value set below, independently of existence. -/
theorem values_bddBelow (v : ℝ → ℝ) (x : ℝ) : BddBelow (values v x) := by
  refine ⟨v x, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  exact hu.2 x

/-- The pointwise infimum is no larger than every actual concave majorant. -/
theorem envelope_le (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) (x : ℝ) :
    envelope v x ≤ U x :=
  csInf_le (values_bddBelow v x) ⟨U, ⟨hU, hvU⟩, rfl⟩

/-- Nonemptiness prevents the totalized empty-infimum artifact. -/
theorem le_envelope (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) (x : ℝ) :
    v x ≤ envelope v x := by
  apply le_csInf (values_nonempty hU hvU x)
  rintro y ⟨u, hu, rfl⟩
  exact hu.2 x

/-- Explicit finite lower and upper bounds at every point. -/
theorem envelope_mem_Icc (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) (x : ℝ) :
    envelope v x ∈ Icc (v x) (U x) :=
  ⟨le_envelope hU hvU x, envelope_le hU hvU x⟩

/-- Contact of one upper majorant with the obstacle forces contact of the
least majorant at the same point. -/
theorem envelope_eq_at_of_upper_eq (hU : ConcaveOn ℝ univ U)
    (hvU : ∀ x, v x ≤ U x) {x : ℝ} (hEq : U x = v x) :
    envelope v x = v x :=
  le_antisymm ((envelope_le hU hvU x).trans_eq hEq) (le_envelope hU hvU x)

/-- In particular, an explicit upper construction agreeing with the obstacle
on a tail establishes that exact tail for the actual least majorant. -/
theorem envelope_eqOn_of_upper_eqOn (hU : ConcaveOn ℝ univ U)
    (hvU : ∀ x, v x ≤ U x) {s : Set ℝ} (hEq : EqOn U v s) :
    EqOn (envelope v) v s :=
  fun _ hx => envelope_eq_at_of_upper_eq hU hvU (hEq hx)

/-- Upper bounds are transported without an independent envelope-growth
hypothesis. Lower bounds come directly from the obstacle. -/
theorem envelope_bounds_on (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    {s : Set ℝ} {lo hi : ℝ} (hlo : ∀ x ∈ s, lo ≤ v x)
    (hhi : ∀ x ∈ s, U x ≤ hi) : ∀ x ∈ s, envelope v x ∈ Icc lo hi :=
  fun x hx => ⟨(hlo x hx).trans (le_envelope hU hvU x),
    (envelope_le hU hvU x).trans (hhi x hx)⟩

/-- Infima preserve concavity here because every endpoint value of the
infimum lies below the same candidate majorant. -/
theorem envelope_concave (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    ConcaveOn ℝ univ (envelope v) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change a * envelope v x + b * envelope v y ≤ envelope v (a*x+b*y)
  apply le_csInf (values_nonempty hU hvU (a*x+b*y))
  rintro z ⟨u, hu, rfl⟩
  have hleft := mul_le_mul_of_nonneg_left (envelope_le hu.1 hu.2 x) ha
  have hright := mul_le_mul_of_nonneg_left (envelope_le hu.1 hu.2 y) hb
  exact (add_le_add hleft hright).trans (hu.1.2 (mem_univ x) (mem_univ y) ha hb hab)

/-- The constructed infimum itself belongs to the original admissible family. -/
theorem envelope_mem (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    envelope v ∈ Majorants v :=
  ⟨envelope_concave hU hvU, le_envelope hU hvU⟩

/-- Leastness is with respect to the actual pointwise function order. -/
theorem envelope_isLeast (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    IsLeast (Majorants v) (envelope v) := by
  refine ⟨envelope_mem hU hvU, ?_⟩
  intro u hu x
  exact envelope_le hu.1 hu.2 x

/-- Any other least finite concave majorant is the constructed infimum. -/
theorem envelope_eq_of_isLeast {W : ℝ → ℝ} (hW : IsLeast (Majorants v) W) :
    envelope v = W := by
  exact (envelope_isLeast hW.1.1 hW.1.2).unique hW

/-- A concave obstacle already is its own least concave majorant. -/
theorem envelope_eq_self (hv : ConcaveOn ℝ univ v) : envelope v = v := by
  funext x
  exact le_antisymm (envelope_le hv (fun _ => le_rfl) x)
    (le_envelope hv (fun _ => le_rfl) x)

/-- Raising the obstacle raises the envelope whenever the larger obstacle
has one finite concave upper bound. -/
theorem envelope_mono {w : ℝ → ℝ} (hU : ConcaveOn ℝ univ U)
    (hwU : ∀ x, w x ≤ U x) (hvw : ∀ x, v x ≤ w x) :
    envelope v ≤ envelope w := by
  intro x
  exact envelope_le (envelope_concave hU hwU)
    (fun y => (hvw y).trans (le_envelope hU hwU y)) x

/-- Finite concavity on the open real line gives local Lipschitz regularity. -/
theorem envelope_locallyLipschitz (hU : ConcaveOn ℝ univ U)
    (hvU : ∀ x, v x ≤ U x) : LocallyLipschitz (envelope v) := by
  simpa only [locallyLipschitzOn_univ] using
    (envelope_concave hU hvU).locallyLipschitzOn isOpen_univ

/-- No continuity of the obstacle is needed for continuity of its finite
concave envelope. -/
theorem envelope_continuous (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    Continuous (envelope v) :=
  continuousOn_univ.mp ((envelope_concave hU hvU).continuousOn isOpen_univ)

/-- With a continuous obstacle, strict noncontact is an actual open set. -/
theorem isOpen_noncontact (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    (hv : Continuous v) : IsOpen {x | v x < envelope v x} :=
  isOpen_lt hv (envelope_continuous hU hvU)

theorem isClosed_contact (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    (hv : Continuous v) : IsClosed {x | envelope v x = v x} :=
  isClosed_eq (envelope_continuous hU hvU) hv

end ItoPort.LeastConcaveMajorant
