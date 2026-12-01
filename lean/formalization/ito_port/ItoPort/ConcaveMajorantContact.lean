import ItoPort.LeastConcaveMajorant
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Contact geometry of a least concave majorant

The replacement used below is the minimum of the majorant and its secant
line. It is concave, agrees with the original function outside the secant
interval, and remains above the obstacle on sufficiently short noncontact
intervals. Leastness therefore forces local affineness. No affineness or
smooth-fit conclusion is included in the minimality hypotheses.
-/

noncomputable section
namespace ItoPort.ConcaveMajorantContact

open Set Filter
open scoped Topology

/-- The affine secant through the two displayed values. -/
def chord (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  f a + ((f b - f a) / (b - a)) * (x - a)

/-- The secant extension itself is concave on the entire real line. -/
theorem chord_concave (f : ℝ → ℝ) (a b : ℝ) :
    ConcaveOn ℝ univ (chord f a b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t _ _ hst
  simp only [chord, smul_eq_mul]
  apply le_of_eq
  linear_combination (f a - ((f b - f a) / (b - a)) * a) * hst

private theorem chord_combination (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    chord f a b x = ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b := by
  unfold chord
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

/-- On its interval a secant lies below a concave function. -/
theorem chord_le (f : ℝ → ℝ) (hf : ConcaveOn ℝ univ f)
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) : chord f a b x ≤ f x := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hs : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have ht : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hst : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
  have harg : ((b - x) / (b - a)) * a + ((x - a) / (b - a)) * b = x := by
    field_simp
    ring
  have hh := hf.2 (mem_univ a) (mem_univ b) hs ht hst
  simpa only [smul_eq_mul, harg, chord_combination f hab x] using hh

/-- A concave function lies below the secant extension outside its interval. -/
theorem le_chord_of_not_mem (f : ℝ → ℝ) (hf : ConcaveOn ℝ univ f)
    {a b x : ℝ} (hab : a < b) (hx : x ∉ Icc a b) : f x ≤ chord f a b x := by
  have hm : ((f b - f a) / (b - a)) * (b - a) = f b - f a :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))
  rcases lt_or_gt_of_ne (show x ≠ a by intro h; subst x; exact hx ⟨le_rfl, hab.le⟩) with hxa | hax
  · have hh := hf.slope_anti_adjacent (mem_univ x) (mem_univ b) hxa hab
    have he := (le_div_iff₀ (sub_pos.mpr hxa)).mp hh
    unfold chord
    nlinarith
  · have hbx : b < x := lt_of_not_ge (fun hxb => hx ⟨hax.le, hxb⟩)
    have hh := hf.slope_anti_adjacent (mem_univ a) (mem_univ x) hab hbx
    have he := (div_le_iff₀ (sub_pos.mpr hbx)).mp hh
    unfold chord
    nlinarith

/-- A common lower bound for both endpoints bounds the whole secant segment. -/
theorem le_chord_of_le_endpoints (f : ℝ → ℝ) {a b x r : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (ha : r ≤ f a) (hb : r ≤ f b) :
    r ≤ chord f a b x := by
  rw [chord_combination f hab]
  have hd := (sub_pos.mpr hab).le
  have hs : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hd
  have ht : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hd
  have he : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  calc
    r = ((b - x) / (b - a)) * r + ((x - a) / (b - a)) * r := by
      rw [← add_mul, he, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hs)
      (mul_le_mul_of_nonneg_left hb ht)

/-- Genuine leastness forces equality with any secant that majorizes the
obstacle. The competing function is explicitly the concave minimum. -/
theorem eq_chord_of_obstacle_le {v f : ℝ → ℝ}
    (hf : ConcaveOn ℝ univ f) (hvf : ∀ x, v x ≤ f x)
    (hleast : ∀ q : ℝ → ℝ, ConcaveOn ℝ univ q → (∀ x, v x ≤ q x) → ∀ x, f x ≤ q x)
    {a b : ℝ} (hab : a < b) (hvc : ∀ x, v x ≤ chord f a b x) :
    EqOn f (chord f a b) (Icc a b) := by
  have hh := hleast (fun x => min (f x) (chord f a b x))
    (hf.inf (chord_concave f a b)) (fun x => le_min (hvf x) (hvc x))
  intro x hx
  exact le_antisymm ((hh x).trans (min_le_right _ _)) (chord_le f hf hab hx)

/-- Every strict noncontact point has an affine neighborhood. Continuity
selects the short replacement interval; the desired straight line is not an
input. -/
theorem locally_affine_of_noncontact {v f : ℝ → ℝ}
    (hv : Continuous v) (hf : ConcaveOn ℝ univ f) (hvf : ∀ x, v x ≤ f x)
    (hleast : ∀ q : ℝ → ℝ, ConcaveOn ℝ univ q → (∀ x, v x ≤ q x) → ∀ x, f x ≤ q x)
    {x : ℝ} (hx : v x < f x) :
    ∃ m c : ℝ, f =ᶠ[𝓝 x] fun y => m * y + c := by
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  let r := (v x + f x) / 2
  have hvr : v x < r := by dsimp [r]; linarith
  have hrf : r < f x := by dsimp [r]; linarith
  have hn : {y | v y < r ∧ r < f y} ∈ 𝓝 x :=
    (hv.continuousAt.eventually (gt_mem_nhds hvr)).and
      (hfc.continuousAt.eventually (lt_mem_nhds hrf))
  obtain ⟨A, B, hxAB, hAB⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  let a := (A + x) / 2
  let b := (x + B) / 2
  have hax : a < x := by dsimp [a]; linarith [hxAB.1]
  have hxb : x < b := by dsimp [b]; linarith [hxAB.2]
  have hab := hax.trans hxb
  have hsub : Icc a b ⊆ Ioo A B := by
    intro y hy
    dsimp [a, b] at hy
    constructor <;> linarith [hxAB.1, hxAB.2, hy.1, hy.2]
  have hvc : ∀ y, v y ≤ chord f a b y := by
    intro y
    by_cases hy : y ∈ Icc a b
    · exact (hAB (hsub hy)).1.le.trans (le_chord_of_le_endpoints f hab hy
        (hAB (hsub ⟨le_rfl, hab.le⟩)).2.le (hAB (hsub ⟨hab.le, le_rfl⟩)).2.le)
    · exact (hvf y).trans (le_chord_of_not_mem f hf hab hy)
  have he := eq_chord_of_obstacle_le hf hvf hleast hab hvc
  refine ⟨(f b - f a) / (b - a), f a - ((f b - f a) / (b - a)) * a, ?_⟩
  filter_upwards [Ioo_mem_nhds hax hxb] with y hy
  rw [he ⟨hy.1.le, hy.2.le⟩]
  unfold chord
  ring

/-- A differentiable lower obstacle touching a concave function forces its
left and right derivatives to agree with the obstacle derivative. Leastness
is not required for this local smooth-fit assertion. -/
theorem smooth_fit {v f : ℝ → ℝ} {x d : ℝ}
    (hf : ConcaveOn ℝ univ f) (hvf : ∀ y, v y ≤ f y)
    (hx : f x = v x) (hdv : HasDerivAt v d x) : HasDerivAt f d x := by
  let q : ℝ → ℝ := fun y => -f y
  have hq : ConvexOn ℝ univ q := hf.neg
  have hi : x ∈ interior (univ : Set ℝ) := by simp
  have hL := hq.hasDerivWithinAt_leftDeriv_of_mem_interior hi
  have hR := hq.hasDerivWithinAt_rightDeriv_of_mem_interior hi
  have htL := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hL
  have htR := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hR
  have hv := hasDerivAt_iff_tendsto_slope_left_right.mp hdv.neg
  have hLd : -d ≤ derivWithin q (Iio x) x := by
    apply le_of_tendsto_of_tendsto hv.1 htL
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, Pi.neg_apply, q, hx]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (by linarith [hvf y])
      (inv_nonpos.mpr (sub_neg.mpr hy).le)
  have hRd : derivWithin q (Ioi x) x ≤ -d := by
    apply le_of_tendsto_of_tendsto htR hv.2
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, Pi.neg_apply, q, hx]
    exact div_le_div_of_nonneg_right (by linarith [hvf y]) (sub_pos.mpr hy).le
  have hLR := hq.leftDeriv_le_rightDeriv_of_mem_interior hi
  have heL : derivWithin q (Iio x) x = -d := le_antisymm (hLR.trans hRd) hLd
  have heR : derivWithin q (Ioi x) x = -d := le_antisymm hRd (hLd.trans hLR)
  rw [heL] at htL
  rw [heR] at htR
  have hdq := hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨htL, htR⟩
  simpa only [q, Pi.neg_def, neg_neg] using hdq.neg

/-- Local affine coefficients are constant on every preconnected subset of
strict noncontact. This includes unbounded components and requires no
hypotheses asserting that a component is already a single interval. -/
theorem affine_on_preconnected {v f : ℝ → ℝ}
    (hv : Continuous v) (hf : ConcaveOn ℝ univ f) (hvf : ∀ x, v x ≤ f x)
    (hleast : ∀ q : ℝ → ℝ, ConcaveOn ℝ univ q → (∀ x, v x ≤ q x) → ∀ x, f x ≤ q x)
    {s : Set ℝ} (hs : IsPreconnected s) (hsub : s ⊆ {x | v x < f x}) :
    ∃ m c : ℝ, ∀ y ∈ s, f y = m * y + c := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx⟩ := hne
    let : PreconnectedSpace s := Subtype.preconnectedSpace hs
    let coeff : ℝ → ℝ × ℝ := fun y => (deriv f y, f y - deriv f y * y)
    have hloc : IsLocallyConstant (fun y : s => coeff y) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      obtain ⟨m, c, he⟩ := locally_affine_of_noncontact hv hf hvf hleast (hsub z.property)
      have hlin (y : ℝ) : HasDerivAt (fun t : ℝ => m * t + c) m y := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id y).const_mul m).add_const c
      have hder : deriv f =ᶠ[𝓝 (z : ℝ)] fun _ => m :=
        he.deriv.mono (fun y hy => hy.trans (hlin y).deriv)
      have hcoeff : coeff =ᶠ[𝓝 (z : ℝ)] fun _ => (m, c) := by
        filter_upwards [he, hder] with y hy hdy
        dsimp only [coeff]
        rw [hy, hdy]
        congr 1
        ring
      have hz := hcoeff.eq_of_nhds
      have hcsub := continuous_subtype_val.continuousAt.tendsto.eventually hcoeff
      exact hcsub.mono (fun y hy => hy.trans hz.symm)
    refine ⟨deriv f x, f x - deriv f x * x, ?_⟩
    intro y hy
    have he := hloc.apply_eq_of_preconnectedSpace (⟨y, hy⟩ : s) (⟨x, hx⟩ : s)
    have hd := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    dsimp only [coeff] at hd hc
    rw [hd] at hc
    linarith
  · exact ⟨0, 0, fun y hy => False.elim (hne ⟨y, hy⟩)⟩

/-- Affineness on the actual topological noncontact component. -/
theorem affine_on_connectedComponentIn {v f : ℝ → ℝ}
    (hv : Continuous v) (hf : ConcaveOn ℝ univ f) (hvf : ∀ x, v x ≤ f x)
    (hleast : ∀ q : ℝ → ℝ, ConcaveOn ℝ univ q → (∀ x, v x ≤ q x) → ∀ x, f x ≤ q x)
    (x : ℝ) :
    ∃ m c : ℝ, ∀ y ∈ connectedComponentIn {z | v z < f z} x, f y = m * y + c :=
  affine_on_preconnected hv hf hvf hleast isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)

/-- Application to the actual pointwise-infimum envelope. -/
theorem envelope_affine_on_component {v U : ℝ → ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) (hv : Continuous v) (x : ℝ) :
    ∃ m c : ℝ, ∀ y ∈ connectedComponentIn {z | v z < LeastConcaveMajorant.envelope v z} x,
      LeastConcaveMajorant.envelope v y = m * y + c :=
  affine_on_connectedComponentIn hv (LeastConcaveMajorant.envelope_concave hU hvU)
    (LeastConcaveMajorant.le_envelope hU hvU)
    (fun _ hq hvq => LeastConcaveMajorant.envelope_le hq hvq) x

/-- Smooth fit for the constructed least envelope at every differentiable
obstacle contact, without assuming differentiability of the envelope. -/
theorem envelope_smooth_fit {v U : ℝ → ℝ} {x d : ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ y, v y ≤ U y)
    (hx : LeastConcaveMajorant.envelope v x = v x) (hdv : HasDerivAt v d x) :
    HasDerivAt (LeastConcaveMajorant.envelope v) d x :=
  smooth_fit (LeastConcaveMajorant.envelope_concave hU hvU)
    (LeastConcaveMajorant.le_envelope hU hvU) hx hdv

end ItoPort.ConcaveMajorantContact
