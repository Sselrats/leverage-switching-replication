import ItoPort.LeastConcaveMajorant
import ItoPort.ConcaveMajorantContact
import ItoPort.CanonicalScaleShape
import ItoPort.CanonicalMajorantExistence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contact propagation and single-interval geometry of a least concave majorant

The geometric hypotheses concern the obstacle's curvature and its one-sided
corner derivatives. The noncontact interval is a conclusion. On either
concave tail, a contact allows the obstacle to be pasted to the majorant;
leastness then forces contact on the whole corresponding ray. This avoids
assuming a prior enumeration or shape of noncontact components.
-/

noncomputable section
namespace ItoPort.CanonicalContactGeometry
open Set Filter
open scoped Topology

/-- Subtracting the endpoint tangent makes a concave left tail increasing. -/
theorem monotoneOn_sub_tangent_left {f : ℝ → ℝ} {z d : ℝ}
    (hf : ConcaveOn ℝ (Iic z) f) (hd : HasDerivAt f d z) :
    MonotoneOn (fun x => f x - d * x) (Iic z) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hxy with hxy | rfl
  · have hs : d ≤ slope f x y := by
      rcases lt_or_eq_of_le (show y ≤ z from hy) with hyz | rfl
      · have hd' := hf.le_slope_of_hasDerivAt hy (show z ∈ Iic z by simp) hyz hd
        have hm := hf.slope_anti_adjacent hx (show z ∈ Iic z by simp) hxy hyz
        exact hd'.trans (by simpa only [slope_def_field] using hm)
      · exact hf.le_slope_of_hasDerivAt hx (by simp) hxy hd
    rw [slope_def_field] at hs
    have hh := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
    nlinarith
  · exact le_rfl

/-- Subtracting the endpoint tangent makes a concave right tail decreasing. -/
theorem antitoneOn_sub_tangent_right {f : ℝ → ℝ} {z d : ℝ}
    (hf : ConcaveOn ℝ (Ici z) f) (hd : HasDerivAt f d z) :
    AntitoneOn (fun x => f x - d * x) (Ici z) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hxy with hxy | rfl
  · have hs : slope f x y ≤ d := by
      rcases lt_or_eq_of_le (show z ≤ x from hx) with hzx | rfl
      · have hd' := hf.slope_le_of_hasDerivAt (show z ∈ Ici z by simp) hx hzx hd
        have hm := hf.slope_anti_adjacent (show z ∈ Ici z by simp) hy hzx hxy
        exact (show slope f x y ≤ slope f z x by simpa only [slope_def_field] using hm).trans hd'
      · exact hf.slope_le_of_hasDerivAt (by simp) hy hxy hd
    rw [slope_def_field] at hs
    have hh := (div_le_iff₀ (sub_pos.mpr hxy)).mp hs
    nlinarith
  · exact le_rfl

private theorem linear_convex {s : Set ℝ} (hs : Convex ℝ s) (d : ℝ) :
    ConvexOn ℝ s (fun x => d * x) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (0 : ℝ)]

private theorem linear_concave {s : Set ℝ} (hs : Convex ℝ s) (d : ℝ) :
    ConcaveOn ℝ s (fun x => d * x) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (0 : ℝ)]

/-- Concave pieces with the same value and derivative paste concavely.
Only endpoint differentiability is required. -/
theorem concave_paste_of_common_tangent {f g : ℝ → ℝ} {z d : ℝ}
    (hf : ConcaveOn ℝ (Iic z) f) (hg : ConcaveOn ℝ (Ici z) g)
    (hfd : HasDerivAt f d z) (hgd : HasDerivAt g d z) (heq : f z = g z) :
    ConcaveOn ℝ univ ((Iic z).piecewise f g) := by
  have hf' := hf.sub (linear_convex (convex_Iic z) d)
  have hg' := hg.sub (linear_convex (convex_Ici z) d)
  have hp := concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici hf' hg'
    (monotoneOn_sub_tangent_left hf hfd) (antitoneOn_sub_tangent_right hg hgd)
    (by change f z - d*z = g z - d*z; rw [heq])
  have hh := hp.add (linear_concave convex_univ d)
  apply hh.congr
  intro y hy
  by_cases hyz : y ≤ z
  · simp [Set.piecewise, hyz]
  · simp [Set.piecewise, hyz]

/-- A smooth contact in a concave left tail propagates to the entire left
ray by pasting and the defining leastness of the actual envelope. -/
theorem contact_propagates_left {v U : ℝ → ℝ} {z d : ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    (hv : ConcaveOn ℝ (Iic z) v) (hd : HasDerivAt v d z)
    (hz : LeastConcaveMajorant.envelope v z = v z) :
    EqOn (LeastConcaveMajorant.envelope v) v (Iic z) := by
  let C := LeastConcaveMajorant.envelope v
  have hc := LeastConcaveMajorant.envelope_concave hU hvU
  have hdom := LeastConcaveMajorant.le_envelope hU hvU
  have hCd := ConcaveMajorantContact.smooth_fit hc hdom hz hd
  have hp := concave_paste_of_common_tangent hv
    (hc.subset (subset_univ _) (convex_Ici z)) hd hCd hz.symm
  have hmaj : ∀ x, v x ≤ (Iic z).piecewise v C x := by
    intro x
    by_cases hx : x ≤ z
    · simp [Set.piecewise, hx]
    · simpa only [Set.piecewise, mem_Iic, ite_eq_right hx] using hdom x
  intro x hx
  have hh := LeastConcaveMajorant.envelope_le hp hmaj x
  have hh' : C x ≤ v x := by
    simpa only [Set.piecewise, mem_Iic, ite_eq_left (show x ≤ z from hx)] using hh
  exact le_antisymm hh' (hdom x)

/-- The symmetric contact propagation along a concave right tail. -/
theorem contact_propagates_right {v U : ℝ → ℝ} {z d : ℝ}
    (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    (hv : ConcaveOn ℝ (Ici z) v) (hd : HasDerivAt v d z)
    (hz : LeastConcaveMajorant.envelope v z = v z) :
    EqOn (LeastConcaveMajorant.envelope v) v (Ici z) := by
  let C := LeastConcaveMajorant.envelope v
  have hc := LeastConcaveMajorant.envelope_concave hU hvU
  have hdom := LeastConcaveMajorant.le_envelope hU hvU
  have hCd := ConcaveMajorantContact.smooth_fit hc hdom hz hd
  have hp := concave_paste_of_common_tangent
    (hc.subset (subset_univ _) (convex_Iic z)) hv hCd hd hz
  have hmaj : ∀ x, v x ≤ (Iic z).piecewise C v x := by
    intro x
    by_cases hx : x ≤ z
    · simpa only [Set.piecewise, mem_Iic, ite_eq_left hx] using hdom x
    · simp [Set.piecewise, hx]
  intro x hx
  rcases lt_or_eq_of_le (show z ≤ x from hx) with hzx | rfl
  · have hh := LeastConcaveMajorant.envelope_le hp hmaj x
    have hh' : C x ≤ v x := by
      simpa only [Set.piecewise, mem_Iic, ite_eq_right (not_le_of_gt hzx)] using hh
    exact le_antisymm hh' (hdom x)
  · exact hz


/-- A concave majorant cannot touch a differentiable obstacle at the left
endpoint of a nontrivial strictly convex piece. -/
theorem noncontact_of_strictConvex_right {v C : ℝ → ℝ} {s : Set ℝ} {x y d : ℝ}
    (hC : ConcaveOn ℝ univ C) (hdom : ∀ z, v z ≤ C z)
    (hv : StrictConvexOn ℝ s v) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hd : HasDerivAt v d x) : v x < C x := by
  by_contra hn
  have he : C x = v x := le_antisymm (le_of_not_gt hn) (hdom x)
  have hCd := ConcaveMajorantContact.smooth_fit hC hdom he hd
  have hstrict := hv.lt_slope_of_hasDerivAt hx hy hxy hd
  have hle := hC.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) hxy hCd
  have hs : slope v x y ≤ slope C x y := by
    simp only [slope_def_field, he]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hdom y) _) (sub_pos.mpr hxy).le
  exact (not_lt_of_ge (hs.trans hle)) hstrict

/-- The symmetric endpoint exclusion includes the right end of a convex
piece, even when its second derivative vanishes at that endpoint. -/
theorem noncontact_of_strictConvex_left {v C : ℝ → ℝ} {s : Set ℝ} {x y d : ℝ}
    (hC : ConcaveOn ℝ univ C) (hdom : ∀ z, v z ≤ C z)
    (hv : StrictConvexOn ℝ s v) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hd : HasDerivAt v d y) : v y < C y := by
  by_contra hn
  have he : C y = v y := le_antisymm (le_of_not_gt hn) (hdom y)
  have hCd := ConcaveMajorantContact.smooth_fit hC hdom he hd
  have hstrict := hv.slope_lt_of_hasDerivAt hx hy hxy hd
  have hle := hC.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) hxy hCd
  have hs : slope C x y ≤ slope v x y := by
    simp only [slope_def_field, he]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hdom x) _) (sub_pos.mpr hxy).le
  exact (not_lt_of_ge (hle.trans hs)) hstrict

/-- At a concave-majorant contact, the obstacle's right slope cannot exceed
its left slope. This rules out an actual strict upward corner. -/
theorem contact_corner_slope_le {v C : ℝ → ℝ} {z dl dr : ℝ}
    (hC : ConcaveOn ℝ univ C) (hdom : ∀ y, v y ≤ C y) (he : C z = v z)
    (hdl : HasDerivWithinAt v dl (Iic z) z)
    (hdr : HasDerivWithinAt v dr (Ici z) z) : dr ≤ dl := by
  have hl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hdl.mono (show Iio z ⊆ Iic z from fun y hy => by
      simpa only [mem_Iic] using (show y < z from hy).le))
  have hr := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hdr.mono (show Ioi z ⊆ Ici z from fun y hy => by
      simpa only [mem_Ici] using (show z < y from hy).le))
  have hl' := hl.comp (tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ)
    ((𝓝[<] z) ×ˢ (𝓝[>] z)) (𝓝[<] z))
  have hr' := hr.comp (tendsto_snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ)
    ((𝓝[<] z) ×ˢ (𝓝[>] z)) (𝓝[>] z))
  apply le_of_tendsto_of_tendsto hr' hl'
  have hlmem : ∀ᶠ y in 𝓝[<] z, y ∈ Iio z := self_mem_nhdsWithin
  have hrmem : ∀ᶠ y in 𝓝[>] z, y ∈ Ioi z := self_mem_nhdsWithin
  filter_upwards [Filter.Eventually.prod_mk hlmem hrmem] with p hp
  have hleft : p.1 < z := hp.1
  have hright : z < p.2 := hp.2
  calc
    slope v z p.2 ≤ slope C z p.2 := by
      simp only [slope_def_field, he]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hdom p.2) _) (sub_pos.mpr hright).le
    _ ≤ slope C p.1 z := by
      simpa only [slope_def_field] using
        hC.slope_anti_adjacent (mem_univ p.1) (mem_univ p.2) hleft hright
    _ ≤ slope v p.1 z := by
      simp only [slope_def_field, he]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hdom p.1) _) (sub_pos.mpr hleft).le
    _ = slope v z p.1 := slope_comm _ _ _

/-- The actual curvature-and-corner shape; no contact or interval statement
is among these hypotheses. Singleton central pieces are allowed. -/
structure Shape (v : ℝ → ℝ) (L t R : ℝ) : Prop where
  continuous : Continuous v
  left_le_tie : L ≤ t
  tie_le_right : t ≤ R
  left_lt_right : L < R
  differentiable : ∀ x, x ≠ t → DifferentiableAt ℝ v x
  left_concave : ConcaveOn ℝ (Iic L) v
  right_concave : ConcaveOn ℝ (Ici R) v
  left_convex : StrictConvexOn ℝ (Icc L t) v
  right_convex : StrictConvexOn ℝ (Icc t R) v
  corner : ∃ dl dr : ℝ, dl < dr ∧ HasDerivWithinAt v dl (Iic t) t ∧
    HasDerivWithinAt v dr (Ici t) t

/-- The entire closed middle region, including both crossing endpoints,
lies strictly below every finite concave majorant. -/
theorem Shape.core_noncontact {v C : ℝ → ℝ} {L t R : ℝ}
    (hv : Shape v L t R) (hC : ConcaveOn ℝ univ C) (hdom : ∀ y, v y ≤ C y) :
    ∀ x ∈ Icc L R, v x < C x := by
  intro x hx
  rcases lt_trichotomy x t with hxt | hxt | htx
  · exact noncontact_of_strictConvex_right hC hdom hv.left_convex
      ⟨hx.1, hxt.le⟩ ⟨hv.left_le_tie, le_rfl⟩ hxt
      (hv.differentiable x hxt.ne).hasDerivAt
  · subst x
    obtain ⟨dl, dr, hgap, hdl, hdr⟩ := hv.corner
    by_contra hn
    have he : C t = v t := le_antisymm (le_of_not_gt hn) (hdom t)
    exact (not_lt_of_ge (contact_corner_slope_le hC hdom he hdl hdr)) hgap
  · exact noncontact_of_strictConvex_left hC hdom hv.right_convex
      ⟨le_rfl, hv.tie_le_right⟩ ⟨htx.le, hx.2⟩ htx
      (hv.differentiable x htx.ne').hasDerivAt

/-- Tail contact propagation excludes every gap between two noncontact
points. In particular no extra entrance component is possible. -/
theorem Shape.noncontact_ordConnected {v U : ℝ → ℝ} {L t R : ℝ}
    (hv : Shape v L t R) (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x) :
    OrdConnected {x | v x < LeastConcaveMajorant.envelope v x} := by
  have hc := LeastConcaveMajorant.envelope_concave hU hvU
  have hdom := LeastConcaveMajorant.le_envelope hU hvU
  have hcore := hv.core_noncontact hc hdom
  constructor
  intro x hx y hy z hz
  by_contra hn
  have he : LeastConcaveMajorant.envelope v z = v z :=
    le_antisymm (le_of_not_gt hn) (hdom z)
  by_cases hzL : z < L
  · have htail : ConcaveOn ℝ (Iic z) v :=
      hv.left_concave.subset (fun w hw => (show w ≤ z from hw).trans hzL.le) (convex_Iic z)
    have hd := (hv.differentiable z (hzL.trans_le hv.left_le_tie).ne).hasDerivAt
    have hh := contact_propagates_left hU hvU htail hd he hz.1
    exact (ne_of_lt hx) hh.symm
  · have hzR : R < z := by
      by_contra hh
      exact (not_lt_of_ge he.le) (hcore z ⟨le_of_not_gt hzL, le_of_not_gt hh⟩)
    have htail : ConcaveOn ℝ (Ici z) v :=
      hv.right_concave.subset (fun w hw => hzR.le.trans (show z ≤ w from hw)) (convex_Ici z)
    have hd := (hv.differentiable z (hv.tie_le_right.trans_lt hzR).ne').hasDerivAt
    have hh := contact_propagates_right hU hvU htail hd he hz.2
    exact (ne_of_lt hy) hh.symm

private theorem lt_sSup_of_open {s : Set ℝ} (ho : IsOpen s) (hb : BddAbove s)
    {x : ℝ} (hx : x ∈ s) : x < sSup s := by
  obtain ⟨l, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have hm : (x + r) / 2 ∈ s := hsub ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  exact (show x < (x + r) / 2 by linarith [hr.2]).trans_le (le_csSup hb hm)

private theorem sInf_lt_of_open {s : Set ℝ} (ho : IsOpen s) (hb : BddBelow s)
    {x : ℝ} (hx : x ∈ s) : sInf s < x := by
  obtain ⟨l, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have hm : (l + x) / 2 ∈ s := hsub ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  exact (csInf_le hb hm).trans_lt (show (l + x) / 2 < x by linarith [hr.1])

/-- A nonempty bounded-above open connected set is either one bounded open
interval or one left-unbounded interval, with both prescribed core points
strictly inside. -/
theorem open_interval_of_core {s : Set ℝ} {L R : ℝ}
    (ho : IsOpen s) (hc : OrdConnected s) (hb : BddAbove s)
    (hL : L ∈ s) (hR : R ∈ s) :
    ∃ b : ℝ, R < b ∧ (s = Iio b ∨ ∃ a : ℝ, a < L ∧ s = Ioo a b) := by
  have hp : IsPreconnected s := isPreconnected_iff_ordConnected.mpr hc
  have hne : s.Nonempty := ⟨L, hL⟩
  refine ⟨sSup s, lt_sSup_of_open ho hb hR, ?_⟩
  by_cases hbelow : BddBelow s
  · right
    refine ⟨sInf s, sInf_lt_of_open ho hbelow hL, ?_⟩
    apply Subset.antisymm
    · intro x hx
      exact ⟨sInf_lt_of_open ho hbelow hx, lt_sSup_of_open ho hb hx⟩
    · exact (show IsConnected s from ⟨hne, hp⟩).Ioo_csInf_csSup_subset hbelow hb
  · left
    apply Subset.antisymm
    · intro x hx
      exact lt_sSup_of_open ho hb hx
    · exact hp.Iio_csSup_subset hbelow hb

/-- The actual least majorant has exactly one noncontact interval. A missing
finite left endpoint is explicitly retained as `Iio b`, corresponding to the
physical entrance endpoint zero after the scale change. -/
theorem exists_noncontact_interval {v U : ℝ → ℝ} {L t R : ℝ}
    (hv : Shape v L t R) (hU : ConcaveOn ℝ univ U) (hvU : ∀ x, v x ≤ U x)
    (hright : ∃ Y : ℝ, ∀ y, Y ≤ y → LeastConcaveMajorant.envelope v y = v y) :
    ∃ b : ℝ, R < b ∧
      ({x | v x < LeastConcaveMajorant.envelope v x} = Iio b ∨
        ∃ a : ℝ, a < L ∧ {x | v x < LeastConcaveMajorant.envelope v x} = Ioo a b) := by
  have hc := LeastConcaveMajorant.envelope_concave hU hvU
  have hdom := LeastConcaveMajorant.le_envelope hU hvU
  have hcore := hv.core_noncontact hc hdom
  have hb : BddAbove {x | v x < LeastConcaveMajorant.envelope v x} := by
    obtain ⟨Y, hY⟩ := hright
    refine ⟨Y, ?_⟩
    intro y hy
    by_contra hnot
    have he := hY y (le_of_lt (lt_of_not_ge hnot))
    exact (not_lt_of_ge he.le) hy
  exact open_interval_of_core (LeastConcaveMajorant.isOpen_noncontact hU hvU hv.continuous)
    (hv.noncontact_ordConnected hU hvU) hb
    (hcore L ⟨le_rfl, hv.left_lt_right.le⟩) (hcore R ⟨hv.left_lt_right.le, le_rfl⟩)

/-- The interval theorem is invariant under any proved identification with
the least majorant. This adapter does not assume contact geometry. -/
theorem exists_noncontact_interval_of_isLeast {v C : ℝ → ℝ} {L t R : ℝ}
    (hv : Shape v L t R) (hC : IsLeast (LeastConcaveMajorant.Majorants v) C)
    (hright : ∃ Y : ℝ, ∀ y, Y ≤ y → C y = v y) :
    ∃ b : ℝ, R < b ∧ ({x | v x < C x} = Iio b ∨
      ∃ a : ℝ, a < L ∧ {x | v x < C x} = Ioo a b) := by
  have he := LeastConcaveMajorant.envelope_eq_of_isLeast hC
  simpa only [he] using exists_noncontact_interval hv hC.1.1 hC.1.2 (by simpa only [he] using hright)

/-- The independently proved actual scale-shape data has exactly the
obstacle-only content required by the generic geometry. -/
theorem shape_of_scaleShape {v : ℝ → ℝ} {L t R : ℝ}
    (h : CanonicalScaleShape.ScaleShape v L t R) : Shape v L t R :=
  ⟨h.continuous, h.left_le_tie, h.tie_le_right, h.left_lt_right, h.differentiable,
    h.left_concave, h.right_concave, h.left_convex, h.right_convex, h.corner⟩

/-- Transport the exact scale interval by the actual CIR order isomorphism.
The left-unbounded scale interval becomes the allowed state endpoint zero.
Affinity is proved on the actual noncontact set, not assumed. -/
theorem exists_state_noncontact_interval {F : ℝ} (hF : 1 < F)
    {v C : ℝ → ℝ} {xL tie xR : ℝ} (hxL : 0 < xL) (hxR : 0 < xR)
    (hv : Shape v (Switching.ContactArea.E F xL) tie (Switching.ContactArea.E F xR))
    (hC : IsLeast (LeastConcaveMajorant.Majorants v) C)
    (hright : ∃ Y : ℝ, ∀ y, Y ≤ y → C y = v y) :
    ∃ gamma beta m c : ℝ,
      0 ≤ gamma ∧ gamma < xL ∧ xR < beta ∧ gamma < beta ∧
      (∀ x, 0 < x → (v (Switching.ContactArea.E F x) < C (Switching.ContactArea.E F x) ↔
        gamma < x ∧ x < beta)) ∧
      (∀ x, 0 < x → gamma < x → x < beta →
        C (Switching.ContactArea.E F x) = m * Switching.ContactArea.E F x + c) := by
  obtain ⟨b, hb, hN⟩ := exists_noncontact_interval_of_isLeast hv hC hright
  have henvelope := LeastConcaveMajorant.envelope_eq_of_isLeast hC
  have hord : OrdConnected {x | v x < C x} := by
    simpa only [henvelope] using hv.noncontact_ordConnected hC.1.1 hC.1.2
  obtain ⟨m, c, haff⟩ := ConcaveMajorantContact.affine_on_preconnected hv.continuous
    hC.1.1 hC.1.2 (fun q hq hd => hC.2 ⟨hq, hd⟩)
    (isPreconnected_iff_ordConnected.mpr hord) Subset.rfl
  have hβ : xR < CIRScaleCoordinate.inverse hF b := by
    simpa only [CIRScaleCoordinate.inverse_E hF hxR] using
      CIRScaleCoordinate.inverse_strictMono hF hb
  have hbx (x : ℝ) (hx : 0 < x) :
      Switching.ContactArea.E F x < b ↔ x < CIRScaleCoordinate.inverse hF b := by
    rw [← (CIRScaleCoordinate.inverse_strictMono hF).lt_iff_lt,
      CIRScaleCoordinate.inverse_E hF hx]
  rcases hN with hN | ⟨a, ha, hN⟩
  · have hnon (x : ℝ) (hx : 0 < x) :
        v (Switching.ContactArea.E F x) < C (Switching.ContactArea.E F x) ↔
          0 < x ∧ x < CIRScaleCoordinate.inverse hF b := by
      change Switching.ContactArea.E F x ∈ {y | v y < C y} ↔ _
      rw [hN, mem_Iio, hbx x hx]
      simp only [hx, true_and]
    refine ⟨0, CIRScaleCoordinate.inverse hF b, m, c, le_rfl, hxL, hβ,
      CIRScaleCoordinate.inverse_pos hF b, hnon, ?_⟩
    intro x hx hgamma hbeta
    exact haff _ ((hnon x hx).mpr ⟨hgamma, hbeta⟩)
  · have hα : CIRScaleCoordinate.inverse hF a < xL := by
      simpa only [CIRScaleCoordinate.inverse_E hF hxL] using
        CIRScaleCoordinate.inverse_strictMono hF ha
    have hab : a < b := ha.trans (hv.left_lt_right.trans hb)
    have hax (x : ℝ) (hx : 0 < x) :
        a < Switching.ContactArea.E F x ↔ CIRScaleCoordinate.inverse hF a < x := by
      rw [← (CIRScaleCoordinate.inverse_strictMono hF).lt_iff_lt,
        CIRScaleCoordinate.inverse_E hF hx]
    have hnon (x : ℝ) (hx : 0 < x) :
        v (Switching.ContactArea.E F x) < C (Switching.ContactArea.E F x) ↔
          CIRScaleCoordinate.inverse hF a < x ∧ x < CIRScaleCoordinate.inverse hF b := by
      change Switching.ContactArea.E F x ∈ {y | v y < C y} ↔ _
      rw [hN, mem_Ioo, hax x hx, hbx x hx]
    refine ⟨CIRScaleCoordinate.inverse hF a, CIRScaleCoordinate.inverse hF b, m, c,
      (CIRScaleCoordinate.inverse_pos hF a).le, hα, hβ,
      CIRScaleCoordinate.inverse_strictMono hF hab, hnon, ?_⟩
    intro x hx hgamma hbeta
    exact haff _ ((hnon x hx).mpr ⟨hgamma, hbeta⟩)

open Switching

/-- The actual canonical CIR obstacle has one state-space noncontact interval.
All curvature, finite-majorant, and tail-contact facts are derived from the
original parameter hypotheses. The tie point is any actual obstacle tie
supplied by the already proved `Geometry` construction. -/
theorem exists_canonical_interval_of_geometry {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) :
    ∃ gamma beta m c : ℝ,
      0 ≤ gamma ∧ gamma < min z (PairArea.peak eta i j) ∧
      max z (PairArea.peak eta r i) < beta ∧ gamma < beta ∧
      (∀ x, 0 < x →
        (CanonicalObstacleShape.transformed F eta cost r i j x <
          CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) ↔
          gamma < x ∧ x < beta)) ∧
      (∀ x, 0 < x → gamma < x → x < beta →
        CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) =
          m * ContactArea.E F x + c) := by
  have hS := hG.shape hF hc hr hri hij hactive
  have hv := shape_of_scaleShape
    (CanonicalScaleShape.geometry_scaleShape hF hc hr hri hij hactive hG)
  obtain ⟨gamma, beta, m, c, hgamma, hleft, hright, hgb, hnon, haff⟩ :=
    exists_state_noncontact_interval hF hS.left_end_pos
      (hS.left_end_pos.trans hS.middle_nontrivial) hv
      (CanonicalMajorantExistence.majorant_isLeast hF hc hr hri hij hactive hD)
      (CanonicalMajorantExistence.majorant_right_contact hF hc hr hri hij hactive hD)
  refine ⟨gamma, beta, m, c, hgamma, hleft, hright, hgb, ?_, haff⟩
  intro x hx
  simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx] using hnon x hx

/-- Lemma 5.1's single-interval geometry for the actual CIR construction,
including the possible entrance endpoint `gamma = 0`. Neither the obstacle
shape, a majorant candidate, nor any interval conclusion is an input. -/
theorem exists_canonical_interval {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ z : ℝ, CanonicalObstacleShape.Geometry F eta cost r i j z ∧
      ∃ gamma beta m c : ℝ,
        0 ≤ gamma ∧ gamma < min z (PairArea.peak eta i j) ∧
        max z (PairArea.peak eta r i) < beta ∧ gamma < beta ∧
        (∀ x, 0 < x →
          (CanonicalObstacleShape.transformed F eta cost r i j x <
            CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) ↔
            gamma < x ∧ x < beta)) ∧
        (∀ x, 0 < x → gamma < x → x < beta →
          CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F x) =
            m * ContactArea.E F x + c) := by
  obtain ⟨z, hG⟩ := CanonicalObstacleShape.exists_geometry
    (i := i) hF hc hr (hri.trans hij) hactive
  exact ⟨z, hG, exists_canonical_interval_of_geometry hF hc hr hri hij hactive hD hG⟩

end ItoPort.CanonicalContactGeometry
