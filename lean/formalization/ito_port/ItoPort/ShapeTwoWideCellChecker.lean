import ItoPort.ShapeTwoPairBoxChecker
import ItoPort.ShapeTwoWideWeightBounds

/-!
# Soundness of finite normalized-state wide-margin cells

Each cell stores only a rational subinterval of the normalized state
coordinate. Its finite inequality uses either the exact active strip or
the proved partial-area enclosure for the actual smoothing weight.
-/

noncomputable section
namespace ItoPort.ShapeTwoWideCellChecker
open Switching Set ShapeTwoPairBoxChecker ShapeTwoWideMarginBounds ShapeTwoWideWeightBounds

/-- The actual analytic pair data form an active band, without importing
any stochastic verification module into the arithmetic checker. -/
theorem actual_band {cost i j : ℝ} (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active 2 cost i j (3/2)) :
    ActivePairHuber.Band 2 (3/2) cost i j (PairPremiumRegularity.value 2 cost i j (3/2))
      (PairPremiumRegularity.lower 2 cost i j (3/2))
      (PairPremiumRegularity.upper 2 cost i j (3/2)) := by
  obtain ⟨hu,hup,hpw,hru,hrw,harea⟩ := PairPremiumRegularity.roots_spec
    (by norm_num : (1:ℝ)<2) hc hi hij ha
  exact ⟨by norm_num, by norm_num, hc, hij, by linarith, hu, hup, hpw, hru, hrw, harea⟩

structure Cell where
  lo : ℝ
  hi : ℝ

def stateBox (d : Data) (s : Cell) : ℝ × ℝ :=
  ((1-s.lo)*d.lowerLo+s.lo*d.upperLo, (1-s.hi)*d.lowerHi+s.hi*d.upperHi)

def errorBound (N : ℕ) (i j cL : ℝ) (d : Data) (s : Cell) : ℝ :=
  (stateBox d s).2 / (4*cL) * (slopeBound N (3/2) i j d.gainBox (stateBox d s))^2

structure Cell.Valid (s : Cell) (d : Data) (N M : ℕ) (i j k cL cH : ℝ) : Prop where
  geometry : 0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 1
  test : (d.lowerHi ≤ (stateBox d s).1 ∧
      errorBound N i j cL d s ≤ gapBoxLower (3/2) i j k (stateBox d s)
        (weightBox N M (3/2) i j cL cH d.gainBox d.lowerBox (stateBox d s))) ∨
    errorBound N i j cL d s ≤ gapBoxLower (3/2) i j k (stateBox d s) (0,1)

theorem state_mem_box {d : Data} {s : Cell} {u w t : ℝ}
    (hs : 0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 1)
    (hu : u ∈ Icc d.lowerLo d.lowerHi) (hw : w ∈ Icc d.upperLo d.upperHi)
    (huw : u ≤ w) (ht : t ∈ Icc s.lo s.hi) :
    (1-t)*u+t*w ∈ Icc (stateBox d s).1 (stateBox d s).2 := by
  have h1 := mul_le_mul_of_nonneg_left hu.1 (by linarith [hs.1,hs.2.1,hs.2.2] : 0 ≤ 1-s.lo)
  have h2 := mul_le_mul_of_nonneg_left hw.1 hs.1
  have h3 := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr huw)
  have h4 := mul_le_mul_of_nonneg_left hu.2 (by linarith [hs.2.2] : 0 ≤ 1-s.hi)
  have h5 := mul_le_mul_of_nonneg_left hw.2 (hs.1.trans hs.2.1)
  have h6 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr huw)
  constructor <;> dsimp [stateBox] <;> nlinarith

theorem state_mem_band {s : Cell} {u w t : ℝ}
    (hs : 0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 1) (huw : u ≤ w)
    (ht : t ∈ Icc s.lo s.hi) : (1-t)*u+t*w ∈ Icc u w := by
  have h1 := mul_nonneg (show 0 ≤ t by linarith [hs.1,ht.1]) (sub_nonneg.mpr huw)
  have h2 := mul_nonneg (show 0 ≤ 1-t by linarith [ht.2,hs.2.2]) (sub_nonneg.mpr huw)
  constructor <;> nlinarith

private theorem state_box_geometry {d : Data} {s : Cell} {N M : ℕ} {i j cL cH : ℝ}
    (hd : d.Valid N M i j cL cH) (hs : 0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 1) :
    0 < (stateBox d s).1 ∧ 2*(stateBox d s).2/((N:ℝ)+1) ≤ 1/2 := by
  rcases hd.geometry with ⟨hu0,hup,huH0,huHp,hwLp,hwLU,rest⟩
  have hLH := hup.trans hwLp
  have hHH := huHp.trans (hwLp.trans hwLU)
  have hP := mul_nonneg hs.1 (sub_nonneg.mpr hLH)
  have hQ := mul_nonneg (show 0 ≤ 1-s.hi by linarith [hs.2.2]) (sub_nonneg.mpr hHH)
  have hxu : (stateBox d s).2 ≤ d.upperHi := by dsimp [stateBox]; nlinarith
  constructor
  · dsimp [stateBox]
    nlinarith
  · exact (div_le_div_of_nonneg_right (by linarith : 2*(stateBox d s).2 ≤ 2*d.upperHi)
      (by positivity)).trans hd.ratios.1

/-- Every cost and normalized state in the finite cell satisfy the actual
wide-margin inequality for the canonical optimal pair. -/
theorem Cell.Valid.sound {d : Data} {s : Cell} {N M : ℕ} {i j k cL cH cost t : ℝ}
    (hd : d.Valid N M i j cL cH) (hs : s.Valid d N M i j k cL cH)
    (hmid : (3/2:ℝ) ≤ (i+j)/2) (hc : cost ∈ Icc cL cH) (ht : t ∈ Icc s.lo s.hi) :
    let g := PairPremiumRegularity.value 2 cost i j (3/2)
    let u := PairPremiumRegularity.lower 2 cost i j (3/2)
    let w := PairPremiumRegularity.upper 2 cost i j (3/2)
    let x := (1-t)*u+t*w
    (x/2)/(2*cost)*(deriv (ActivePairBias.difference 2 (3/2) cost i j g u w) x)^2 ≤
      rewardGap (3/2) i j k x (pairWeight 2 (3/2) cost i j g u w x) := by
  obtain ⟨ha,hg,hu,hw⟩ := hd.certifies cost hc
  rcases hd.parameters with ⟨hi,hij,hcL,hmax,hgain,hshift⟩
  have hcost := hcL.trans_le hc.1
  have hb := actual_band hcost hi hij ha
  have hx := state_mem_box hs.geometry hu hw hb.ordered.le ht
  have hband := state_mem_band hs.geometry hb.ordered.le ht
  have hgeo := state_box_geometry hd hs.geometry
  have hBi := (le_max_left _ _).trans hmax.le
  have hBj := (le_max_right _ _).trans hmax.le
  rcases hs.test with ⟨hUX, hn⟩ | hn
  · have htbox := pair_weight_box N M (G := d.gainBox) (U := d.lowerBox) (X := stateBox d s) hb hband hg hu hx hd.geometry.1 hUX hmid hBi
      hgeo.2 hcL hc
    exact cell_margin N hb hband hg hx htbox hgeo.1 hBi hBj hgeo.2 hcL hc.1 hn
  · exact cell_margin N hb hband hg hx (pair_weight_mem hb) hgeo.1 hBi hBj hgeo.2 hcL hc.1 hn

/-- The finite spatial cover supplies an actual valid cell for each point. -/
def SpatialCover (d : Data) (N M : ℕ) (i j k cL cH L H : ℝ) : Prop :=
  ∀ t ∈ Icc L H, ∃ s : Cell, s.Valid d N M i j k cL cH ∧ t ∈ Icc s.lo s.hi

theorem Cell.Valid.covers {d : Data} {s : Cell} {N M : ℕ} {i j k cL cH : ℝ}
    (h : s.Valid d N M i j k cL cH) : SpatialCover d N M i j k cL cH s.lo s.hi :=
  fun _ ht => ⟨s,h,ht⟩

theorem SpatialCover.trans {d : Data} {N M : ℕ} {i j k cL cH L H U : ℝ}
    (h1 : SpatialCover d N M i j k cL cH L H)
    (h2 : SpatialCover d N M i j k cL cH H U) : SpatialCover d N M i j k cL cH L U := by
  intro t ht
  rcases le_total t H with h | h
  · exact h1 t ⟨ht.1,h⟩
  · exact h2 t ⟨h,ht.2⟩

/-- A complete finite spatial cover proves the wide margin on the entire
actual optimal band for every cost in the cost tube. -/
theorem SpatialCover.margin {d : Data} {N M : ℕ} {i j k cL cH cost : ℝ}
    (hcells : SpatialCover d N M i j k cL cH 0 1)
    (hd : d.Valid N M i j cL cH) (hmid : (3/2:ℝ) ≤ (i+j)/2)
    (hc : cost ∈ Icc cL cH) {x : ℝ}
    (hx : x ∈ Icc (PairPremiumRegularity.lower 2 cost i j (3/2))
      (PairPremiumRegularity.upper 2 cost i j (3/2))) :
    (x/2)/(2*cost)*(deriv (ActivePairBias.difference 2 (3/2) cost i j
      (PairPremiumRegularity.value 2 cost i j (3/2))
      (PairPremiumRegularity.lower 2 cost i j (3/2))
      (PairPremiumRegularity.upper 2 cost i j (3/2))) x)^2 ≤
      rewardGap (3/2) i j k x (pairWeight 2 (3/2) cost i j
        (PairPremiumRegularity.value 2 cost i j (3/2))
        (PairPremiumRegularity.lower 2 cost i j (3/2))
        (PairPremiumRegularity.upper 2 cost i j (3/2)) x) := by
  let u := PairPremiumRegularity.lower 2 cost i j (3/2)
  let w := PairPremiumRegularity.upper 2 cost i j (3/2)
  have ha := (hd.certifies cost hc).1
  have hb := actual_band
    (hd.parameters.2.2.1.trans_le hc.1) hd.parameters.1 hd.parameters.2.1 ha
  have hwu : 0 < w-u := sub_pos.mpr hb.ordered
  let t := (x-u)/(w-u)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hwu.le, (div_le_one hwu).mpr (by linarith [hx.2])⟩
  obtain ⟨s,hs,hst⟩ := hcells t ht
  have hm := hs.sound hd hmid hc hst
  dsimp only at hm
  have he : (1-t)*u+t*w = x := by dsimp [t]; field_simp [hwu.ne']; ring
  dsimp only [u,w] at he
  simpa only [he] using hm

end ItoPort.ShapeTwoWideCellChecker
