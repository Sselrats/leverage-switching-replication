import ItoPort.AdjacentIntervalCertificate

/-! Finite per-pair certificates assemble into the exact hypotheses of the
actual adjacent Huber verification theorem on the entire specified interval. -/
noncomputable section
namespace ItoPort.AdjacentIntervalBands
open Switching Set AdjacentIntervalCertificate

variable {N : ℕ} {F eta bar : ℝ} {level : Fin (N+1) → ℝ}

/-- Reward-gap inputs are elementary affine inequalities on fixed state
intervals. Activity, optimal bands, area equations and smoothing are all
conclusions of the explicit pair certificates. -/
theorem bands (R : ∀ r : Fin N, Pair F eta (level r.castSucc) (level r.succ) bar)
    (hsep : ∀ r s, r < s → (R s).b < (R r).a)
    (hgap : ∀ r x, x ∈ Icc (R r).a (R r).b → ∀ k, k ≠ r.castSucc → k ≠ r.succ →
      (R r).delta ≤ min (GeneratorIdentity.reward eta (level r.castSucc) x)
        (GeneratorIdentity.reward eta (level r.succ) x)-GeneratorIdentity.reward eta (level k) x)
    {c : ℝ} (hc : 0 < c) (hbar : c ≤ bar) :
    SmallCostAdjacentCriteria.Bands F eta level c
      (fun r => PairPremiumRegularity.lower F c (level r.castSucc) (level r.succ) eta)
      (fun r => PairPremiumRegularity.upper F c (level r.castSucc) (level r.succ) eta)
      (fun r => (R r).delta) := by
  have ha r := active_and_contained (R r) hc hbar
  have hb r := ExplicitPairSmoothing.band_of_active (R r).parameter hc (R r).nonnegative
    (R r).labels (ha r).1
  have hs (r s : Fin N) (hrs : r < s) : PairPremiumRegularity.upper F c (level s.castSucc) (level s.succ) eta <
      PairPremiumRegularity.lower F c (level r.castSucc) (level r.succ) eta :=
    (ha s).2.2.trans_lt ((hsep r s hrs).trans_le (ha r).2.1)
  refine ⟨⟨fun r => (hb r).lower_pos, fun r => (hb r).lower_lt_peak,
    fun r => (hb r).peak_lt_upper, fun r s hrs => (hs r s hrs).le,
    fun r => (hb r).lower_root, fun r => (hb r).upper_root, fun r => (hb r).area_eq, ?_⟩,
    hs, fun r => (R r).gap_pos, ?_, ?_⟩
  · intro r
    exact PairBandValue.objective_eq_of_roots (hb r).parameter (hb r).premium (hb r).labels
      (hb r).midpoint (hb r).lower_pos (hb r).lower_lt_peak (hb r).peak_lt_upper
      (hb r).lower_root (hb r).upper_root (hb r).area_eq
  · intro r x hx k hkl hku
    exact hgap r x ⟨(ha r).2.1.trans hx.1,hx.2.trans (ha r).2.2⟩ k hkl hku
  · intro r x hx
    exact error_lt (R r) hc hbar ⟨(ha r).2.1.trans hx.1,hx.2.trans (ha r).2.2⟩

end ItoPort.AdjacentIntervalBands
