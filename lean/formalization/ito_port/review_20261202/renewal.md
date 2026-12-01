# Independent renewal and original-policy semantic audit

Date: 2026-12-02. Scope: v6.4.3 supplement S1 renewal lemma and actual periodic / branched / mirror / four-threshold cycle consumers. Read-only audit of repository sources; this report is the only created file. No full build, kernel axiom audit, or prior coverage report used. All source paths below are relative to `[source bundle root]`.

## Result

No demonstrated circular-assumption or missing-partial-cycle correctness defect was found in the inspected renewal endpoints. In particular, the concrete endpoints do **not** assume their desired iid law, first-cycle L1, expected renewal-count limit, or long-run reward. These are derived and then consumed. This is a source-level conclusion for the chains below, not a complete independent certification of every transitive foundation.

There is one meaningful coverage distinction: the branched, mirror, and four-threshold renewal endpoints start at their regeneration state and use a zero entry mark. The paper's arbitrary-initial-state result is instead supported elsewhere by an actual calibrated Itô/control proof, with time-zero label initialization. I did not find a delayed hold-until-H_z renewal assembly for these three concrete families. This does not invalidate their arbitrary-state gain statements, but prevents describing the formal proof route as literally identical to the paper's route.

## S1 generic theorem versus Lean

Paper source: `draft/paper_switching_frequency_v6.4.3_supplement.tex:116-138`.

The paper assumes an integrable entry time and entry variation, iid marked cycles independent of entry history, positive finite mean length, integrable absolute running reward plus charged count, and exactly one segment per switch. Its conclusion is the deterministic-horizon expected reward ratio.

Corresponding implementation:

- `formalization/ito_port/ItoPort/IIDDelayedRenewalReward.lean:23-29` fixes the entry mark at index 0 and cycle marks at indices n+1. `:88-94` states the actual cumulative-payoff / completed-cycle / partial-cycle relation. `:130-143` states the expected reward theorem with only measurable independent marks, common cycle law, entry/cycle moments, nonnegative lengths, positive mean, reward dominated by variation, and that partial relation.
- `IIDDelayedRenewalReward.lean:118-123` derives independence of each actual delayed start from its next whole mark by finite-past independence. There is no independence assumption between the length and reward *within* a mark.
- `IIDDelayedRenewalReward.lean:168-177` derives finite-horizon count integrability and the expected count limit from `RenewalDelayedCount`, then consumes the lower-level expected-reward estimate. Thus the count-limit premise of `DelayedRenewalReward.expected_reward_tendsto_of_count` (`:166-184`) is an intermediate interface, not an undischarged final premise.
- `formalization/ito_port/ItoPort/RenewalDelayedCount.lean:158-164,189-195,207-238` uses nonnegative lengths, positive finite mean, start/length independence, identical length laws, and integrable delay; no second moment or nonlattice assumption was found.
- `formalization/ito_port/ItoPort/DelayedRenewalReward.lean:35-53,97-144,185-220` proves finite-horizon reward integrability and a truncated-tail error estimate. Its harmless factor 2 differs from the sharper displayed bound in the paper, but yields the same limit under the same first-moment conditions.
- `formalization/ito_port/ItoPort/RegenerativeVariationBound.lean:19-30,35-74` derives the partial relation from literal cumulative reward/variation increments and an unbounded actual clock. `RegenerativeVariationRenewal.lean:25-43,44-65` consumes that relation and derives nonnegative lengths and reward domination. It does not assume a stochastic limit.

Assessment: the explicit `PartialRewardBound` is the formal version of the paper's actual-earned-reward interpretation, not an extra moment hypothesis. Concrete clients really discharge it. Generic Lean independence from the entry mark is weaker than the paper's independence from the whole entry history, which is sufficient for the stated conclusion and is not a strengthening.

## Concrete source chains checked

### Finite periodic/path policy — verified

- Actual indexed payoff and variation: `CIRPathCycleRenewal.lean:34-47`, including the original `PathCyclePolicy.timesOffset` count, not an independent renewal-clock count.
- Actual cumulative variation dominates all increments: `:85-137`.
- Actual clock diverges: `:214-229`, using finite hits and `PathCyclePolicy.noAccumulation_offset`.
- Entry includes its charged intervention, including entry at time zero: `:238-261`.
- Literal elapsed-time / reward / variation identities at all returns: `:265-289`. The reward and count identities come from `CIRPathCycleMarks`, not assumptions.
- Actual partial-cycle bound: `:293-303`.
- Final expected reward ratio and evaluated Green ratio: `:308-350`.
- Actual periodic marks and their literal block times: `CIRPeriodicCycleMarks.lean:67-90`.
- Iid, first moments, and absolute-source moments: `CIRPeriodicCycleMarks.lean:98-176`; sourced from original sequential hit marks in `CIRIntegrableIndependentLegs.lean:65-68,89-116,120-156,183-199`.

The terminal hypotheses are F>1, x>0, a nonempty finite phase sequence, positive entry threshold, strictly separated ordered crossings, and deterministic affine rewards/cost. They do not contain iid or expected-payoff claims. This family already supports arbitrary positive x and a genuine retained entry segment.

### Branched nonmirror policy — verified at regeneration start z

- Literal policy payoff/count: `CIRBranchedPolicyRenewal.lean:93-113`; mark branch charges 2/3: `:48-53,69-84`.
- Actual z-start is fixed at `:160-164`; entry is deterministically zero, not a hidden arbitrary-state entry.
- Positive gamma and gamma=0 first-cycle L1: `:188-197`.
- Iid whole marks: `:243-259`.
- Original-policy mark/cumulative-reward/count match: `:268-287`, via `BranchedCyclePolicyRegeneration.fromMark_eq`.
- Zero-time entry count is proved, not silently discarded: `:289-300`.
- Renewal endpoint consumes every ingredient: `:305-326`.
- Analytic excess reward and expected cycle length are actually substituted: `:330-367,369-411`; no expected cycle-reward identity is supplied as a premise there.

Both gamma<a and a<gamma remain allowed: assumptions require gamma<z, a<z, and z<beta, not an additional ordering between gamma and a.

### Branched mirror policy — verified at regeneration start z

- Literal mirror selector and original mirror indexed count: `CIRBranchedMirrorRenewal.lean:34-70`.
- Branch charges 3/2 and equality to the named first-cycle net reward: `:37-41,73-89`.
- First-cycle L1 includes gamma=0: `:160-169`.
- Iid marks: `:215-231`.
- Original-policy cumulative coordinates and exact zero entry: `:240-282`.
- Full renewal endpoint: `:286-307`.
- Canonical excess formula and analytic clock including zero entrance: `:311-388`.

No ordering beta versus b is added: the required orders are gamma<z<b and z<beta, in agreement with the relaxed mirrored geometry.

### Repeated branched marks and gamma=0 — verified underlying producers

- `CIRBranchedIndependentMarks.lean:23-29` defines marks on consecutive returns of the original path and their path observable.
- `:80-107` transports the actual stopped path law and stopped-past independence; `:110-118` supplies finite actual returns and common state from concrete CIR results. `:133-175` derives common law and joint independence.
- `CIRBranchedCycleMarkedMoments.lean:19-34` records signed and absolute rewards on literal selected increments. `:128-164` derives L1 from Green-duration and selected-occupation theorems; the finite branch count is bounded by deterministic 2/3 in concrete clients.
- `CIRBranchedEntranceMarks.lean:29-59` proves the zero lower branch is empty from positivity and reduces the literal recursion to beta -> waypoint -> z; it never evaluates scale at zero. `:127-162` proves all repeated returns finite; `:165-205` proves genuine L1 of selected legs and full charged marks; `:208-223` proves positive mean.
- `CIRBranchedClock.lean:53-104` derives clock divergence from actual iid integrable positive-mean lengths and the finite renewal count theorem. It does not assume nonaccumulation to derive this same clock statement.

### Four-threshold policy — verified at a-start, high mode

- Original policy and literal reward/count are fixed in `CIRFourThresholdRenewalReward.lean:33-60`.
- Iid charged marks: `:72-103`, using actual four-threshold restart; L1 and positive mean: `:105-123`.
- All actual return times finite and unbounded: `:125-145`.
- Literal reward/absolute reward/count increment coordinates: `:149-174`; exact zero-time count: `:177-183`.
- Finite-horizon variation bound: `:206-215`.
- Renewal theorem consumes the producer results: `:219-237`; first-cycle ratio has the paper's duration S(beta)-S(a): `:241-262`.
- Whole-cycle reward is not assumed integrable: `CIRFourThresholdMarkIntegrability.lean:24-36,51-74,137-175` dominates literal held absolute reward by the sum of the absolute state-space rates and transports the two real Green legs' L1. The actual variable intervention count comes from `CIRFourThresholdCycleCount.lean:113-172`.
- That count has expectation `3 + 2 * (S(beta)-S(zeta))/(S(zeta)-S(gamma))`, not merely a declared geometric surrogate; see `CIRFourThresholdCycleCount.lean:20-23,80-104,107-172`.

The strict positive gamma hypothesis here matches the ordered four-threshold construction in the paper. The gamma=0 canonical deletion excursion is handled in the separate branched entrance family above.

## Initialization and exact count convention

The actual count in `SwitchingCount.lean:37-49` charges every positive intervention index at the closed horizon, including all time-zero or coincident switches. Its `ncard` default at infinite index sets is potentially dangerous in isolation, but the audited actual clients prove local finiteness before using count monotonicity or equalities. I found no use of totalized zero count to evade a real infinite-count path.

The concrete nonaccumulation premises were also traced: `PathCyclePolicy.lean:152-158,215-223` derives it from a proved positive finite target gap and path continuity. `RelaxedFourThresholdPolicy.lean:61-120` derives it from continuity, the finite boundary set, and consecutive switch states being different, without requiring gamma<a. The ordered four-threshold version has the analogous proof at `FourThresholdPolicy.lean:234-280` onward. Thus the actual-policy admissibility is not supplied merely as a hypothesis to the renewal endpoints.

Finite time-zero initialization is substantive: `PolicyInitializationGain.lean:49-76` proves the held process/reward are unchanged and payoff changes by the exact charged prefix; `:127-157` proves the finiteGain statement even when expected counts are infinite, via the extended expectation; `:194-228` proves gain/convergence invariance; `:232-264` implements one genuine switch when initial labels differ.

Paper `draft/paper_switching_frequency_v6.4.3_supplement.tex:573-578` explicitly offers holding until H_z for arbitrary initial states. The three concrete renewal endpoint families above do not formalize this particular initialization construction. However:

- `CanonicalMirrorImprovement.lean:25-43,100-113,118-128` allows any x>0, constructs an actual mirror policy and derives its gain by `CanonicalImprovementVerification.gain_eq_of_clock`.
- `CanonicalEntranceImprovement.lean:26-48,105-127,129-156` does the same for gamma=0 and then transfers to each prescribed initial label.
- `CanonicalImprovementVerification.lean:121-132` has holding/jump calibration hypotheses, not expected gain. `:140-193` derives the gain from actual finite Itô identities and the actual corrected bias. Concrete policy geometry discharges those calibration fields.
- `FourThresholdControl.lean:69-120` constructs and proves gain for arbitrary positive initial state, then proves label initialization preserves it.

Severity: **coverage/proof-route distinction, not an established mathematical defect**. If a report asserts that the actual delayed-renewal consumer directly covers arbitrary x for every named family, that statement should be narrowed or a concrete entry-splice theorem should be added. It is accurate to say the arbitrary-x gain is separately proved by calibrated Itô, subject to the other audit's review of the calibration/bias assumptions.

## Limits and outstanding checks

1. No full build was performed, per assigned scope. I traced source theorem bodies rather than validating current oleans or a clean rebuild.
2. The transitive CIR construction, stopped Brownian path law, all Green theorems, and universal C1,1 verification regularity are not fully re-audited here. The concrete renewal chains use the supplied-model restart APIs and proved first-hit L1; their foundations remain the responsibility of the foundational/verification audit.
3. The concrete generalized reward APIs often request continuity plus Gamma-L1. The manuscript's actual rewards are affine, and the concrete files explicitly discharge these requirements (e.g. `CIRBranchedPolicyRenewal.lean:58-67`, `CIRFourThresholdMarkIntegrability.lean:177-196`). These continuity premises would be a scope restriction only if someone claimed the same concrete observable APIs already handled every merely Gamma-integrable discontinuous source; they do not strengthen the paper's actual affine-reward claims.
4. I did not establish a source-level inconsistency in the inspected duration denominators, branch counts, partial-cycle errors, or gamma=0 case. Absence of a finding should not be promoted to a claim that every theorem in S1 or the full paper has independently been checked here.
