# Independent semantic review: model, objective, verification

Review date: 2026-12-02. Internal independent source review; not an external review. Read-only with respect to repository source. No build or Lean invocation was run. No coverage map, previous completion claim, or prior audit conclusion was used as evidence.

Base directory for the relative references below: `[source bundle root]`.

## Conclusion

In the inspected model/verification path, I found **no confirmed circular, contradictory, or vacuous public input** that makes the canonical stochastic-control conclusions trivial. The latest source has considerably stronger concrete connections than the early abstract adapters: actual CIR construction, supplied-filtration martingales, arbitrary-null-set occupation transfer, the full expected-liminf objective, and full positive-domain C1,1 verification plus calibrated attainment are present.

There is one **literal interface-generality qualification**, described below. It does not establish an extra essential assumption on the canonical model used to interpret the paper. It does prevent an unqualified claim that the library already accepts and identifies every independently supplied usual-filtration/local-L2 strong CIR solution.

## Finding M1 — limited supplied-solution interface, not a canonical-model blocker

Severity: **P2 for an unrestricted supplied-solution equivalence claim; informational for the paper interpreted through its constructed strong solution.**

The paper fixes a usual filtered Brownian space and lets X be the strong CIR solution (`draft/paper_switching_frequency_v6.4.3_submission.tex:260–262`). The supplement invokes positive pathwise uniqueness (`draft/paper_switching_frequency_v6.4.3_supplement.tex:81–89`).

The formal interface accepting an already supplied process is `CIRPositiveUniqueness.Solution`, at `formalization/ito_port/ItoPort/CIRPositiveUniqueness.lean:34–46`. Its fields include:

- everywhere continuous and positive paths, and an everywhere deterministic initial condition;
- adaptedness to `augFiltration hBmeas`, the Brownian natural augmentation, rather than an arbitrary supplied filtration;
- an actual `Lp ℝ 2 (trimMeasure_T ... T hBmeas)` diffusion class on **each entire finite horizon**, identified almost everywhere with the square-root CIR coefficient;
- the finite-horizon CIR integral equation.

`indistinguishable` at lines 459–474 and `eq_construct` at lines 499–506 prove uniqueness for this interface. `CIRControlRealization` then derives moments and transports control values: `process_eq_canonical` at `formalization/ito_port/ItoPort/CIRControlRealization.lean:44–46`, `realize` at lines 92–105, and `value_eq_canonical` at lines 170–175. A search for consumers of this supplied-solution interface found no separate producer accepting merely local-L2, arbitrary-supplied-filtration solution data.

The raw L2 field already embodies finite expected diffusion energy on every deterministic finite horizon. With F>0 and positivity, its coefficient identification gives finiteness of `(2/F) E integral_0^T X_s ds`. Thus the comment that there is no expectation/moment *field* should not be read as saying that no finite-energy integrability enters this supplied-solution interface. The exact first-moment formula is nevertheless derived, not assumed.

**Why this does not invalidate the actual paper-model endpoints:** `ActualCIRControl.solution` at `formalization/ito_port/ItoPort/ActualCIRControl.lean:59–62` constructs a strong CIR solution from the filtered Brownian motion, F>1, and x>0. `CIRConstructedProcess.construct` at lines 55–79 of its file constructs the equation, positivity, finite-horizon coefficient classes, and moments; those are outputs. The model is then adapted to the original supplied filtration (`CIRConstructedProcess.lean:111–118`). Public verification and attainment use this construction, not a caller-provided `CIRPositiveUniqueness.Solution`. The paper may legitimately be interpreted using this constructed representative of its strong solution.

**Resolved issue that must not be conflated with M1:** the public original-driver endpoints assume only almost-everywhere Brownian path continuity. `FilteredBrownianRepair.repair_ae_eq` and `repair_isFilteredPreBrownian` preserve the original supplied filtration, with null sets at time zero. All-path continuity of the repaired driver is produced. Hence the canonical public theorem does not demand all-path continuity of the original Brownian motion.

Suggested accurate claim: “The paper's control problem and verification theorem are proved for the explicitly constructed strong CIR solution on the supplied Brownian filtration. An already supplied positive solution can be identified with it through the current augmented-natural-filtration, finite-horizon raw-L2 interface.” Do not silently upgrade the final clause to all local-L2 solution formulations.

## Verified comparison and concrete producer paths

### Brownian basis and CIR construction

`IsFilteredPreBrownian` is the actual Brownian-law class plus adaptedness and independence of future increments from the supplied past (`formalization/ito_port/BrownianMotion/Gaussian/BrownianMotion.lean:233–236`). The extra `hnull` condition used by public control endpoints is containment of ambient measurable null sets at time zero; it is implied by the paper's usual conditions. Right-continuity is not added as an unexplained strengthening.

The nonexplosion/positivity chain is constructive at its public endpoint:

`MathFin.SDEExistence.picardMap_exists_unique_fixedPoint` (`formalization/ito_port/MathFin/Foundations/SDEExistence.lean:175–183`) -> clipped Lipschitz solutions (`CIRGlobalClippingFamily.lean:87–94`) -> proved stopped Lyapunov bound (`CIRLyapunovFormula.lean:268–278`) -> `CIRConstructedProcess.construct` (`CIRConstructedProcess.lean:55–79`) -> repaired-driver `ActualCIRControl.solution` (`ActualCIRControl.lean:59–62`).

The structure named `CIRConstructedProcess.Solution` includes the SDE and moment conclusions as fields (`CIRConstructedProcess.lean:34–51`), but its actual public producer supplies proofs; simply finding these fields does **not** establish circularity.

### Policy class and objective

Paper: finite nonempty menu; stopping times with measurable changing labels; a.s. finite counts; unused times infinity; simultaneous/time-zero switches charged; expected long-run liminf (`submission.tex:246–273`).

Lean: `CIRSwitchingControl.Policy` (`formalization/ito_port/ItoPort/CIRSwitchingControl.lean:32–43`) has the same stopping-time/label requirements and a.s. ordering/nonaccumulation. `SwitchingCount.NoAccumulation` is explicitly equivalent to finite intervention-index sets at all finite horizons (`SwitchingCount.lean:47–49,69–80`). Counts use positive indices and the closed horizon (`SwitchingCount.lean:37–43`); the policy label is `labels (count ... t)` (`SwitchingLabel.lean:29–31`). The hold policy exists (`CIRSwitchingControl.lean:77–90`), so the optimization domain is inhabited.

`finiteGain` is expected reward minus charged count; `gain` is an EReal liminf of that expected payoff divided by real T; `value` is the policy supremum (`CIRSwitchingControl.lean:114–126`). It is **not** an almost-sure objective and is **not** a limsup substitution. The real parameter's `toNNReal` is harmless at the eventual positive horizons. `ExtendedPayoff.expectation` uses positive minus negative lower integrals with finite positive part (`ExtendedPayoff.lean:39–45`), and equality with the real integral is proved when integrable (`ExtendedPayoff.lean:62–66`). Infinite expected counts remain admissible and yield minus infinity (`CIRSwitchingControl.lean:141–147`).

### Lemma 2.1 upper bound and attainment

Paper: positive-domain C1,1_local, bounded first derivatives, Lebesgue-a.e. generator upper inequality, and switching strip (`submission.tex:298–306`).

`C11Verification.actual_value_le` (`formalization/ito_port/ItoPort/C11Verification.lean:218–226`) carries these same analytic hypotheses from lines 64–77. It does **not** assume piecewise C2, a finite exceptional set, an absolute global bound on the generator, state marginal densities, an Ito decomposition, centered noise, or the desired value inequality. The strip is stated also when i=j, which adds only 0<=cost, already implied by cost>0.

The stronger-looking regularity of `CIRSwitchingIto.Regularity` (`CIRSwitchingIto.lean:25–35`) belongs to a separate convenient concrete finite-contact path. It is not a hidden input of `C11Verification.actual_value_le`.

Concrete proof chain: `C11CIRBiasIto.exists_filtered_formula` (`C11CIRBiasIto.lean:282–300`) -> `C11Verification.exists_modewise_formula` (121–138) -> `finiteIdentity` (143–168) -> `StochasticVerificationLimit.value_le_of_bounded_slopes` -> `C11Verification.value_le` (186–203). Generator product L1 is derived by one-sided Fubini using the actual Ito formula (`C11Verification.lean:99–116`). Positive-domain zero extension is internal, so no regularity at nonpositive states is required. Arbitrary Lebesgue-null state sets are removed by actual CIR occupation results (`C11Verification.lean:86–94`), not by an assumed density.

`C11CalibratedGain.actual_attainment` (`formalization/ito_port/ItoPort/C11CalibratedGain.lean:344–370`) closes the attainment part with the same C1,1 assumptions (variables at 248–260) and actual holding/jump calibration. It proves finite expected counts, convergence of expected averages, policy gain g, and value g. It does not require an assumed stochastic limit or an absolute global generator bound. Its omission of a regenerative prerequisite is a genuine strengthening of the sufficient criterion, not a loss of the paper's regenerative case.

### Initial data, Markov, Green and renewal claims used in S1

The exact initial-state expected-distance bound is discharged by actual comparison in `CIRInitialStateValue.stateDistance_eq` (62–67), and initial-state/label value invariance follows at `CIRInitialStateValue.repaired_value_eq` (190–198).

`CIRStrongMarkov.actual_condExp` (`formalization/ito_port/ItoPort/CIRStrongMarkov.lean:186–193`) proves the conditional law identity at a.s. finite stopping times of the supplied filtration for every bounded continuous positive-state test. The actual conditional identity at lines 125–182 is obtained from Brownian future independence, countable state approximation, and contraction. Strong Markov is not a supplied premise. This is a bounded-continuous-test formulation; I did not audit a conversion to every standard measurable-test definition of strong Markov.

The signed Green formula really covers every Gamma-integrable source, not only bounded or affine functions: `CIRGreenOccupation.expected_reward_upward` and `expected_reward_downward` (`formalization/ito_port/ItoPort/CIRGreenOccupation.lean:232–266`). It includes actual path and probability integrability and the literal integrals in supplement lines 91–103. `CIRIntegrableFirstHitMarks.firstMark_integrable` (58–63) applies it to reward and absolute reward; the affine specialization is at 96–100.

`IIDDelayedRenewalReward.expected_reward_tendsto` (`formalization/ito_port/ItoPort/IIDDelayedRenewalReward.lean:130–177`) derives the deterministic-time expected-average limit from iid marked cycles, entry/cycle first moments, positive mean length, and an actual partial-cycle variation bound. The expected count limit is proved inside via `RenewalDelayedCount.expected_count_div_tendsto`; it is not a theorem-shaped caller premise. This matches the mechanism and first-moment scope of supplement Lemma S1.1 (117–138). `RegenerativeVariationRenewal.expected_reward_tendsto` (25–65) derives the partial-cycle bound from actual cumulative reward/variation identities. Concrete consumers include `CIRPathCycleRenewal.expected_netReward_tendsto`, `CIRFourThresholdRenewalReward.expected_netReward_tendsto`, and `CIRBranchedPolicyRenewal.expected_netReward_tendsto`; their full policy geometry is outside this assigned review.

## Verification limits

- This was source-level semantic checking of the stated paths and binders, not a fresh kernel replay or full dependency/axiom audit.
- No counterexample to the inspected public canonical-model statements was found. That does not prove the whole repository has no semantic error.
- The exact concrete two-level, finite-menu, deletion and small-cost conclusions were not independently reviewed here. Their statement/consumer coverage must be assessed separately.
