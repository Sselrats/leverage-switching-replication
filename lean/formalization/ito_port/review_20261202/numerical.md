# Independent numerical/semantic audit — 2026-12-02

Scope: read-only adversarial comparison of the v6.4.3 submission manuscript and supplement against actual Lean declarations/proof bodies in `formalization/lean` and `formalization/ito_port`. Workspace root: `[source bundle root]`. Paths below are relative to this root. No source was edited and no build was run.

## Result and severity

**No confirmed numerical mismatch or material semantic coverage defect found in the audited targets.** In particular, Proposition 4.3 is covered by an actual-control classification over its entire stated cost interval, not just by a candidate residual calculation. The two physical improvements 1.6739 bp and 1.6952 bp refer to different policies and have separate, consistent certificates.

This is a source-level semantic audit, not a fresh Lean kernel replay. The final theorem signatures, proof consumers, finite-cover definitions, exact constants, representative arithmetic proof bodies, and the connections to actual control values were inspected. No coverage-map assertions were used to establish these conclusions.

## 1. Proposition 4.3: exact endpoint, zero-cost tail, all costs, and optimal successor

Printed claim: `draft/paper_switching_frequency_v6.4.3_submission.tex:799-815`.

- The exact bracket is reproduced without decimal truncation: `ShapeTwoNNPreciseEndpoint.lean:19-20` defines the rationals equal to 0.0607725779352778027476 and 0.0607725779352778027477. The endpoint signs concern the actual canonical adjacent-pair values and roots (`:106-136`, `:140-170`). The lower outer root is taken at the adjacent-sum gain, as required, rather than at the outer pair's own optimum. Pair boxes are proved from finite polynomial/area inequalities; their validity is not a caller assumption of these endpoint theorems.
- `formalization/ito_port/ItoPort/ShapeTwoGlobalOptimality.lean:25-40` chooses the actual residual zero and derives this exact bracket. `:87-97` proves full and adjacent value equality for **every** positive cost at or below that same contact. `:101-109` gives named four-threshold coattainment at the contact. `:113-141` gives a calibrated four-threshold successor attaining the **full control supremum**, its equality to the calibrated gain, and strict inferiority of the entire adjacent-policy class through 17/200. `:168-199` packages one unique transition with all these conclusions.
- The initial interval is not a finite sample: `ShapeTwoInitialAdjacentOptimality.lean:25-39` splits it into `(0,10^-7]`, the separated/touching region, and the strict-overlap region. `ShapeTwoZeroAnchor.lean:33-74` derives actual density and flux bounds used by its analytic zero-cost tail. `ShapeTwoWideCover.lean:92-103` proves closed coverage from 10^-7 to 0.014169; `:145-167` includes the exact touching cost in actual optimality. `ShapeTwoNNOverlapCover.lean:40-41,63-80,97-108` proves the closed overlap cover to 0.0607 and consumes it in full-value equality. These overlap around the separately isolated band-touch point; no endpoint gap was found.
- The successor is not just a frozen improving candidate. `ShapeTwoSuccessorControl.lean:71-89` proves a new exact shooting solution, root order, both adjacent data, and all four switching bounds for every cost after the contact through 0.085. `:113-148` uses these outputs to prove actual value equality and named attainment. The separately weaker frozen-policy result in `CertifiedNNControl.lean:73-111` is not substituted for this optimality result.
- The earlier band-touch bracket and separation/overlap classification are explicit in `ShapeTwoGlobalOptimality.lean:50-69`, matching the manuscript's approximate 0.0141682.

**Verified scope:** exact printed bracket; all positive costs below contact; contact coattainment; all costs up to and including 0.085 on the right; global control optimality and strict inferiority of every adjacent policy.

## 2. Example 3.2: inactive pairs, full interval, and actual improving cycle

Printed claims: manuscript `:493-512`; supplement `:727-749`.

- `formalization/lean/Switching/ThreeLevelCertifiedNumerics.lean:25-77` certifies all three actual Gamma pair costs to finer precision than the printed ten-place boxes. `:89-108` proves the actual path threshold in `[0.9201606431,0.9201606432]`. This sharper threshold does not incorrectly follow by merely adding the coarser printed pair intervals; its proof uses finer bounds.
- `formalization/ito_port/ItoPort/ThreeLevelStochasticExample.lean:86-104` gives the actual policy gain increment in the exact supplement enclosure `[1.789780378448029607,1.789780378448029608] * 10^-5` and the shorter main-text strict bound. The rational thresholds are the fixed candidates stated in the manuscript, not assumed exact crossings (`:38-48`).
- `:116-152` proves actual pair inactivity at the stated cost, and `:179-204` gives inactive pairs plus a strictly active full menu over the **entire** interval from the actual maximum pair cost to the actual menu threshold. Thus this is not a conclusion limited to lambda=0.89.
- `:263-288` also proves the normalized optional-menu value statements and their non-submodularity consequence.

## 3. Physical normalization and explicit small-cost intervals

Printed physical inputs: manuscript `:211-227`; supplement `:790-793`.

- `formalization/ito_port/ItoPort/NominalLogCost.lean:16-39` uses theta=1/25, kappa=31/10, xi-squared=9/100, wealth loss=9/5000, and the **exact logarithmic** cost. It proves F=124/45 and the printed normalized-cost enclosure, not a linear-cost approximation.
- `NormalizedPairArea.lean:17-21,30-53,65-106` proves the common Gamma scale, the actual flux/curve identities, and that canceling this scale does not rescale the cost in the area equation. `NormalizedPairCertificate.lean:28-89` converts finite curve and area tests into actual optimal pair gains and canonical root boxes over a closed cost interval. `Shape124NumericKernel.lean:18-25` discharges fractional-power bounds by exact integer powers; `RationalGammaNormalization.lean:20-29,80-100` derives normalization from the actual Gamma integral and a tail bound.
- `ExplicitAdjacentIntervals.lean:90-104` covers `(0,233/100000]` for F=124/45, eta=3/2 and `(0,9/40000]` for the opening menu. `ExplicitAdjacentControl.lean:27-41,54-66` converts these bands to full-value equality and actual adjacent attainment. The printed 0.25979 endpoint smoothing bound below 0.262492 is literally certified in `ExplicitAdjacentIntervals.lean:108-125`.
- Independent 65-digit Decimal arithmetic gave lambda = 0.13962570086368432304344430497490829446139300702595045433631957230 and a wealth charge of 0.30064064196 bp at lambda=0.00233, agreeing with “about 0.3 basis points.” Eight exact rational-to-printed endpoint comparisons also passed.

## 4. Deletion table: canonical contacts versus a convenient supersolution

Printed table and interpretation: manuscript `:958-980`; supplemental comparison `:817-824`.

- `Shape124CanonicalTable.lean:21-30` defines the actual pair-gap quantity and the actual maximum switching excess. `:32-59` proves the displayed six-place bins for D. `:63-99,118-154` first constructs the canonical least-middle specifications, then identifies their implicit shooting solutions and proves the six-place bins for gamma, beta, and k. `:101-114,156-169` proves the maximum as an `IsGreatest` over all positive states and the printed bins for m, not just an evaluated test point.
- The low-premium gamma=3/50 in the supplement is a separate convenient supersolution, not the canonical table's gamma approximately 0.059770. The code maintains this distinction: `Shape124LowPremiumControl.lean:6-11,27-41` uses the shifted certificate to establish actual full/outer value equality, while the canonical table uses its separately identified least-middle construction. `:70-80` proves literal physical deletion loss zero at b=0.038.

## 5. 1.6739 bp versus 1.6952 bp and the adjacent gap

- `Shape124CanonicalCycle.lean:26-42,49-68` defines the specific improving cycle's excess and actual cycle duration, proves the entry rounding near 0.923598, and proves its increment lies in **(1.67385,1.67395) bp**. `:160-203` constructs an actual policy with exactly that increment; `:206-218` gives the physical policy gain minus the actual optimal outer-pair control value. The denominator is the appropriate branched-cycle mean, not an unjustified deterministic cycle length.
- `Shape124NominalControl.lean:61-91` proves an attained full-menu control value and the printed dimensionless gap above the adjacent gain of more than 0.0019207. `:119-143` proves the full-menu physical deletion loss in the literal interval **(0.000169517918,0.000169518720)**, i.e. **(1.69517918,1.69518720) bp**. This rounds to 1.6952 bp and is strictly greater than the cycle's entire rounding bin.
- `Shape124NominalMargins.lean:113-151` proves all three printed strict area margins for every gain in the shooting box. These supply global switching bounds, rather than just a locally stationary candidate.

**Verified distinction:** manuscript `:977-980` labels the former as the constructed improving cycle and the latter as the full optimum. No conflation remains.

## 6. Concrete transverse contact and mean leverage

Printed claims: manuscript `:1118-1127`; supplement `:889-913`.

- `NominalPremiumContact.lean:29-57` proves existence/uniqueness of the actual contact in `[1.39631804,1.39631806]`. `:61-63` gives the printed physical premium enclosure. Actual activity, strict root order, both pair-area equalities, remaining-area slack, and the strict slope gap in `(0.037978,0.037990)` are conclusions (`:65-106`), not residual numerical assumptions supplied to the contact theorem.
- `:119-154` connects that contact to actual left/right control regimes and actual one-sided derivatives/non-differentiability. `Shape124ContactStatistics.lean:273-293` exhibits two actual optimizing policies with the stated exposure limits.
- The precision goes beyond the broad contact interval: `Shape124PreciseContact.lean:95-106,176-208` proves the exact eight-place rounding cells for p, all three occupation times, both mean leverages 1.69725183 and 1.65926812, and their difference 0.03798371 at the actual contact. `:212-218` also handles the printed rational evaluation point separately.

## 7. Additional supplement numbers and evidence boundaries

- The exact four-level path advantage `[0.06310522904274,0.06310522904275]` at eta=44973/40000 (supplement `:342-347`) is `FourLevelLengthCounterexample.lean:55-64`; `:69-84` establishes full-path maximality and strict inferiority of all shorter paths.
- The R=100 full threshold and maximum of the ten proper submenu thresholds (supplement `:350-356`) are `GeometricR100Numerics.lean:41-59,61-109,180-197`. The latter explicitly treats anchored actual submenu thresholds, and the counting theorem gives ten menus. `GeometricR100Control.lean:28-52` connects this to actual full/proper control activity.
- The entrance example is defined at the exact cost H13(2.21)/2 (`CanonicalEntranceExample.lean:14,170-174`). `EntranceCycleCertificate.lean:116-120,192-214` supplies duration/excess/increment bounds consistent with 96.2833, 0.254897 and 0.002647. Its corresponding actual policy is in `EntranceCycleControl.lean:109-147`. The supplement already describes these as rounded point evaluations (`:584-590`), so stronger later Lean bounds do not create an overclaim.
- The source's counts of 158/974/1115 Python interval boxes describe the release calculations (supplement `:836-883`), not the newer Lean implementation. The Lean covers use different finite partitions (for example 414 overlap cells). Their mathematical interval coverage is proved and matches the claimed domain; they should not be described as a literal replay of the same Python partition.
- Figure 2's displayed range is explicitly illustrative and the theorem supplies local optimality (supplement `:912-913`). I found no source-level claim that every plotted branch segment over that whole displayed range is certified optimal. I did not independently certify all plotted coordinates or the illustrative columns in the supplement's S2 table.

## Limits of this audit

No fresh build, `#print axioms`, or independent re-run of the released interval programs was performed. Generated cell arithmetic was inspected structurally and in representative proof bodies; this is not a human re-evaluation of every generated integer expression. The final statements retain the normal mathematical inputs of a supplied filtered Brownian probability basis, a.e. continuous paths, the stated null-set filtration condition, and a positive initial state. The numerical and policy-performance conclusions above do not require caller-supplied numerical enclosures, root order, calibrated gains, or finite expected switching-count assumptions. The main `ItoPort.lean` imports the reviewed modules (`:366-367,409,446-478,484,611`).
