# Independent semantic audit: Sections 5–6, v6.4.3

Date: 2026-12-02. Scope: read-only review of the actual manuscript and supplement against the final Lean sources. No repository files were changed and no full build was run.

## Verdict and severity

**No substantiated P0/P1/P2 semantic defect was found in the reviewed Sections 5–6 theorem chains.** In particular, I did not find a final theorem that assumes the desired canonical majorant, the deletion equivalence, nearby optimality, value convexity, or the regret conclusion as a hypothesis. Several intermediate structures contain such properties, but their relevant final consumers construct those structures from the manuscript hypotheses.

This is a bounded source-level assessment, not a new kernel certification or a complete audit of every transitive stochastic dependency. The strongest positive result of this review is the verified shape of the final statements and their direct proof dependencies, including boundary cases that would make a weaker formalization materially incomplete.

All source locations below are relative to `[source bundle root]`.

## Manuscript baseline actually read

- `draft/paper_switching_frequency_v6.4.3_submission.tex:818–954`: inactive/active outer-pair split, least-middle lemma, canonical deletion equivalence, finite contact test, entrance/interior scalar search.
- `draft/paper_switching_frequency_v6.4.3_submission.tex:982–1116`: compatible certificate, transverse contact, local branch optimality, contact leverage, convexity and physical regret.
- `draft/paper_switching_frequency_v6.4.3_supplement.tex:372–482`: actual least-majorant shape, entrance limit, right-tail contact, regularity and unique scalar tangent root.
- `draft/paper_switching_frequency_v6.4.3_supplement.tex:484–590`: localized failed bound and improving excursions.
- `draft/paper_switching_frequency_v6.4.3_supplement.tex:592–707`: compatible certificate, area derivatives, branch construction and occupation formulas.
- `draft/paper_switching_frequency_v6.4.3_submission.tex:259–315`: admissible strategies, usual filtration conditions and the locally C1,1 verification class, checked for hidden hypothesis differences.

README and coverage prose were not used as proof. A historical memory registry was consulted only to orient the version/preservation context; all mathematical conclusions below use current source files.

## 1. Least middle: substantial construction, not a witness hypothesis

**Assessment: no actionable defect found.**

`CanonicalLeastMiddle.Specification` contains strong conclusions—leastness, contact geometry, generator identities, regularity—but this by itself is not a coverage failure. The actual public theorem `formalization/ito_port/ItoPort/CanonicalLeastMiddle.lean:95–107` constructs a nonempty specification from exactly `F > 1`, positive cost, `0 ≤ r < i < j`, outer activity, and the nonpositive inner-pair value gap. The construction uses a single shared interval witness. At `:131–153`, all specification fields are assembled from the derived geometry and regularity, rather than supplied by a caller.

The construction is tied to the actual canonical function, not an arbitrary surrogate:

- `CanonicalMajorantExistence.lean:64–65` defines the majorant as the least-envelope operation on the actual transformed CIR obstacle.
- `CanonicalMajorantExistence.lean:79–101` constructs a finite upper majorant from actual CIR boundary data, then proves leastness, continuity, local Lipschitz continuity, entrance boundedness and right-tail contact.
- `CanonicalObstacleShape.lean:175–221` constructs the tie geometry from actual active pair biases; its `Geometry` structure is not left as a final input.
- `CanonicalContactGeometry.lean:407–456` derives one noncontact interval, allows `gamma = 0`, and obtains the affine scale formula from that actual majorant.
- `CanonicalLeastMiddle.lean:120–122` derives zero harmonic slope in the entrance case from boundedness. It does not assume an impossible bound on reciprocal flux near zero.
- `CanonicalMiddleRegularity.lean:623–640` defines the regularity certificate and begins its construction; `exists_regularity_of_interval` proves its fields for the actual lift. `CanonicalLeastMiddle.lean:76–78` gives global Lipschitz continuity on the positive state space.

The paper's state space is `(0, infinity)`. The initial implementation's arbitrary value at zero is therefore not a failure of the lemma. For the finite test, where a true entrance limit is required, a separate genuine extension is constructed; see item 3 below.

The leastness class was also checked beyond just `least_lift` against assumed concave transforms. `formalization/ito_port/ItoPort/C11CanonicalComparison.lean:83–104` derives comparison for the manuscript's locally C1,1 supersolutions with an a.e. generator inequality and lower-obstacle domination. Scale concavity is proved internally. This closes a plausible strengthened-hypothesis objection to interpreting “least middle supersolution.”

## 2. Canonical deletion: the converse constructs actual improvement

**Assessment: no actionable defect found.**

The upper obstacle at `formalization/ito_port/ItoPort/CanonicalDeletionCriterion.lean:68–74` is literally the required bound on the actual least lift. It is not defined as equality of values. `:35–44` translates the manuscript's extended critical-cost activity condition into the analytic active-pair predicate, including the infinite critical-cost regime. Thus using `PairPremiumRegularity.Active` in final statements does not silently exclude high premiums.

The strict converse at `CanonicalDeletionTheorem.lean:47–111` is substantive:

1. It constructs the actual interval and regularity (`:54–71`).
2. It localizes an actual violation inside the outer band and the noncontact interval (`:62–64`).
3. It derives the middle holding equation and exit calibration (`:72–94`).
4. It splits on which outer bias minimizes the entry value, then handles mirror, positive lower exit, and entrance cases (`:95–111`).

Consequently the theorem concludes a strict inequality against the actual full-menu stochastic supremum, for every initial label. It does not ask for a policy with better gain or for a regenerative reward identity as an input. The direct supporting improvement modules were checked at their theorem interfaces and the consumer's hypothesis discharge; their complete transitive stochastic proofs were not independently re-audited here.

`CanonicalDeletionTheorem.lean:117–145` turns this into equality iff the upper obstacle, then explicitly compares the actual full and outer-pair suprema with independently chosen initial labels. The public a.e.-continuous-driver version is at `:163–176`. The full active-outer criterion at `:194–219` also includes the `D > 0` exclusion, rather than only treating a pre-assumed `D ≤ 0` branch.

Boundary checks:

- `D = 0` is included throughout (`≤ 0`, not `< 0`).
- `r = 0` is permitted (`0 ≤ r`, not `0 < r`).
- `gamma = 0` is an actual branch at `:105–108`.
- The mirror case also allows nonnegative `gamma` (`:100–101`).
- Initial full-menu and outer-menu labels are independent (`:138`).
- Zero switching cost is excluded, matching Section 5.

The inactive paragraph is represented separately by `formalization/ito_port/ItoPort/InactiveDeletionControl.lean:169–195`, with the threshold maximum defined at `:43–45`; the a.e.-driver wrapper is at `:229–257`. The midpoint equality is on the strictly improving branch, matching the manuscript. I checked the assembled statement and direct proof; the finite-menu threshold theorem underneath it belongs to a different audit subsystem.

## 3. Finite contact test and the entrance endpoint

**Assessment: no actionable defect found.**

The generic `FiniteContactTest` is deliberately conditional on continuity and derivative formulas, so citing it alone would be inadequate. The actual integration supplies those obligations:

- `formalization/ito_port/ItoPort/CanonicalFiniteContact.lean:92–111` invokes the generic finite theorem with actual contact continuity and actual derivative formulas.
- `:115–126` first constructs the least-middle witness from primitive model hypotheses; no witness is required as a final premise.
- `:175–199` states the actual deletion equivalence with one finite set working for all independently prescribed initial labels.

The finite set is the manuscript's set of two interval endpoints, the two formula-change points, and both actual numerator-root sets, intersected with the contact interval: `FiniteContactTest.lean:88–92`. Root cardinality is proved from strict unimodality (`:58–64`), with at most eight total candidate states (`:95–119`). Maxima are captured by compactness and Fermat's theorem (`:123–159`); the proof does not assume that all maxima are in the candidate set.

The entrance value is not filled with a convenient constant. `CanonicalEntranceExtension.lean:20–30` retains the particular primitive's normalization constant; `:58–65` defines the true candidate entrance value; `:84–121` proves convergence to that value. `CanonicalContactFunctions.lean:188–212` obtains closed-interval continuity and the actual derivative disjunction from this extension. `CanonicalFiniteContact.lean:21–32` transports positive-state bounds to the endpoint by continuity.

This is an exact finite mathematical characterization. The use of a noncomputable `Finset` does not certify a numerical root finder or a floating-point decision procedure, but the manuscript proposition itself does not promise such a program.

## 4. Scalar contact search: both branches and equality are present

**Assessment: no actionable defect found.**

The entrance criterion is an iff, including equality in the height test, at `formalization/ito_port/ItoPort/CanonicalEntranceCriterion.lean:178–188`. The literal horizontal least majorant is identified at `:209–246`; the argument does not assume that the proposed horizontal line majorizes the whole obstacle.

For positive lower contact, `CanonicalTangentEquation.lean:139–180` differentiates the actual scalar function using constructed root maps. The endpoint terms cancel by actual root equations. `:205–217` proves unique zero over the entire open search interval. Most decisively, `:244–290` constructs the specification and gives the complete passing-height-test versus failing-height-test characterization from primitive hypotheses. Thus the uniqueness result is not merely conditional on a presumed solution supplied externally.

## 5. Transverse contact: base assumptions match, nearby certificates are outputs

**Assessment: no actionable defect found.**

`formalization/lean/Switching/CompatibleAreas.lean:53–71` defines `RootOrder` using precisely the six equations, strict ordering, positive premium, `F > 1`, and the two crossing inequalities in the manuscript. `FourBounds` at `:91–100` is exactly the stated four double inequalities. Neither structure contains value equality, branch optimality or convexity.

The final transverse theorem takes base `RootOrder`, pair activity, base coupling equality, strict area-12 bound and a positive slope gap—the paper's hypotheses. It does **not** take an implicit branch or neighboring optimality as a premise:

- `ContactRootChart.lean:32–47` derives all six simple-root facts from ordered roots, rather than strengthening the manuscript.
- `ContactRootChart.lean:152–155` constructs the joint chart.
- `ContactRootChart.lean:271–312` constructs both implicit branches using the actual nonzero area partial derivatives.
- `ContactBranches.lean:82–99` builds the one-premium branch structure from the actual pair values.
- `ContactTransition.lean:421–453` produces the one-sided branch orderings and all neighboring four-bounds certificates.
- `TransverseContactControl.lean:123–149` converts those certificates into actual stochastic equality on the left, actual strict full-versus-pair separation on the right, and attaining policies with finite expected counts.

This addresses the main risk that a `Branches` or certificate structure might smuggle the conclusion: the relevant structure is constructed before the final value theorem is used. The positivity of the slope gap remains a genuine base hypothesis, as it should; the general theorem does not prove every contact is transverse.

`DeletionBoundary.lean:84–106` goes beyond an informal sign change: the actual zero-deletion set equals a closed half-line locally, and its frontier has exactly the contact point in a genuine open interval. This matches local uniqueness, without claiming global uniqueness.

## 6. Kink, mean leverage, convexity and regret

**Assessment: no actionable defect found; physical wrapper scope must be described accurately.**

- `ContactValueKink.lean:49–110` proves literal left/right difference-quotient limits for the actual value and non-differentiability. Actual value finiteness comes from neighboring value identities before `EReal.toReal` is used, so this is not an infinity-to-zero artifact. The a.e.-driver result is at `:123–145`.
- `ContactValueConvex.lean:48–112` constructs supporting affine gains at each nearby premium using actual frozen policies. It does not infer convexity of arbitrary policy liminf gains. This is the correct restricted policy argument in the manuscript.
- `FrozenFourThresholdControl.lean:259–265` identifies the actual long-run expected exposure with `ellQ`; `:283` begins the initialized-policy version. `FourThresholdLeverage.lean:199` identifies that coefficient with the actual pair-slope expression. These support interpreting the right derivative as mean leverage rather than only a formal derivative formula. I inspected the statements and local connections, not every occupation-process foundation.
- `TransverseContactRegret.lean:183–222` constructs one frozen outer policy, proves its gain is affine at every premium, and proves the two one-sided quadratic-remainder statements. It does not insert the regret estimate as a structure field.

The theorem named `exists_outer_policy_physical_regret` (`TransverseContactRegret.lean:227–256`) uses `physicalRegret := theta * normalizedRegret(b/theta)` (`:133–135`). Taken alone, it is a scaling corollary, not a physical SDE/control transport theorem. This is explicitly documented in that file and is **not a substantiated missing mathematical bridge**, because `PhysicalCIRControl.lean:148–166` proves actual physical-policy gain scaling and `:170–182` proves equality of full physical and normalized suprema with normalized cost `kappa*d/theta`. These generic transport statements can be composed with the regret result. I did not find a single specialized theorem that performs that final composition, and I did not re-audit the physical SDE stochastic-integral transport; reporting the regret theorem alone as such a transport would overstate its standalone scope.

## Unreviewed scope and evidence limits

1. No Lean build, `#print axioms` run, or exact compiled-artifact/source synchronization check was performed. A lexical scan of the reviewed central files found no `sorry`, `admit`, `axiom`, or `unsafe`; this is not an audit of all transitive dependencies.
2. The CIR construction, strong uniqueness, filtration repair, Itô formulas, general verification, expected reward definition, admissible policy encoding, and renewal foundations were not re-proved or exhaustively reviewed. The final interfaces were checked for unexplained extra assumptions. The paper assumes the usual filtration conditions (`submission.tex:259`), so the `hnull` premise and the a.e. Brownian-path repair are not, on their face, strengthened economic hypotheses.
3. The numerical examples, premium boundary enclosure, interval certificates, and decimal leverage/gain figures were not independently certified. This review does not establish that the concrete numerical instance satisfies the transverse hypotheses.
4. The exact distributional regeneration proof of the paper's specified improving cycle, as opposed to the actual deterministic-time gain inequality used in the formal converse, was not fully traced. The formal converse's different proof route is not itself a mismatch in the theorem conclusion.
5. No literature novelty or citation verification was attempted.

## Recommended interpretation

The reviewed final Lean files support a materially stronger conclusion than “conditional certificate lemmas”: they contain parameter-to-object constructions and actual stochastic value consumers for these Sections 5–6 results, including entrance and equality cases. Within this bounded review I found no reason to reject those theorem correspondences. A claim that the entire thesis is independently validated would still require the separate foundational, numeric, trust-chain and full-build audits listed above.
