# Independent correspondence review — v6.4.3

Review date: 2026-12-02 (Asia/Seoul). This is an independent internal, agent-assisted source review, not external peer review. Six fresh review tasks examined the manuscript and Lean definitions, theorem binders, proof bodies, and final constructors. They were instructed not to treat the earlier completion map as evidence. The authoring agents' previous verdicts were not used to establish correctness.

## Verdict

**No confirmed circular assumption, vacuous final input, or materially stronger undisclosed hypothesis was found in the inspected principal CIR control theorem chains.** The review checked the path from the model parameters to actual policies and the full expected-liminf control value, rather than stopping at abstract certificate lemmas.

This finding supports the correspondence of the principal numbered results and the specifically certified numerical claims. It is not a proof that every sentence of the thesis is formalized, nor a proof that the semantic review itself cannot contain mistakes. The 48-item inventory is a chosen collection of unequal claim groups, not a completion percentage for the entire document.

No mathematical proof source or manuscript was changed during this review. Documentation corrections and the separate public reproduction wrapper are recorded below.

## What was checked

| Area | Result and evidence |
| --- | --- |
| Model, policies and objective | The constructed strong CIR process uses the supplied filtered Brownian basis with F > 1 and positive initial state. Policy value is the supremum of the **liminf of expected** net reward per unit time. Positive intervention indices are charged at time zero and at coincident times. Policies with infinite expected switching count remain in the competing class. See [model review](review_20261202/model.md). |
| Lemma 2.1 | General positive-domain local C1,1 regularity, bounded slopes and the a.e. generator inequality are sufficient at the final endpoint. An extra global absolute-generator bound is not required. The calibrated attainment result proves its expected-count and long-run conclusions. See [model review](review_20261202/model.md). |
| Pair, inactivity, size and small cost | Band existence, all-policy upper bounds, improving/attaining policies, sharpness, proper-submenu quantifiers and the O(cost^(4/3)) remainder are constructed. Expected switching rates are actual policy rates. See [Sections 2–4 review](review_20261202/threshold.md). |
| Deletion and transverse contact | The canonical least majorant, finite contact test, entrance case, strict failed-test improvement and neighboring optimal branches are outputs of construction. Base transversality and order hypotheses match the paper. See [Sections 5–6 review](review_20261202/deletion.md). |
| Renewal | The generic theorem derives its count limit from first moments. Actual consumers derive iid marks, L1, nonaccumulation and partial-cycle bounds, then identify the original policy's reward and charged count. The entrance gamma = 0 branches are included where used. See [renewal review](review_20261202/renewal.md). |
| Certified numbers | Proposition 4.3 covers its full stated cost interval, including contact coattainment and an optimal successor through 0.085. Canonical table values, exact physical cost scaling and premium-contact rounding are connected to actual controls. The improving cycle's 1.6739 bp and the full-optimum loss of 1.6952 bp are distinct certificates. See [numerical review](review_20261202/numerical.md). |
| Trust and provenance | The source-workspace audit hashes and logs were checked independently. Module-origin selection includes private/generated declarations and rejects `sorryAx`, extra axioms and native-evaluation trust axioms in the selected dependency chains. See [audit review](review_20261202/audit.md). |

## Qualifications that must remain visible

1. **An arbitrary supplied solution has a narrower interface.** `CIRPositiveUniqueness.Solution` requires a positive continuous version adapted to the Brownian natural augmentation and actual raw L2 diffusion classes on every finite horizon. The canonical construction proves these properties, so they are not extra assumptions on the constructed paper model. However, a general adapter from every independently supplied arbitrary-filtration, merely local-L2 solution has not been established. The L2 class entails finite expected diffusion energy; it should not be described as having no integrability input. See [the definition](ItoPort/CIRPositiveUniqueness.lean) and [the transport](ItoPort/CIRControlRealization.lean).

2. **Some proof routes differ.** Branched, mirror and four-threshold renewal endpoints start at their regeneration states. Arbitrary positive initial-state gain is separately proved through calibrated Itô identities and charged label initialization. There is no claim here that each of these families has the paper's literal hold-until-first-hit delayed-renewal assembly. The periodic/path family does have a genuine entry segment. Physical regret likewise combines a normalized scaling corollary with a separate actual physical-control transport theorem.

3. **The Discussion is only partly formalized.** [InverseGammaDensity](ItoPort/InverseGammaDensity.lean) proves normalization, mean, flux and density/scale identities. It does not prove existence or an invariant-law theorem for the GARCH SDE cited in the manuscript. The cited squared-Bessel representation is not separately formalized; the CIR construction uses another route. Neither omission is an unproved premise of the principal CIR control consumers.

4. **Illustrative calculations and programs are separate.** The non-certified illustrative columns in Supplement S2, all plotted coordinates and global optimality over the full plotted premium range are not included in the kernel-verification claim. Numerical root-finding and plotting programs are not proved correct. The newer Lean interval cover is not a literal replay of the Python partition.

5. **Expected and almost-sure claims differ.** The reviewed switching-frequency and renewal endpoints state expected limits. They must not be advertised as almost-sure frequency theorems.

## Reproduction and documentation findings

- The main package has **158 imported audited modules: 157 submodules plus its aggregate root**. Earlier prose calling this 157 modules was corrected in current documentation. Declaration/theorem counts were unaffected.
- Two current coverage rows and a status timestamp retained “aggregate pending” after the successful aggregate run. The current map and machine-readable inventory now say aggregate verified; historical records are left historical.
- The legacy main validator can leave an old PASSED report if Lake is absent before it initializes a new report. Its port counterpart correctly initializes first. The separate public wrapper records RUNNING before preflight, invalidates the generated package reports before a full run and treats any failed subprocess as failure.
- The original port validator checks the installed mathlib commit and tracked cleanliness before building, but does not check every installed Git dependency or all dependency state after building. All installed dependencies were independently checked at review time. The public wrapper checks every manifest-pinned Git dependency before and after validation, including untracked Lean/configuration files. These are reproduction hardening findings, not evidence of an invalid proof in the checked snapshot.

The detailed reviews are bounded source inspections and did not themselves rebuild Lean. Public-bundle build/audit results are recorded separately, so source correspondence, kernel acceptance, historical artifact identity and fresh reproduction are not conflated.

## Source identity and limits

The target is the named v6.4.3 submission and mathematical supplement in [source-baseline.json](source-baseline.json). The anonymous source was also hash-checked. The original successful port audit is dated 2026-12-01T14:02:50.695420+00:00. This review does not change that audit into a later build.

No literature novelty, economic validity, university submission, external peer review, or universal stochastic-library completeness is claimed. The authoritative statements are the Lean theorem types with all their hypotheses; the report explains how the inspected final constructors discharge the abstract helper assumptions.
