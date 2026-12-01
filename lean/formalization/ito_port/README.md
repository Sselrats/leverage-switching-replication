# Actual CIR stochastic control — manuscript v6.4.3

Independent correspondence review (2026-12-02): [findings and exact scope](INDEPENDENT_REVIEW_V643.md). This separately examines strengthened/circular hypotheses and records qualifications; build success alone does not establish manuscript equivalence.

Lean 4.34.0 and mathlib `5ed2965256430c3649e86755f9576b54eca72435` remain pinned.
The reviewed manuscript is the named v6.4.3 submission and mathematical supplement, identified in [source-baseline.json](source-baseline.json). The manuscript was not edited.

## Integrated validation — 2026-12-01

The aggregate warning-fatal build and module-origin transitive axiom audit **PASSED** at **2026-12-01T14:02:50.695420+00:00**: **685 port modules / 43,226 declarations / 35,655 theorem declarations / 561 required APIs**.
The preserved main package has 158 modules (157 submodules plus the aggregate root) / 4,222 declarations / 3,616 theorem declarations.
All 253 pre-existing port proof sources, the main proof sources, manuscript sources, vendor sources, and dependency pins were preserved. Build-time source and manuscript stability are `UNCHANGED`.
The audit includes private and generated declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`; it rejects `sorryAx` and additional axioms.

[Archived source validation report](../../reference/port-report-20261201.json), original unredacted SHA-256 `d6a1ee19d2cf69bd92b5c0b15af69955fb5516d9e0f8dea4899c56fa203f3745`.
Historical source run: `2026-12-01T14:01:07.254985+00:00`–`2026-12-01T14:02:50.695420+00:00`. Declaration counts measure proof artifacts, not percentages of the paper.

## Mathematical coverage

The [current manuscript map](MANUSCRIPT_V643.md) records all 48 reviewed mathematical claim groups: 20 numbered items including the example, 20 supporting/model/proof-route groups, and 8 numerical groups. Each group now has a concrete verified consumer; this is a scoped inventory, not a claim about every sentence or every alternative proof route.

- Actual positive CIR construction, supplied-filtration Brownian restart and strong Markov identities, Gamma invariant law, genuine Green occupation and first-hit means.
- General positive-domain C1,1 verification and comparison; full indexed-policy control values, attainment, small-cost limits, deletion and transverse contact results.
- Literal original-policy cycles: joint iid marked returns, stopped-past measurability, genuine reward/variation/count integrability, unfinished-cycle bounds and deterministic-horizon expected renewal rewards. Positive and entrance-boundary cases are covered where the manuscript uses them.
- Full Proposition 4.3 cost cover through 0.085, certified explicit adjacent intervals, actual canonical numerical rows and strict printed rounding intervals.
- The improving-cycle increment near **1.6739 bp** is distinct from the full-optimum deletion loss near **1.6952 bp**. Both refer to actual policies/control values, with separate kernel certificates.

The final stochastic wrappers use the same supplied filtration and actual CIR solution. The model requires F>1 and positive initial state, a probability measure, an almost-everywhere continuous filtered Brownian driver, and measurable null sets included at time zero. Every theorem retains its explicit analytic/menu/threshold hypotheses. Positive intervention indices are charged, including simultaneous and time-zero interventions. Expected-frequency/renewal conclusions are expected limits unless an almost-sure statement is explicitly declared.

## Reproduction and provenance

Use the public bundle wrapper from the bundle root:

```sh
python3 verify.py --prepare
```

The script checks source/manuscript provenance, performs `lake --wfail build`, audits every project/vendor-origin declaration, verifies required consumer APIs, and checks before/after source hashes. It preserves the separately audited main package.

[External reuse analysis](EXTERNAL_REUSE_V643.md) records the checked upstream pins, compatibility constraints, and why current dependencies were retained. External stochastic foundations are credited and audited; missing CIR-specific restart/occupation/control bridges were proved in this port.

[Machine-readable coverage](../../review/coverage.json) and [required APIs](../../review/required-apis.json) record exact final consumers. Use the [public reproduction entry point](../../README.md) to regenerate both package audits.

Kernel validation checks the encoded statements and their axiom dependencies. The manuscript correspondence was separately reviewed internally; literature originality, economic interpretation, external peer review, and the executable plotting/root-finding programs are outside this completion claim. The Discussion extension establishes density/scale geometry and the inverse-Gamma identities; it does not assert a newly constructed GARCH SDE. Alternative cited special-function proof routes are not counted as separate unfinished claims.
