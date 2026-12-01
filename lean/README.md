# Lean formalization of the v6.4.3 thesis

This folder contains the Lean sources for *Optimal Switching among Leverage Levels: From Pairs to Menus*, the exact manuscript sources used for comparison, dependency pins, third-party notices and an independent internal correspondence review. It is self-contained apart from the pinned Lean toolchain and Git dependencies downloaded during preparation.

The principal CIR control results are connected to an explicitly constructed strong CIR process, actual stopping-time policies and the full long-run expected-liminf value. The [independent review](formalization/ito_port/INDEPENDENT_REVIEW_V643.md) found no confirmed circular final assumptions or materially stronger undisclosed hypotheses in the inspected theorem chains. This is an agent-assisted internal review, not external peer review.

## Start here

- [Independent review and qualifications](formalization/ito_port/INDEPENDENT_REVIEW_V643.md)
- [Theorem-by-theorem manuscript map](formalization/ito_port/MANUSCRIPT_V643.md)
- [Named v6.4.3 manuscript source](draft/paper_switching_frequency_v6.4.3_submission.tex) and [mathematical supplement](draft/paper_switching_frequency_v6.4.3_supplement.tex)
- [Machine-readable coverage](review/coverage.json) and [required theorem APIs](review/required-apis.json)
- [Source provenance](PROVENANCE.json) and [third-party notices](THIRD_PARTY_NOTICES.md)
- [Archived source-workspace audits](reference/README.md)

The source-workspace checkpoint audited 685 port-origin modules, 43,226 declarations, 35,655 theorem declarations and 561 required APIs. The main package has 158 audited modules, including its aggregate root, 4,222 declarations and 3,616 theorem declarations. Private and generated declarations are included. These counts are not counts of independent paper results or a percentage of the thesis.

## Reproduce

Requirements: Python 3.10 or newer, Git, and [elan](https://github.com/leanprover/elan) with its executables on PATH (or in `~/.elan/bin`). The `lean-toolchain` files select Lean 4.34.0; both manifests pin mathlib to `5ed2965256430c3649e86755f9576b54eca72435`. The numerical Python dependencies of the parent repository are not needed for this folder.

From this folder:

```sh
# Check the complete published file inventory without Lean or network access.
python3 verify.py --check-files

# First run: fetch exactly the pinned dependencies and mathlib caches, then verify.
python3 verify.py --prepare

# Later runs: use the installed pinned dependencies and replay both audits.
python3 verify.py
```

Preparation does not call `lake update` or choose newer dependency revisions. A full run checks the immutable bundle inventory, verifies every installed Git dependency, reruns the main package build and axiom audit, and then reruns the port build and axiom audit. Dependency and source checks run again afterward. Only `propext`, `Classical.choice` and `Quot.sound` are allowed in the audited transitive axiom dependencies; `sorryAx` and additional axioms cause failure.

Generated results and logs are written under `validation/` and each package's `validation/` directory. They are ignored by Git. Use the new run's exit status and report, not an archived PASS, to assess reproduction. Build time and memory depend on the machine and available caches; the large exact numerical certificates can require substantial memory. The toolchain and dependency caches are not included in this publication.

## Publication validation

The [packaged run](reference/public-validation-20261202.json) passed both main and port builds and fresh transitive axiom audits on 2026-12-02 (Asia/Seoul). All 18 dependency references passed checks before and after. This was an incremental build using existing pinned dependency/build caches, not a cold or network-bootstrap test. The [archive note](reference/README.md) records this boundary and the exact input inventory.

The public wrapper also passed 16 adversarial tests covering changed/unlisted files, dependency drift, hidden source changes, stale reports and exact-revision Git preparation. Run them with `python3 -m unittest discover -s tests -v`. The parent numerical archive checksum check and two decimal-bound tests passed; numerical programs and reference records were not changed.

## Scope

The map contains 48 reviewed claim groups: 20 numbered statements including the example, 20 supporting/model groups and eight numerical groups. It covers the principal numbered control results, including the actual CIR foundation, general C1,1 verification, inactivity, small-cost adjacent reduction, canonical deletion and transverse contact. Numerical claims include the full Proposition 4.3 cost interval through 0.085 and separate certificates for the improving cycle's **1.6739 bp** and full-optimum deletion loss of **1.6952 bp**.

The following boundaries matter:

- The constructed strong solution uses the supplied Brownian filtration. Identifying an independently supplied solution currently uses an augmented-natural-filtration, finite-horizon raw-L2 interface; there is no unrestricted local-L2 solution adapter.
- Some arbitrary-initial-state gains are proved with calibrated Itô identities rather than the manuscript's particular delayed-renewal initialization. This is a difference in proof route, not an identified failure of the value conclusion.
- The Discussion's inverse-Gamma density/flux identities are checked; a GARCH process existence/invariant-law theorem and the cited squared-Bessel representation are not formalized.
- Illustrative supplementary table columns, the entire plotted range, plotting/root-finding program correctness, literature and originality are outside this verification claim. Expected frequency limits must not be described as almost-sure limits.

The six detailed reviews distinguish inspected evidence from unreviewed transitive dependencies. Kernel acceptance checks the encoded theorem statements; correspondence to prose remains a separate mathematical review.

## Layout and provenance

`formalization/lean/` contains the analytic core; `formalization/ito_port/` contains the CIR construction, stochastic-control results and vendored probability foundations. The two packages retain their original relative layout and byte-identical proof sources, validators and dependency configuration. `draft/` contains the three v6.4.3 source files and the two v5.5 sources needed to check the preserved analytic-core baseline. Earlier theorem numbering is historical, not the current manuscript map.

The source package preserves all 861 proof/configuration/provenance files listed in `PROVENANCE.json`. Public documentation and the outer `verify.py` wrapper are separate additions. The wrapper addresses reporting and dependency-attestation limitations found during review without silently changing the previously audited proof/configuration snapshot.

The numerical reproduction release in the parent directory remains v6.3.1. This Lean bundle targets manuscript v6.4.3 and does not relabel the earlier numerical release or claim its Python programs have been formally verified.
