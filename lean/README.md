# Lean formalization for manuscript v6.5

The [v6.5 manuscript-to-Lean guide](review/MANUSCRIPT_V65.md) links the six editorial corrections to their proof sources and records the pagination change to Theorem 3.1. The v6.5 manuscript uses the proof packages and dependency pins published for v6.4.4. The [v6.5 verification report](reference/frequency-v65-public-validation.json) records a new kernel replay and axiom audit of the frequency extension.

Proposition 2.2 and Corollary 4.2 give limits for the expected number of charged switches per unit time. Supplement S1 gives the almost-sure limits for the same attaining policies.

| Policy | Cost range and result | Lean proof |
| --- | --- | --- |
| Optimal pair | At each positive cost below the extended critical cost, the expected and almost-sure rates both equal $2/J(u,w)$, where $J(u,w)$ is the mean round-trip time. | [Pair theorem](formalization/frequency_v644/FrequencyV644/OptimalPair.lean) |
| Optimal adjacent policy | At each cost in Theorem 4.1’s small-cost interval, both rates equal the sum of the individual band rates. The full count includes the finite initial adjustment. | [Adjacent theorem](formalization/frequency_v644/FrequencyV644/AdjacentAlmostSureFrequency.lean) · [Pathwise count identity](formalization/frequency_v644/FrequencyV644/AdjacentPathCount.lean) |

Each probability-one assertion fixes the cost, positive initial variance and initial label. The proofs apply to the constructed CIR process over all real time horizons. The extension adds nine modules including its aggregate, with 77 declarations and 52 theorem declarations. [Extension guide](formalization/frequency_v644/README.md) · [v6.4.4 source provenance](PROVENANCE_V644.json) · [v6.4.4 verification report](reference/frequency-v644-public-validation.json)

The [final v6.5 manuscript](draft/paper_switching_frequency_v6.5_submission.tex) and [supplement](draft/paper_switching_frequency_v6.5_supplement.tex) cite the immutable proof release. [Source provenance and hashes](PROVENANCE_V65.json)

## Reproduce

Use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan). The toolchain is Lean 4.34.0. From this directory run

```sh
python3 verify.py --check-files
python3 verify.py --prepare
python3 formalization/frequency_v644/verify.py
```

The first command checks the published file inventory. The second fetches pinned dependencies and runs the analytic-core and CIR-port checks. On a prepared checkout, use `python3 verify.py` to replay the base checks. The third command builds the frequency extension, replays its declarations with Lean’s kernel and audits their transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Generated reports and logs are under `validation/`.

## Base proofs and scope

The base packages cover the constructed strong CIR process, switching at stopping times and optimization of long-run expected growth. For an arbitrary supplied CIR solution, the identification theorem uses the finite-horizon raw-`L²` interface. For the GARCH discussion, Lean checks the inverse-Gamma density and flux identities. GARCH process existence and its invariant law, illustrative numerical columns, plots, Python-program correctness and novelty are outside the verified scope. The numerical replication can be run separately from the [v6.3.1 release](https://github.com/Sselrats/leverage-switching-replication/releases/tag/v6.3.1).

- [v6.4.3 theorem-by-theorem map](formalization/ito_port/MANUSCRIPT_V643.md) and [independent internal correspondence review](formalization/ito_port/INDEPENDENT_REVIEW_V643.md)
- [Base coverage](review/coverage.json), [required APIs](review/required-apis.json), [provenance](PROVENANCE.json) and [third-party notices](THIRD_PARTY_NOTICES.md)
- [Archived base audits](reference/README.md) and [public base-package validation](reference/public-validation-20261202.json)
- [Original v6.4.3 publication](https://github.com/Sselrats/leverage-switching-replication/tree/3ee6bb4f7a8cae226589ea7d9543be8d22f189cf/lean)
