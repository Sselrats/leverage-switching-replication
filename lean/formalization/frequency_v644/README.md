# Almost-sure switching frequencies in v6.4.4

This package extends the [v6.4.3 CIR proofs](../ito_port/MANUSCRIPT_V643.md). The counting process includes every charged intervention at or before the observation horizon, including the finite walk that aligns a prescribed initial label at time zero. Time is measured in the normalized CIR clock used in Proposition 2.2 and Corollary 4.2.

| Result | Proof |
| --- | --- |
| For an active pair, one admissible policy attains the full optimal value. Both its expected count divided by time and its sample-path count divided by time converge to twice the reciprocal mean round-trip time. This covers every positive cost below the extended critical cost. | [Optimal pair](FrequencyV644/OptimalPair.lean) |
| For a finite ordered menu, throughout the positive small-cost interval the named optimal adjacent policy has both rates equal to the sum of the individual band rates. | [Optimal adjacent policy](FrequencyV644/AdjacentAlmostSureFrequency.lean) |
| For arbitrary positive thresholds, the actual alternating hitting policy has the pair's pathwise rate for either initial phase. | [Binary switching count](FrequencyV644/PairBandAlmostSureFrequency.lean) |
| On an aligned continuous path the finite-chain count equals the sum of the per-edge binary counts at every horizon. | [Exact count identity](FrequencyV644/AdjacentPathCount.lean) |

Each almost-sure assertion fixes the cost, deterministic positive initial variance and initial label. In the adjacent theorem the bands can be selected before that initial state and label. Dependence between different bands is allowed. Within one band the first entrance is finite, and successive round-trip durations are independent and identically distributed with positive finite mean. The strong law and monotonicity give the limit at arbitrary real horizons. On each path the opposite initial phase changes the binary count by at most one.

## Reproduction

Use Python 3.10 or newer, Git and elan with the pinned Lean 4.34.0 toolchain. From the root of this public repository run

```sh
python3 lean/verify.py --prepare
python3 lean/formalization/frequency_v644/verify.py
```

The first command prepares the pinned dependencies and mathlib caches for the two base packages and validates both. Once the base packages have been prepared, the second command can be rerun on its own.

The extension verifier checks the public release inventory and compares the Lean sources, audit and package configuration with the hashes from the [original verification record](source-verification.json). It checks the installed Git dependencies and their revisions before and after the Lean commands, builds with warnings treated as errors, and replays each extension module with `leanchecker`. The audit follows transitive dependencies for every extension declaration. It permits `propext`, `Classical.choice` and `Quot.sound`. The verifier requires all seven recorded theorem names, nine modules including the aggregate, 77 declarations and 52 theorems.

The current run writes its result to `lean/validation/frequency-v644/report.json` and places the build, kernel and axiom logs next to it. The [original verification record](source-verification.json) preserves the author's separate check of 874 files in the source workspace. Public reproduction uses the inventory shipped in this repository.
