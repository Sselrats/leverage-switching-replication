# Optimal Switching among Leverage Levels: From Pairs to Menus

This repository accompanies Mugeon Kim’s thesis. The [v6.5 manuscript-to-Lean guide](lean/review/MANUSCRIPT_V65.md) traces six editorial corrections to the existing proofs and identifies the separate page-layout correction to Theorem 3.1. The [Lean package](lean/README.md) also covers the expected and almost-sure switching frequencies of the optimal pair and adjacent policies.

The [frequency extension](lean/formalization/frequency_v644/README.md) gives the theorem statements and verification commands. The [v6.3.1 numerical release](https://github.com/Sselrats/leverage-switching-replication/releases/tag/v6.3.1) reproduces the eight records in Supplement S6.

The final v6.5 sources are available for the [named manuscript](lean/draft/paper_switching_frequency_v6.5_submission.tex), [anonymous manuscript](lean/draft/paper_switching_frequency_v6.5.tex) and [mathematical supplement](lean/draft/paper_switching_frequency_v6.5_supplement.tex). The [release record](lean/PROVENANCE_V65.json) lists their hashes and the public proof commit cited in each file.

## Numerical reproduction

Clone this repository at tag `v6.3.1` or extract the tagged source archive before running any program. An eight-file collection of
reference JSON records is in `reference/`. The Python programs in this archive generate the records from the stated
model inputs.

With Python 3.13, install the numerical dependencies in a virtual environment.
The replay driver and the checksum check use the Python standard library.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python replay.py check
python -m unittest test_decimal_bounds
```

Run any command from the extracted directory:

| Command | Result |
| --- | --- |
| `python replay.py menus` | Exact pair costs and increasing-path enclosures for three finite menus. |
| `python replay.py cycle` | Interval check of the example with an active cycle and inactive pairs. |
| `python replay.py gains` | Four-threshold gain, outer-pair comparison, deletion decision, premium-contact bracket and slope difference, at F = 124/45. |
| `python replay.py adjacent` | Replays the full-menu record first, then certifies both adjacent intervals and the gain difference at 18 bp. |
| `python replay.py transition` | Four interval computations for Proposition 4.3, from positive costs close to zero through 0.085 at F = 2. Allow several minutes. |
| `python replay.py excursions` | Green-integral check of the improving cycle for both an interior contact and an entrance contact. |
| `python replay.py points` | Rounded deletion table, cycle occupations and mean leverages at the premium boundary. |
| `python figure2.py` | CSV of the two tangent-subtracted gain curves in Figure 2, evaluated at the 41 plotted premiums. |

The commands from `menus` through `transition` recompute the outputs, then compare **all** JSON
fields with the archived results except for the top-level Python version and
elapsed or runtime seconds and the two individual runtime fields `cases[*].seconds`
in the adjacent-interval record. The timing fields measure wall-clock time. The comparison reads gzip files as JSON. A difference
stops the run and leaves both files available for inspection. With different
libraries or numerical proposals, an enclosure may be valid yet differ from
the archived one. Run Python with assertions enabled.

The packaged checksums verify file identity. The mathematical acceptance tests
run inside the original programs. The JSON objects in `gains.json` include
`cases.lower`, `cases.nominal`, `nominal_exact_deletion_value` and
`premium_deletion_boundary`. The first-transition records, in execution order,
are `contact.json`, `small_cost.json.gz`, `smoothing.json.gz`, and
`transition.json.gz`. For the zero-fee menu {1, 2, 3} with F = 2 and eta = 3/2, an adjacent
policy attains g123 = gN on the initial interval (0, lambda_nn]. At lambda_nn
a four-threshold policy that uses the direct 1-to-3 switch in each cycle
also attains gN. On (lambda_nn, 0.085] the calibrated four-threshold
policy attains g123 > gN, so every adjacent policy is strictly suboptimal.
The band-touch bracket and transition bracket are recorded separately. The rounded examples use point arithmetic, with separate interval
checks for the two deletion signs and the transverse slope.

The replay stores generated files under `artifacts/` and
`scripts/paper_v11_research/records/`. The reference directory is read-only
from the perspective of the replay driver.

## Decimal interval bounds in v6.3.1

The exact rational endpoints of each interval in `contact.json` and `cycle.json`
are stored in `lo` and `hi`. Version 6.3.1 rounds their decimal displays
outward, using 28 significant digits for `decimal_lo` and `decimal_hi` in
`contact.json` and 50 for the `display` pair in `cycle.json`. In v6.3 these
display fields used nearest rounding. The regression test compares all 180
displayed intervals with their exact rational endpoints.

## Reproduction of v6.3

On 11 November 2026, the programs were run in a fresh CPython 3.13.2
environment on macOS arm64 with the versions pinned in `requirements.txt`.
All eight regenerated records matched their reference data under the
comparison rules above. The checks covered the two adjacent-policy cost
intervals, the gain difference at 18 basis points, the premium deletion
boundary, and the cost transition through 0.085.

The separate point calculations reproduced the rounded deletion table,
the cycle examples and the two mean leverages in Section S6.4. Both curves
from `python figure2.py` matched the coordinates in Figure 2 at all
41 premiums to the precision printed in the TeX source.
