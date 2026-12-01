# External probability-library reuse review

Checked 2026-12-01 against the v6.4.3 submission and supplement. This is a
source/API compatibility review, not an independent upstream kernel audit.
Existing vendored files and dependency pins are preserved.

## Decision

Continue using the already integrated MathFin/BrownianMotion stochastic
integral foundation and pinned mathlib. Reuse mathlib's independence,
integration, beta-integral, and genuine regularized-hypergeometric APIs for
the remaining claims. Prove the CIR-specific occupation, general C1,1,
renewal, and numerical-certificate connections locally. Do not change the
toolchain merely to import a theorem whose hypotheses still require the
missing CIR construction.

## Checked sources and boundaries

| Source | Exact revision checked | Relevant result and compatibility |
|---|---|---|
| Existing MathFin vendor | `3559d7afc6f708f03dca11a4f36fd8894f06f166` | Existing stochastic integration/Itô dependency; preserved by the local source-baseline audit. |
| Existing BrownianMotion vendor | `314f04a34ff75e18fd383917ae7fe7d77beb1b6f` | Existing Brownian construction dependency; preserved by the local source-baseline audit. |
| [MathFin current source](https://github.com/formal-applied-math/formal-mathfin/tree/f8477b531700eee29b1f16cc1922bed3bd6b447c) | `f8477b531700eee29b1f16cc1922bed3bd6b447c` (2026-11-28) | Lean 4.35.0, mathlib `e91b128082cc221d6432a6a5aadcd3243af8e76c`; our port is Lean 4.34.0, mathlib `5ed2965256430c3649e86755f9576b54eca72435`. Apache 2.0. |
| [MarkovProcess current source](https://github.com/scottnarmstrong/MarkovProcess/tree/2486404169c10c774164626503aba4ed7c1f0da5) | `2486404169c10c774164626503aba4ed7c1f0da5` (2026-11-04) | Lean 4.35.0. Its checked stopping-restart source carries the Apache 2.0 header. No source was copied into the audited port. |

### MathFin

The actual declaration in
[`ItoFormulaAdaptedProcess.lean`](https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Probability/Brownian/Ito/ItoFormulaAdaptedProcess.lean)
assumes derivatives `f_t`, `f_x`, `f_xx` everywhere and their joint continuity.
`ito_formula_adapted_unbounded_process` removes global boundedness, but it
does not remove C2 regularity or supply the arbitrary-null occupation step
needed for the manuscript's locally C1,1 biases. The time-independent
`ito_formula_adapted_unbounded_C2_process` has the same regularity boundary.
The localized implementation also uses classical smooth derivatives.
The checked adapted-process theorem uses the Brownian natural filtration for
coefficient adaptation (and its augmentation for local martingales); it does
not by itself replace our lift to an arbitrary supplied Brownian filtration.

[`CIRSquaredOU.lean`](https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Models/Rates/CIRSquaredOU.lean)
computes moments of a sum of two squared OU fluctuations at the Feller
borderline. Its documentation explicitly says the CIR SDE identification
is not proved. It therefore cannot replace our arbitrary-F>1 actual CIR
solution or its occupation/restart obligations. `CIRRiccati` is an affine
Riccati calculation, not a replacement CIR path construction.

The current tree has discrete Markov-path-space strong-Markov machinery;
that discrete-time result does not directly identify continuous CIR
restarts. No renewal-reward or local-time/occupation-density module was
located in the checked tree. This is a scoped source search, not a claim
that every conceivable route through the repository has been excluded.

### MarkovProcess

The checked implementation in
[`FellerStoppingRestart.lean`](https://github.com/scottnarmstrong/MarkovProcess/blob/2486404169c10c774164626503aba4ed7c1f0da5/MarkovProcess/Trajectory/FellerStoppingRestart.lean)
proves event-restricted restart for the continuous path law constructed
from a conservative Feller kernel semigroup, with Kolmogorov regularity,
on its raw canonical filtration. It approximates finite stopping times by
dyadic ceilings and identifies future marginals. The consumer guide also
names a possibly-infinite stopping-time extension on the finite-time event.

This is a genuine potentially reusable theorem, but using it for the
current CIR requires constructing its transition kernels, proving their
Feller/regularity properties, identifying the constructed path law with
our supplied-basis CIR, and transferring the required filtration facts.
None of those hypotheses is discharged by the external theorem itself.
For the present remaining proof, direct CIR/Brownian restart is the chosen
route; the external dyadic-ceiling strategy remains a useful reference.
This review does not claim an upstream build or axiom audit was performed.

### BrownianMotion current source

The current head checked is `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`
(2026-11-05), using Lean `4.36.0-rc2`. Its recursive source tree contained
Brownian construction and stopping-time auxiliaries but no dedicated
strong-Markov, renewal, occupation-density, or Itô-formula implementation
matching the remaining needs. The existing older compatible construction
remains in place; the newer toolchain is not imported.

### Immediate reuse in the pinned mathlib

The pinned source already provides `iIndepFun.indepFun_sum_range_succ`,
`IndepFun.integral_fun_mul_eq_mul_integral`, `IdentDistrib.integral_eq`,
Tonelli/DCT/monotone convergence, and `ENNReal.tsum_set_one`. These support
an elementary expected renewal-count proof and marked reward factorization
without assuming the desired count limit or Wald identity.

For Lemma S2.1, `Complex.betaIntegral_eval_nat_add_one_right` and
`Complex.regularizedHGFun` are actual library objects. The local work aims
to identify the paper's beta integral and convergent series with those
objects, alongside all-order derivative positivity. Their availability is
not itself evidence that the final paper identity has been proved; the
completed APIs and aggregate audit must establish that separately.

## Acceptance rules for further borrowing

Record the exact revision/license, copy only a necessary dependency closure,
preserve attribution, and compile against the existing pins where feasible.
Inspect the final theorem's assumptions and `#print axioms`; a README claim
or a similarly named theorem is insufficient. Report desired conclusions
that remain inputs, and distinguish a source review from a compiled local
integration. No new external source was vendored during this review.

## Local completion after the review

The subsequent local work completed the actual CIR strong-Markov/restart, Gamma invariance, Green occupation, C1,1 verification, marked renewal, and numerical consumer bridges. The pinned mathlib beta/hypergeometric APIs were used to prove the genuine all-order and convergent-series representation in `ThetaAllDerivatives` and `ThetaHypergeometric`. These are local compiled proof results; the upstream comparison above remains a source review only. The final aggregate report is [archived validation record](../../reference/port-report-20261201.json), completed at `2026-12-01T14:02:50.695420+00:00`. Existing vendor sources and pins remain unchanged.
