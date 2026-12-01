# Preserved analytic core

This is the byte-preserved analytic `Switching` package used by the v6.4.3 stochastic-control port. Its original manuscript baseline is v5.5; those source files are included only to reproduce that historical identity check. Current theorem numbering and semantic coverage are in the [v6.4.3 map](../ito_port/MANUSCRIPT_V643.md) and [independent review](../ito_port/INDEPENDENT_REVIEW_V643.md).

Use the [bundle verification wrapper](../../README.md) to replay both packages. It checks all pinned dependencies, creates fresh run status before preflight, and audits this core before the port. The preserved standalone validator's historical `--prepare` behavior is not the public preparation entry point.

The stored main audit contains 158 modules (157 submodules plus `Switching`), 4,222 declarations and 3,616 theorem declarations. It permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms.
