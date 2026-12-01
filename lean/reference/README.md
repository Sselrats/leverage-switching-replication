# Archived audit records

These are the successful source-workspace audit records supplied before the independent review. Absolute workspace paths in string values are replaced with `$SOURCE_WORKSPACE` and home paths with `<HOME>`; proof source hashes are unchanged. They are historical evidence, not results of a new run. Run `../verify.py` to regenerate both package audits.

Original unredacted report SHA-256:

- `lean`: `5e04907e5acc7a9649e98acacf0b451e25f73ca8c53c237dc92f36dc26cd29da`
- `ito_port`: `d6a1ee19d2cf69bd92b5c0b15af69955fb5516d9e0f8dea4899c56fa203f3745`

## Public bundle reproduction, 2026-12-02 (Asia/Seoul)

The [outer run report](public-validation-20261202.json) records a successful **incremental Lake build with fresh main and port axiom audits**, completed at 2026-12-01T16:23:49.423863+00:00. The [main report](public-main-report-20261202.json) and [port report](public-port-report-20261202.json) contain their source hashes and audit summaries. All 18 installed Git dependency references were checked before and after, and bundle inputs were unchanged.

The run reused the already installed pinned dependencies and copied existing build caches. It was not a cold build, a rebuild of the Lean compiler, or an end-to-end test of downloading dependencies on a new machine. The exact-revision bootstrap was tested against a local Git repository; external network/cache bootstrap was not exercised in this run.

The [input inventory for that run](public-validation-inputs-20261202.json) records its 888 immutable input files. These archive records and the publication-result documentation were added afterward; the final BUNDLE_MANIFEST includes them too. No proof/configuration, validator, dependency pin or manuscript input changed between the successful run and publication. Absolute bundle/home paths in archived report values are redacted. The outer report retains the original unredacted raw-report hashes, so they need not equal hashes of the redacted copies.

The fresh source-workspace reports above are historical inputs; the public-bundle reports are a separate later run. To create a new result on your machine, execute the wrapper rather than treating any archived PASS as your own reproduction.

## v6.4.4 frequency extension

The [public extension run](frequency-v644-public-validation.json) built the extension from source with the existing pinned base-package caches. The kernel replayed all nine extension modules. The transitive axiom audit checked 77 declarations, including 52 theorem declarations, and verified seven required endpoints. All 18 dependency references matched before and after the run. Its [914-file input inventory](https://github.com/Sselrats/leverage-switching-replication/blob/303d83a64a28dfade40d5a6b21ceef4fdc7002bb/lean/BUNDLE_MANIFEST.json) identifies the exact public inputs. The publication report was added after this run.

## Manuscript v6.5 verification

The [v6.5 frequency audit](frequency-v65-public-validation.json) used the [versioned input inventory](https://github.com/Sselrats/leverage-switching-replication/blob/66f1fd113460d140bec418c9497e097e071a4249/lean/BUNDLE_MANIFEST.json). The run reused prepared Lake builds, replayed all nine frequency modules with the kernel, audited 77 declarations including 52 theorems, and checked the 18 dependency checkouts before and after the run. The [editorial proof guide](../review/MANUSCRIPT_V65.md) gives the separate scope and commands for the six corrected passages.
