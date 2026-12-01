# Independent read-only audit: proof trust and manuscript completion scope

Date: 2026-12-02. Repository: `[source bundle root]`.

This review inspected sources, manifests, stored audit logs, reports and the current v6.4.3 main/supplement sources. No build was run and no repository source/configuration was edited. The only written artifact is this report. It is an independent source/record consistency review, not independent replay of kernel elaboration or an external mathematical peer review.

## Result

No evidence of a false axiom, sorry, native-decision trust escape, declaration-selection omission, or stale source-to-report mismatch was found in the audited current tree. The stored successful audit is internally consistent with the current proof sources. There are reproducibility/reporting hardening issues, small documentation inconsistencies, and explicit manuscript claims outside the 48-item completion scope. Those distinctions should remain visible in a public package.

## 1. Evidence checked now

- `ito_port/validation/report.json` is `PASSED`, finished `2026-12-01T14:02:50.695420+00:00`; its SHA-256 is `d6a1ee19d2cf69bd92b5c0b15af69955fb5516d9e0f8dea4899c56fa203f3745`, matching README and mapping.
- Independently recomputed the validator's 862-file snapshot: zero differences from `sha256_after`. All three v6.4.3 TeX hashes match `source-baseline.json`; main-package baseline source/config comparison also passes.
- All five stored step-log hashes match the report: Lean version, mathlib commit, mathlib clean check, build, axiom audit. Re-parsing the actual axiom log returns exactly 685 port modules, 43,226 declarations, 35,655 theorem declarations, and 561 required APIs.
- The port log contains 5,134 declarations whose names start `_private.`; the main log contains 165. The union of the axiom names emitted for both projects is exactly `{propext, Classical.choice, Quot.sound}`.
- The main audit has 4,222 declarations and 3,616 theorem declarations. It emits **158 modules: `Switching` plus 157 `Switching.*` submodules**. The prose's “157 modules” excludes the root aggregator and should say so.
- All nine Git dependencies in each package's manifest were independently checked against installed HEAD and `git status --porcelain --untracked-files=normal`: every HEAD matches and all current worktrees are clean. This extends the existing validator's mathlib-only check, but is a current observation rather than a historical before/after dependency attestation.
- Comment/string-stripped scan of 841 proof `.lean` files under the five proof roots found no executable occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `run_cmd`, `run_elab`, `addDecl`, or `addAndCompile`. The two audit modules' intentional `run_cmd` blocks were separately read.
- Vendored provenance consistency check passes: 72 vendored source files, 25 unchanged and 47 modified, plus ten recorded derived local proof files. All current ported hashes and required modification notices match the provenance file.

## 2. Declaration and axiom audit design

`formalization/ito_port/Audit.lean:25–53` uses `env.getModuleIdxFor?` and the originating module name rather than declaration namespaces. `env.constants.toList` therefore includes private and generated declarations, including Brownian APIs under `ProbabilityTheory`. Each selected declaration is passed to `collectAxioms`; every transitive axiom outside the three-name allowlist raises an error. Required APIs must exist and originate in audited modules (`Audit.lean:616–627`).

`formalization/ito_port/validate.py:698–714` derives expected modules from every snapshotted port `.lean` source, rejects other module prefixes, and exempts only the configuration and audit modules. `validate.py:896–939` requires exact module/API sets, unique markers, a single final summary, and counts matching emitted declaration records. Thus a new unimported source or namespace change does not silently escape the present port audit.

The main audit implements the same module-origin/transitive-axiom selection (`formalization/lean/Audit.lean:15–35`). Its standalone validator checks that every `Switching` source module appears (`formalization/lean/validate.py:94–113`); the port additionally verifies that all main `.lean` sources belong to the stored baseline (`ito_port/validate.py:717–746`).

**Trust interpretation:** a selected theorem importing a result proved with `sorryAx`, a user axiom, or a native-evaluation trust axiom would inherit that axiom and fail this audit. This is stronger than a text search. It does not claim every unused mathlib declaration was audited. Normal tactic computation that emits kernel-checkable proof terms is not a native-decision trust escape. The observed source/log evidence gives no sign of an unsafe bypass. Compiled dependencies, the Lean executable/kernel and ordinary Lake cache validity remain part of the execution trust model; this review did not independently rebuild them.

Circular proof aliases do not create a proof through ordinary Lean elaboration/kernel checking. No explicit custom axiom or unsafe declaration was found. A mathematically inappropriate but explicit hypothesis, a vacuous quantified type, or a renamed weaker statement remains a semantic-review concern; the axiom audit alone cannot decide that. This review did not re-prove or exhaustively re-review every final consumer's mathematical assumptions.

## 3. Reproducibility/reporting hardening findings

### R1 — Standalone main preflight can preserve an old PASSED report

`formalization/lean/validate.py:39–46` returns if Lake cannot be found **before** resetting `validation/report.json` at lines 48–57. Therefore a missing-Lake invocation can leave a pre-existing `PASSED` report unchanged despite the comment promising failed-run protection. Once a run reaches the reset, build/audit failures produce FAILED and source changes are checked. The port validator resets its report before input/Lake checks (`ito_port/validate.py:942–974`), so the same hole was not found there. A public outer driver should always create its own RUNNING/FAILED record before any preflight and must not present the preserved main report as a new validation.

### R2 — Installed dependency attestation is narrower than source stability

`ito_port/validate.py:599,620–648` excludes `.lake` from snapshots. `record_environment` checks only mathlib HEAD and its tracked worktree, once before build (`validate.py:879–892`); it does not check the other eight installed Git dependencies, untracked files, or dependency changes after build. Main `validate.py` does not independently validate installed dependency HEADs. The manifests themselves are hashed. This is a reproducibility/race hardening issue, **not evidence of false proofs**: every installed dependency was clean and correctly pinned when independently inspected today. A public wrapper should check all manifest dependencies, including untracked state, before and after build/audit.

### R3 — Stored main PASS is intentionally preserved, not newly replayed

`ito_port/validate.py:717–746` verifies a prior main PASS and its hashes but sets `rerun: false`. Its source baseline is v5.5; the current port manuscript baseline is explicitly the v6.4.3 working tree (`ito_port/source-baseline.json:2–20`). This distinction is honest and useful, but a fresh public reproduction should run the main audit as well as the port audit. Imported main conclusions used by the port still undergo transitive axiom traversal.

### R4 — Provenance checks establish internal consistency, not remote attestation

`ito_port/validate.py:749–815` checks record coverage, current ported hashes and modification notices. It checks the *format* of upstream hashes but does not fetch upstream commits or recompute upstream source hashes. The stored URLs, commit pins and upstream hashes provide a concrete provenance record; this read-only review did not independently fetch those upstream revisions. Do not describe this review as remote upstream-source authentication.

## 4. Current documentation inaccuracies

- `formalization/ito_port/README.md:9` and `MANUSCRIPT_V643.md:6`: replace “157 modules” with “158 audited modules, including the root aggregator (157 proof submodules)” or explicitly label the current number as submodules.
- `MANUSCRIPT_V643.md:37` (N11) and `:83` (V07): “final new aggregate pending” is obsolete; both modules are in the successful 685-module aggregate.
- `validation/manuscript-coverage-v643.json:280,1850`: same obsolete N11/V07 text; `:1924` still calls the background scalar-density aggregate pending; `:1939` still says the whole aggregate is pending. Its top-level `new_whole_aggregate.status` and all 48 item `status` fields already correctly say PASSED/aggregate_verified.
- That JSON retains 27 `target_status: target_pass_frozen_aggregate_pending` entries. They can be retained as historical pre-aggregate status only if explicitly named/labeled historical, rather than read as current status. The legend at `:20` currently describes them in the present tense.
- `validation/required-apis-round3.json:10` says “Whole aggregate remains pending”; all 360 `frozen_api_metadata` records retain `owner_target_PASS_frozen; aggregate_pending` (first at `:382`). This is historical target-stage metadata underneath a current PASSED top-level aggregate; make the historical scope explicit or update a public derivative.
- The machine coverage file still points to an ephemeral source-review path (`:1938`). The report content is archived as `documentation_history/round3-semantic-review-log.md`; public readers should receive a real relative link or an explicitly historical reference.

These are publication/reporting corrections, not failed theorem checks. Declaration counts must remain “theorem declarations,” not “independent mathematical results” or a completion percentage: generated equations/private artifacts materially contribute to the count.

## 5. Independent manuscript-scope inventory outside the mapped 48

All numbered statement/example environments in the main and supplement are represented by N01–N20. The 48 items also include 20 model/support/proof-route groups and eight numerical groups. I did not identify an omitted numbered main/supplement result. That is not equivalent to every literal mathematical or numerical sentence being encoded.

| Literal manuscript content | Current formal scope and exact boundary |
|---|---|
| Main `draft/paper_switching_frequency_v6.4.3_submission.tex:1174–1180`: general positive recurrent-density ratio `P/q=1/(1-M)`, increasing truncated mean and ordered pair zeros. | Outside the 48 numbered/group items, separately in background. `ItoPort/RecurrentDensityGeometry.lean:22–28,93–125,149–153,185–205` proves the actual scalar formulas under positive continuous mass-one finite-first-moment density, zero-current derivative and entrance-flux conditions. Its header `:8–15` explicitly does not infer process recurrence, finite pair areas, boundary localization or a new control theorem. |
| Main `:1180–1182`: GARCH diffusion has an inverse-gamma **stationary law** of mean one and `q(infinity)=0`. | The literal actual-process stationary-law assertion is not formalized here. `ItoPort/InverseGammaDensity.lean:12–17` expressly says analytic stationary-density certificate, not SDE existence/invariance. It proves density normalization, first moment, zero-current flux ODE and boundary limits; `:181–184` identifies `(sigma^2/2)x^2 f`. There is no GARCH process construction or transition/semigroup invariance theorem in this module. Correct public phrasing: inverse-gamma density/flux identities checked; cited GARCH process-invariance fact outside coverage. This is a real coverage boundary, not an error in the cited mathematical claim. |
| Supplement `draft/paper_switching_frequency_v6.4.3_supplement.tex:81–86`: CIR representation in law by a time-changed squared Bessel process. | Explicitly cited alternative proof route, outside formal coverage. Direct CIR positivity/uniqueness/Markov conclusions are mapped U02; their proof does not establish this separate representation theorem. Coverage JSON `:1918–1920` records this exclusion. |
| Supplement `:324–339`: illustrative numerical table columns and logarithmic length evaluations. | Text itself distinguishes certified `bar c`/`Lambda` from illustrations. Values not covered by a mapped rounding claim here: W=2.2326/1.8962; size bounds 1.3196/1.4184; finite-log bounds 1.1173/1.3564; log length inequalities K<3.27/K<7.23. These can be checked numerically separately, but should not inherit a kernel-certified label from V01/V02. Sent to root for numerical cross-check. |
| Main `:1129–1158` Figure 2, especially sample coordinates `:1140–1145`; supplement `:912–913`. | Actual contact, slope jump and local branches are mapped. Entire plotted range approximately eta* +/-0.001 and all 84 printed sample coordinates are expressly illustrative; no whole-range certification is asserted by this mapping. A prior numerical reproduction is distinct from a Lean enclosure/range theorem. |
| Main `:154–193`; supplement `:916–936`; source citations and computation implementation descriptions. | Literature comparison/originality, remote-release contents, exact historical precision/term-count/program behavior, and implementation correctness are not consequences of kernel proofs of their mathematical outputs. These are independent factual/reproducibility checks. |

The main Discussion's mixed-cost cycle inequality is **already mapped U14**, not a missing group. The exact all-strategy mixed-cost inactivity threshold is expressly left open (main `:1171–1172`; supplement `:319–321`). Multi-level simultaneous deletion and dependence of the adjacent endpoint on variance law/premium are explicitly future work (main `:1184–1188`). Do not treat them as proved completion targets or as accidental gaps in the currently stated theorems.

No claims of arbitrary-menu global optimizer existence, zero-cost attained control, almost-sure frequency, or different-probability-basis value invariance should be inferred from the expected-average supplied-basis results.

## 6. Public package notes

- Retain `THIRD_PARTY.json`, all three `third_party/*/LICENSE` files, original source copyright/license headers and modification notices. Current source pins/licenses are recorded at `THIRD_PARTY.json:4–22`; local hashes/notices have been checked.
- No root license for the author's own code was found at the repository root or either formalization package root. Preserve third-party licenses independently; a reusable public release should state the author's chosen license rather than silently imply upstream Apache terms cover every original file. This report does not choose that license.
- Package reproducible sources, manifests, toolchain pins, baseline hashes and chosen reports. Exclude `.lake`, cached `.olean`/native binaries, temporary reports, `__pycache__`, unrelated private research drafts/data and `/tmp` paths. Keep historical reports/maps only in an explicitly marked archive so their old gaps do not look current.
- Baselines hash three v6.4.3 TeX files and historical main v5.5 sources. A public layout must either retain the expected relative manuscript paths or provide a deliberate packaging wrapper with a reviewed source-identity map; do not silently change preserved proof/config hashes to make a relocated package appear identical.
- Public validation must distinguish a newly replayed build/audit from this independent read-only consistency review and from the historical PASS report.

## 7. Limits of this review

No full build, lean4checker replay, numerical-program execution, PDF render review, remote upstream provenance fetch or complete semantic audit of all theorem hypotheses was performed. No evidence found is not a formal guarantee against malicious compiler/kernel artifacts or hidden semantic weakening. The parent is arranging fresh aggregate replay and independent theorem/numerical reviews; those results should be recorded separately.
