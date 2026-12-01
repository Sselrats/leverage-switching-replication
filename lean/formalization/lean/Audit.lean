import Switching
import Lean.Util.CollectAxioms

/-!
Audit the transitive axiom dependencies of EVERY declaration originating in
a `Switching` module, including private definitions and generated declarations.
The only permitted axioms are Lean's standard classical foundations.
In particular, this rejects `sorryAx`, custom mathematical axioms, and the
native evaluation trust axiom. Mathematical hypotheses remain visible in
the theorem types; they are not axioms and must be reviewed separately.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for moduleName in env.header.moduleNames do
    if Name.isPrefixOf `Switching moduleName then
      logInfo m!"AUDIT_MODULE {moduleName}"
  let names := env.constants.toList.map Prod.fst |>.filter (fun name =>
    match env.getModuleIdxFor? name with
    | some idx => Name.isPrefixOf `Switching env.header.moduleNames[idx.toNat]!
    | none => false) |>.toArray.qsort Name.lt
  if names.isEmpty then
    throwError "No Switching declarations were loaded; audit would be empty."
  let mut theoremCount : Nat := 0
  for name in names do
    if let some (.thmInfo _) := env.find? name then
      theoremCount := theoremCount + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unapproved axiom {ax} used by {name}"
    logInfo m!"AXIOMS {name}: {axioms}"
  logInfo m!"AUDIT_OK declarations={names.size} theorems={theoremCount}"
