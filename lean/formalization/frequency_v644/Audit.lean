import FrequencyV644
import Lean.Util.CollectAxioms

/-! Audit every declaration originating in the extension, including generated
and private declarations. Collecting axioms follows dependencies in the base
packages as well. The required public endpoints must belong to this extension. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let isExtension := fun (mod : Name) => (`FrequencyV644).isPrefixOf mod
  let belongs := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => isExtension env.header.moduleNames[idx.toNat]!
    | none => false
  for mod in env.header.moduleNames do
    if isExtension mod then logInfo m!"FREQUENCY_MODULE {mod}"
  let targets : Array Name := #[
    ``ItoPort.AlmostSureCountRate.ae_tendsto_return_div,
    ``ItoPort.AlmostSureCountRate.tendsto_count_div,
    ``ItoPort.PairBandAlmostSureFrequency.count_div_tendsto,
    ``ItoPort.AdjacentPathCount.count_eq_sum,
    ``ItoPort.AdjacentAlmostSureFrequency.initialized_count_div_tendsto,
    ``ItoPort.ActualAlmostSureControlRates.pair_exists_optimal_active_rates,
    ``ItoPort.AdjacentAlmostSureFrequency.exists_cost_interval_optimal_adjacent_rate_ae_driver]
  for name in targets do
    unless belongs name do throwError "Missing extension theorem {name}"
    logInfo m!"FREQUENCY_ENDPOINT {name}"
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if belongs name then
      declarations := declarations + 1
      if let .thmInfo _ := info then theorems := theorems + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} depends on disallowed axiom {ax}"
  logInfo m!"FREQUENCY_AUDIT_OK declarations={declarations} theorems={theorems}"
