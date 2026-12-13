import Lean.Replay
open Lean

/-- Kernel replay in two processes to free memory after checking ParityRun against Std.
    Include generated helpers, not just named theorem statements. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let bitsOnly := args == ["bits"]
  let ours (mod : Name) : Bool := [`PathRatio, `FiveTerm, `Cutoff].any (·.isPrefixOf mod)
  unless bitsOnly || args == ["rest"] do
    throw (IO.userError "Run scripts/formal.sh to check both stages.")
  let base ← importModules #[{ module := if bitsOnly then `Std else `Cutoff.ParityRun }] {}
  let full ← importModules #[{ module := `Research }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if ours mod && ((mod == `Cutoff.ParityRun) == bitsOnly) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in [`PathRatio.extrema_exist, `PathRatio.extremal_ratio, `PathRatio.extremal_attained,
               `PathRatio.runner_bound, `PathRatio.runner_iff, `PathRatio.runner_attained,
               `Partitions.tabulated,
               `Partitions.finite_exact,
               `Partitions.shortlist,
               `Partitions.four_fail,
               `Partitions.power125,
               `Partitions.power49,
               `Partitions.all_twenty,
               `Partitions.five_iff, `Partitions.extra275,
               `Universal.certificate,
               `Universal.witness,
               `Universal.lower_bound,
               `Universal.early_odd,
               `Universal.obstruction,
               `PartitionBits.computed,
               `Universal.parities,
               `Universal.nine_pass,
               `Universal.at_least_ten,
               `DelayProof.large_prime,
               `DelayProof.period,
               `DelayProof.layers239,
               `DelayProof.layers3,
               `DelayProof.choose_index,
               `DelayProof.before,
               `DelayProof.test_iff,
               `DelayProof.at_layer,
               `DelayProof.exact_cube,
               `DelayProof.exact_delay,
               `DelayProof.unbounded,
               `DelayProof.no_cutoff,
               `UniformReturn.simultaneous,
               `UniformReturn.Space.oddExponent,
               `Ordinary.enumeration,
               `Ordinary.leading,
               `Ordinary.examples,
               `Ordinary.reindex,
               `Ordinary.transfer,
               `Ordinary.sieve,
               `Ordinary.bridge,
               `Ordinary.arbitrarily_late,
               `Ordinary.no_cutoff,
               `ShortReturn.certificate,
               `ShortReturn.period,
               `ShortReturn.layers,
               `ShortReturn.shorter,
               `ShortReturn.partition_delay] do
    if ((name == `PartitionBits.computed) != bitsOnly) then continue
    unless checked.contains name do throw (IO.userError s!"Missing {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay complete ({decls.size} input declarations)."
