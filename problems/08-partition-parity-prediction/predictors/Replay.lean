import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := `Prediction.PeriodicLoss },{ module := `Prediction.FilterExample }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if [`PathRatio, `FiveTerm, `Cutoff, `ParkinShanks, `Prediction].any (·.isPrefixOf mod) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`PartitionFilter.width,
    `PartitionFilter.window,
    `PartitionFilter.factor,
    `PartitionFilter.encoding,
    `PartitionFilter.certified,
    `PartitionFilter.lookup,
    `PartitionFilter.filtered,
    `PartitionFilter.Example.valid,
    `PartitionFilter.Example.all_bits,
    `PartitionFilter.Example.all_filters,
    `PartitionFilter.mono,
    `PartitionFilter.periodic_bound,
    `PartitionFilter.delayed_append,
    `PartitionFilter.shifted,
    `PartitionFilter.filter_loss] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay from Std complete ({decls.size} input declarations)."
