import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := `Prediction.Optimal }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if [`PathRatio, `FiveTerm, `Cutoff, `ParkinShanks, `Prediction].any (·.isPrefixOf mod) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`PartitionFilter.divisor_power,
    `PartitionFilter.Pent.telescope,
    `PartitionFilter.Pent.step,
    `PartitionFilter.Pent.start,
    `PartitionFilter.Pent.formula,
    `PartitionFilter.Pent.pentagonal,
    `PartitionFilter.Pent.expansion,
    `PartitionFilter.Pent.one_error,
    `PartitionFilter.Pent.obstruction,
    `PartitionFilter.Pent.roots,
    `PartitionFilter.Pent.capacity,
    `PartitionFilter.Pent.coverage,
    `PartitionFilter.Pent.odd_exact,
    `PartitionFilter.Pent.periodic_exact,
    `PartitionFilter.Pent.affine_power,
    `PartitionFilter.Pent.flip_exact,
    `PartitionFilter.Pent.sharp_power,
    `PartitionFilter.Pent.threshold,
    `PartitionFilter.Pent.forces,
    `PartitionFilter.Pent.optimum, `PartitionFilter.Pent.table, `PartitionFilter.Pent.edge18] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay from Std complete ({decls.size} input declarations)."
