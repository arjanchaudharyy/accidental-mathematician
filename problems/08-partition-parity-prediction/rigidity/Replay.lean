import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := `Prediction.Density }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if [`PathRatio, `FiveTerm, `Cutoff, `ParkinShanks, `Prediction].any (·.isPrefixOf mod) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`PartitionFilter.divisor_power,
    `PartitionFilter.Pent.expansion,
    `PartitionFilter.Pent.blocks,
    `PartitionFilter.Pent.lane_count,
    `PartitionFilter.Pent.maximum,
    `PartitionFilter.Pent.flip_linear,
    `PartitionFilter.Pent.optimum,
    `PartitionFilter.Pent.edge18,
    `PartitionFilter.Pent.one_attained,
    `PartitionFilter.Pent.flipped_half_prefix,
    `PartitionFilter.Pent.unique_contribution,
    `PartitionFilter.Pent.overlap_bound,
    `PartitionFilter.Pent.retained,
    `PartitionFilter.Pent.last_lane,
    `PartitionFilter.Pent.stability,
    `PartitionFilter.Pent.rigid, `PartitionFilter.Pent.boundary, `PartitionFilter.Pent.eventual,
    `Ordinary.enumeration,
    `PartitionFilter.Pent.specification,
    `PartitionFilter.Pent.invariant,
    `PartitionFilter.Pent.canonical,
    `PartitionFilter.Pent.truncated,
    `PartitionFilter.Pent.unique_shortest,
    `PartitionFilter.Pent.one_step,
    `PartitionFilter.Pent.bands_length,
    `PartitionFilter.Pent.exceptional_bound,
    `PartitionFilter.Pent.density_one,
    `PartitionFilter.Pent.quantitative,
    `PartitionFilter.Pent.localization,
    `PartitionFilter.Pent.sharp_power] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay from Std complete ({decls.size} input declarations)."
