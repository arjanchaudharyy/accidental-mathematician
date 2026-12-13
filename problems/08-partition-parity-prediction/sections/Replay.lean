import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := `Prediction.HalfPrefix }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if [`PathRatio, `FiveTerm, `Cutoff, `ParkinShanks, `Prediction].any (·.isPrefixOf mod) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`PartitionFilter.Pent.section_strip,
    `PartitionFilter.Pent.section_scaled,
    `PartitionFilter.Pent.section_identity,
    `PartitionFilter.Pent.dense_transfer,
    `PartitionFilter.Pent.section_mask,
    `PartitionFilter.Pent.dyadic_even,
    `PartitionFilter.Pent.dyadic_odd,
    `PartitionFilter.Pent.source_pair,
    `PartitionFilter.Pent.half_support,
    `PartitionFilter.Pent.half_even,
    `PartitionFilter.Pent.half_uniform,
    `PartitionFilter.Pent.square_cover,
    `PartitionFilter.Pent.many,
    `PartitionFilter.Pent.unit_bit,
    `PartitionFilter.Pent.loses,
    `PartitionFilter.Pent.survivors,
    `PartitionFilter.Pent.half_odd,
    `PartitionFilter.Pent.to_prefix,
    `PartitionFilter.Pent.fit,
    `PartitionFilter.Pent.flipped_half_prefix] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay from Std complete ({decls.size} input declarations)."
