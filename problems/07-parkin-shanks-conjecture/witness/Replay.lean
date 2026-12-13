import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Research }] {}
  let full ← importModules #[{ module := `ParkinShanks.Witness }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if mod == `ParkinShanks.Witness then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`ParkinShanks.Witness.encoding,
    `ParkinShanks.Witness.inverse_bits,
    `ParkinShanks.Witness.inverse,
    `ParkinShanks.Witness.correct,
    `ParkinShanks.Witness.small,
    `ParkinShanks.Witness.counterexamples,
    `ParkinShanks.Witness.first,
    `ParkinShanks.Witness.no_uniform_small,
    `ParkinShanks.Witness.omitted_failure,
    `ParkinShanks.Witness.dyadic_if,
    `ParkinShanks.Witness.remove_start,
    `ParkinShanks.Witness.growth_ceiling] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Witness kernel replay complete ({decls.size} input declarations)."
