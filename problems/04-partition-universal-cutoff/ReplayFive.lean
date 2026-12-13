import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Research }] {}
  let full ← importModules #[{ module := `Cutoff.Five }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if mod == `Cutoff.Five then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in [`Ordinary.Five.eta19, `Ordinary.Five.odd_iff, `Ordinary.Five.cleared,
               `Ordinary.Five.extract, `Ordinary.Five.odd_of_dissection,
               `Ordinary.Five.no_cutoff_of_dissection] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Five kernel replay complete ({decls.size} input declarations)."
