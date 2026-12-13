import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Std }] {}
  let full ← importModules #[{ module := `Prediction.UniformPrediction }, { module := `Prediction.HeckeSupport }, { module := `Prediction.SieveBound }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if [`PathRatio, `FiveTerm, `Cutoff, `ParkinShanks, `Prediction].any (·.isPrefixOf mod) then
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if ci.isAxiom then throw (IO.userError s!"Local axiom {ci.name}")
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for name in #[`PartitionFilter.sigma_odd,
    `PartitionFilter.square_count,
    `PartitionFilter.divisor_bound,
    `PartitionFilter.rate,
    `PartitionFilter.Conv.convolution,
    `PartitionFilter.Conv.odd_source,
    `PartitionFilter.Conv.frequency,
    `PartitionFilter.LogD.log_identity,
    `PartitionFilter.LogD.clear,
    `PartitionFilter.LogD.square_even,
    `PartitionFilter.LogD.hits,
    `PartitionFilter.LogD.mistake,
    `PartitionFilter.LogD.uniform,
    `PartitionFilter.LogD.square_support,
    `PartitionFilter.LogD.cleared_weight,
    `PartitionFilter.LogD.cover,
    `PartitionFilter.LogD.power_law,
    `PartitionFilter.odd_lower,
    `PartitionFilter.periodic_lower,
    `PartitionFilter.affine_lower,
    `PartitionFilter.arbitrary_errors,
    `PartitionFilter.memory_bound, `PartitionFilter.trimmed,
    `HeckeSupport.split_odd,
    `HeckeSupport.sparse_support,
    `HeckeSupport.squarefree_coeff,
    `HeckeSupport.commute,
    `HeckeSupport.quadratic_killed,
    `HeckeSupport.squarefree_seed,
    `PredictorSieve.moment_bound,
    `PredictorSieve.half_weight,
    `PredictorSieve.euler_lower,
    `PredictorSieve.quadratic_lower,
    `PredictorSieve.sieve_lower] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing or already imported {name}")
    IO.println s!"Replayed {name}"
  IO.println s!"Kernel replay from Std complete ({decls.size} input declarations)."
