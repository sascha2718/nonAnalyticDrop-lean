module

import Solution
import Lean

open Lean Elab Command

/-! Report open theorem proofs and reject every other nonstandard axiom.
`scripts/check_proofs.py` makes the OPEN report a failure by default.
Challenge is deliberately not imported; its statement hole is irrelevant
to the completeness of the library and Solution. -/
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let inProject (name : Name) : Bool :=
    ["SmoothDimensionDrop", "Challenge", "Solution"].any (fun s => (Name.mkSimple s).isPrefixOf name)
  let mut count : Nat := 0
  let mut unfinished : Array Name := #[]
  for (name, info) in env.constants.toList do
    if inProject name then
      let axs ← collectAxioms name
      for ax in axs do
        if ax == ``sorryAx then
          -- Imported public theorems may be represented by axiomInfo until
          -- their proof is loaded. Classify by type, not storage representation.
          if ← liftTermElabM (Lean.Meta.isProp info.type) then
            unfinished := unfinished.push name
          else
            throwError "Proof hole in non-proof declaration {name}"
        else unless allowed.contains ax do
          throwError "Forbidden axiom {ax} in declaration {name}"
      count := count + 1
  for n in #[``Challenge.dimension_drop_extension,
      ``Challenge.approximate_dimension,
      ``Challenge.prescribed_dimension_drop,
      ``SmoothDimensionDrop.RepeatedWordPressure.repeated_word_pressure,
      ``SmoothDimensionDrop.SparseCover.hausdorffMeasure_eq_zero,
      ``SmoothDimensionDrop.PositiveMeasure.hausdorffMeasure_eq_zero] do
    unless (env.find? n).isSome do
      throwError "Missing paper declaration {n}"
  for n in unfinished.qsort (fun a b => a.toString < b.toString) do
    logInfo m!"OPEN {n}"
  logInfo m!"Audited {count} project declarations; {unfinished.size} have unfinished proofs."
