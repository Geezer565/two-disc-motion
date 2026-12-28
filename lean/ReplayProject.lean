import Lean.Replay

/- Recheck compiled declarations against a fresh Std environment.
   This uses the Lean 4.12 kernel again. It is not a separate proof assistant. -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {} (trustLevel := 0)
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Nat := 0
  let mut duplicates : Nat := 0
  let mut theorems : Nat := 0
  for arg in args do
    let (data, _) ← readModuleData (← findOLean arg.toName)
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected project axiom {ci.name}"
      if let some old := entries[ci.name]? then
        if old.type != ci.type || old.value? != ci.value? || old.levelParams != ci.levelParams ||
            !(old matches .thmInfo _) || !(ci matches .thmInfo _) then
          throw <| IO.userError s!"Conflicting declarations {ci.name} in {arg}"
        duplicates := duplicates + 1
        continue
      if (base.find? ci.name).isSome then
        throw <| IO.userError s!"Std collision {ci.name}"
      if let .thmInfo _ := ci then
        theorems := theorems + 1
      entries := entries.insert ci.name ci
  IO.println s!"Replay {entries.size} safe declarations including {theorems} theorems, merged {duplicates} repeated theorems with same type and value, skipped {skipped} unsafe/partial entries."
  let checked ← Environment.replay entries base
  for (name,_) in entries.toList do
    unless (checked.find? name).isSome do
      throw <| IO.userError s!"Missing {name}"
  IO.println "PASS fresh kernel replay with Std as base"

