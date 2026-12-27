import Lean
import Lean.Replay

/-!
Replay a compiled theorem file, optionally together with the paper statements,
in a new environment containing only the Lean and Mathlib imports. The code
under review is read as declarations and never imported into the base. Reject local axioms and check the
complete transitive closure of references to axioms.
-/

open Lean

partial def visit (env : Environment) (n : Name) :
    StateT (NameSet × NameSet) IO Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
  if ci.isAxiom then
    modify fun (s, a) => (s, a.insert n)
  for dep in ci.getUsedConstantsAsSet do
    visit env dep

def main (args : List String) : IO Unit := do
  let some first := args.head? | throw <| IO.userError "Expected at least one .olean path"
  let modules := ["SharpTransport", "Statements", "Empirical", "Translation"]
  unless args == [first] || args.map (fun f => (System.FilePath.mk f).fileName) ==
      modules.map (fun n => some (n ++ ".olean")) do
    throw <| IO.userError "Expected one module or the four paper modules in order"
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut constants : Array ConstantInfo := #[]
  let mut earlier : NameSet := ∅
  for file in args, name in modules do
    let (data, _) ← readModuleData file
    for imp in data.imports do
      if imp.module == `Init || (`Mathlib).isPrefixOf imp.module then
        unless imports.any (fun i => i.module == imp.module) do
          imports := imports.push imp
      else unless earlier.contains imp.module do
        throw <| IO.userError s!"Unexpected import {imp.module} in {name}"
    unless data.constants.any (fun ci => ci matches .thmInfo _) do
      throw <| IO.userError s!"No theorems in {name}"
    constants := constants ++ data.constants
    earlier := earlier.insert (.str .anonymous name)
  let base ← importModules imports {} 0
  let mut map : Std.HashMap Name ConstantInfo := {}
  let mut numTheorems := 0
  for ci in constants do
    if ci.isAxiom then throw <| IO.userError s!"Local axiom {ci.name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unreplayed constant {ci.name}"
    if map.contains ci.name || base.contains ci.name then
      throw <| IO.userError s!"Duplicate declaration {ci.name}"
    map := map.insert ci.name ci
    if let .thmInfo _ := ci then numTheorems := numTheorems + 1
  if numTheorems == 0 then throw <| IO.userError "No theorems"
  let checked ← Lean.Environment.replay map base
  let mut state : NameSet × NameSet := (∅, ∅)
  for ci in constants do
    unless checked.contains ci.name do throw <| IO.userError s!"Not replayed {ci.name}"
    let (_, next) ← (visit checked ci.name).run state
    state := next
  for ax in state.2 do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected transitive axiom {ax}"
  IO.println s!"Replayed declarations: {map.size}"
  IO.println s!"Theorem declarations: {numTheorems}"
  IO.println s!"Reachable declarations: {state.1.toList.length}"
  IO.println s!"Transitive axioms: {state.2.toList}"
  IO.println "PASS"
