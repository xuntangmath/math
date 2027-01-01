import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay one library in a fresh kernel environment. The import
graph provides module order. Per-module frontend tables are reset so
that private match splitters in different modules remain independent. -/

open Lean

def main (args : List String) : IO Unit := do
  let root :: modules := args
    | throw <| IO.userError "Expected a library name followed by its module names"
  let root := root.toName
  initSearchPath (← findSysroot)
  let bundle ← importModules #[{module := root}] {}
  let mut deps : Array Import := #[]
  let mut project : Array (Name × ModuleData) := #[]
  for m in bundle.header.moduleNames, data in bundle.header.moduleData do
    if !root.isPrefixOf m then continue
    if data.isModule then throw <| IO.userError s!"Unexpected split module {m}"
    project := project.push (m,data)
    for imp in data.imports do
      if !root.isPrefixOf imp.module && !deps.any (·.module == imp.module) then
        deps := deps.push {module := imp.module}
  let base ← importModules deps {}
  let mut env := base
  let mut names : Array Name := #[]
  let mut records := 0
  let mut repeated := 0
  for (m,data) in project do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Project axiom {c.name}"
      if c.type.hasSorry || (c.value? true).any (·.hasSorry) then
        throw <| IO.userError s!"Invalid declaration {c.name}"
      -- Lean generates executable companions for recursive definitions.
      -- The kernel checks the safe original without the compiler companion.
      if c.isPartial || c.isUnsafe then
        let .str parent "_unsafe_rec" := c.name
          | throw <| IO.userError s!"Unexpected unsafe declaration {c.name}"
        unless data.constants.any (fun d => d.name == parent && !d.isUnsafe && !d.isPartial) do
          throw <| IO.userError s!"Missing safe definition {parent}"
        IO.println s!"Compiler companion omitted: {c.name}"
        continue
      records := records + 1
      if let some prev := (decls[c.name]?).orElse (fun _ => env.checked.get.find? c.name) then
        -- Imports can generate the same simp or equation lemma independently.
        -- Replay the repeated proof too, preserving its type and proof term.
        match prev, c with
        | .thmInfo _, .thmInfo thm =>
          let n := Name.num `ReplayCopy records
          if decls.contains n || (bundle.checked.get.find? n).isSome then
            throw <| IO.userError s!"Replay name in use {n}"
          decls := decls.insert n (.thmInfo {thm with name := n, all := [n]})
          repeated := repeated + 1
        | _, _ => throw <| IO.userError s!"Duplicate non-theorem {c.name} in {m}"
      else
        decls := decls.insert c.name c
    let checked ← Environment.replay decls env
    env := Environment.ofKernelEnv checked.toKernelEnv
    for (n,_) in decls do
      unless (env.checked.get.find? n).isSome do
        throw <| IO.userError s!"Declaration missing after replay {n}"
      names := names.push n
  unless names.size == records && !names.isEmpty do
    throw <| IO.userError "Incomplete kernel replay"
  let expected := root :: modules.map String.toName
  for mod in expected do
    unless project.any (fun (m, _) => m == mod) do
      throw <| IO.userError s!"Module not imported by {root}: {mod}"
  unless project.size == expected.length do
    throw <| IO.userError s!"Unexpected module count in {root}"
  let audit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (audit.run env).run {}
  for ax in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom in replay {ax}"
  IO.println s!"{root}: kernel replay passed for {records} declarations in {project.size} modules."
  IO.println s!"Rechecked {repeated} repeated theorem records under fresh names."
  IO.println s!"Axioms across the library {result.axioms.toList}"
