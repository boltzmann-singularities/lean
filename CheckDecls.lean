module

public import Lean

/-!
# Declaration and proof checks

Load the compiled library and solution in a fresh Lean environment.
Check that every blueprint and audit reference belongs to this project.
First inspect the entire dependency graph of the referenced results.
Then extend the axiom check to every remaining project constant, including
private declarations and generated runtime code. This complements the
per-declaration axiom reports of `theo:main` and its supporting results.
-/

@[expose] public section

open Lean

/-- Inspect the compiled bodies, including opaque ones, visiting each
declaration only once. A recursive definition may have a separate
compiler-generated implementation. Such code must never occur among
the dependencies of the mathematical results. -/
def checkProject (env : Environment) (references : NameSet) : IO Bool := do
  let kernel := env.checked.get
  let mut project : NameSet := {}
  let mut modules := 0
  let mut ok := true
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Boltzmann).isPrefixOf mod || mod == `Solution do continue
    modules := modules + 1
    for c in data.constants do
      if let .axiomInfo _ := c then
        IO.eprintln s!"Axiom declaration {c.name} in {mod}"
        ok := false
      -- Independently imported files can generate the same equation lemma.
      -- Confirm that each occurrence has the body visited by the walk.
      if let some stored := kernel.find? c.name then
        if c.type != stored.type ||
            c.value? (allowOpaque := true) != stored.value? (allowOpaque := true) then
          IO.eprintln s!"Inconsistent compiled declaration {c.name} in {mod}"
          ok := false
      project := project.insert c.name
  for name in references do
    unless project.contains name do
      IO.eprintln s!"Expected a project declaration, got {name}"
      ok := false
  let mut work : Array Name := #[]
  let mut seen : NameSet := {}
  let mut i := 0
  for (roots, proofs) in [(references, true), (project, false)] do
    for name in roots do
      unless seen.contains name do
        seen := seen.insert name
        work := work.push name
    while h : i < work.size do
      let name := work[i]
      i := i + 1
      let some c := kernel.find? name | do
        IO.eprintln s!"Missing kernel declaration {name}"
        ok := false
        continue
      if proofs && (c.isUnsafe || c.isPartial) then
        IO.eprintln s!"Non-logical dependency {name} in the referenced results"
        ok := false
      if let .axiomInfo _ := c then
        unless [`propext, `Classical.choice, `Quot.sound].contains name do
          IO.eprintln s!"Unapproved dependency {name}"
          ok := false
      for n in c.getUsedConstantsAsSet do
        unless seen.contains n do
          seen := seen.insert n
          work := work.push n
    if proofs then
      IO.println s!"Checked {i} declarations reachable from {references.size} distinct references."
  IO.println s!"Checked {project.size} distinct compiled constants in {modules} project modules."
  IO.println s!"Inspected {i} declarations including all transitive dependencies."
  return ok && modules > 0 && !project.isEmpty && !references.isEmpty

/-- Confirm all given names resolve to declarations in the compiled project. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: checkdecls <declaration-list> ..."
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Boltzmann }, { module := `Solution }] {}
  let mut references : NameSet := {}
  let mut ok := true
  for file in args do
    let mut checked := 0
    for line in ← IO.FS.lines file do
      let name := line.trimAscii.copy
      if name.isEmpty then continue
      checked := checked + 1
      references := references.insert name.toName
      unless env.contains name.toName do
        IO.eprintln s!"{file} names an unknown declaration {name}"
        ok := false
    if checked == 0 then
      IO.eprintln s!"{file} is empty"
      ok := false
    IO.println s!"Checked {checked} references in {file}."
  let valid ← checkProject env references
  return if ok && valid then 0 else 1
