module

public import Lean
public import Lean.Replay

/-!
# Check project declarations and their dependencies

The tool reads the private as well as the public parts of every built
module. Starting with *all* constants from the three project libraries
it follows the kernel types and values, including proof terms, into
Mathlib and Lean. It rejects missing references, unexpected axioms and
unexpected compiler implementations. It also checks the lists passed on
the command line against the project's own declarations.
-/

@[expose] public section
open Lean

namespace LandauAudit

/-- Include the implementation, the mathematical problem and the solution. -/
def projectModule (m : Name) : Bool :=
  [`Landau, `Challenge, `Solution].any (·.isPrefixOf m)

/-- The full set allowed by the proof policy. -/
def permitted : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

/-- Visit the transitive closure of an array of declarations. Each name is
queued at most once, including for mutual definitions and recursors. -/
def checkDependencies (env : Environment) (roots : Array Name) : IO Unit := do
  let kernel := env.toKernelEnv
  let mut seen : NameSet := .ofList roots.toList
  let mut names := roots
  let mut found : NameSet := {}
  let mut i := 0
  while i < names.size do
    let n := names[i]!
    i := i + 1
    let some info := kernel.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if let .axiomInfo _ := info then
      unless permitted.contains n do
        throw <| IO.userError s!"Unapproved axiom {n}"
      found := found.insert n
    for d in info.getUsedConstantsAsSet do
      if !seen.contains d then
        names := names.push d
        seen := seen.insert d
  IO.println s!"Verified {roots.size} project constants and {names.size - roots.size} dependencies."
  IO.println s!"Axioms encountered: {found.toList}"

/-- Every non-empty line must name a declaration from the project itself. -/
def checkNames (project : NameSet) (file : System.FilePath) : IO Unit := do
  let mut count := 0
  let mut missing := 0
  for line in ← IO.FS.lines file do
    let n := line.trimAscii.copy
    if n.isEmpty then continue
    count := count + 1
    unless project.contains n.toName do
      IO.eprintln s!"{file}: no project declaration {n}"
      missing := missing + 1
  if count == 0 || missing > 0 then
    throw <| IO.userError s!"{file}: {missing} missing of {count} citations"
  IO.println s!"{file}: checked {count} citations."

/-- Inspect the local dependency graph of a proof. Both public formulations
must use the Galerkin construction with the quantitative convergence
estimate, independently of the separate finite difference argument. -/
def checkConstruction (env : Environment) (project : NameSet) (root : Name) : IO Unit := do
  let mut queue := #[root]
  let mut seen : NameSet := .ofList [root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some info := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"Generated compiler companion in the proof of {root}: {n}"
    for d in info.getUsedConstantsAsSet do
      if project.contains d && !seen.contains d then
        queue := queue.push d
        seen := seen.insert d
  for n in [`Landau.Galerkin.Slab.fourier_limit, `Landau.Galerkin.Slab.convergence_rate,
      `Landau.Galerkin.Slab.cauchy, `Landau.Galerkin.Slab.exists_limit,
      `Landau.Galerkin.GalerkinSolution.energy_deriv] do
    unless seen.contains n do
      throw <| IO.userError s!"The proof of {root} does not reach {n}"
  if seen.contains `Landau.Linear.exists_solution || seen.contains `Landau.Linear.euler then
    throw <| IO.userError s!"Unexpected reliance on the discrete evolution in {root}"
  IO.println s!"{root}: Fourier–Galerkin proof with {queue.size} project constants."

/-- Confirm that the proved standalone theorem has the exact advertised type. -/
def checkStatement (env : Environment) : IO Unit := do
  let some (.thmInfo thm) := env.toKernelEnv.find? `LandauChallenge.kinetic_focusing
    | throw <| IO.userError "No proof of the standalone theorem"
  unless thm.type == mkConst `LandauChallenge.KineticFocusing do
    throw <| IO.userError "The standalone theorem has a different type"
  let some (.thmInfo lib) := env.toKernelEnv.find? `Landau.kinetic_focusing_holds
    | throw <| IO.userError "No proof of the main library theorem"
  unless lib.type == mkConst `Landau.KineticFocusing do
    throw <| IO.userError "The main library theorem has a different type"
  for (statement, proof) in [
      (`LandauChallenge.ExponentTwo, `LandauChallenge.exponent_two),
      (`LandauChallenge.ExponentTwo, `LandauChallenge.exponent_two_holder),
      (`LandauChallenge.Sharpness, `LandauChallenge.sharpness)] do
    let some (.thmInfo thm) := env.toKernelEnv.find? proof
      | throw <| IO.userError s!"No proof of {statement}"
    unless thm.type == mkConst statement do
      throw <| IO.userError s!"Unexpected type for {proof}"
  let some (.thmInfo all) := env.toKernelEnv.find? `LandauChallenge.manuscript
    | throw <| IO.userError "Missing combined theorem"
  let both := mkApp2 (mkConst ``And) (mkConst `LandauChallenge.ExponentTwo)
    (mkConst `LandauChallenge.Sharpness)
  unless all.type == mkApp2 (mkConst ``And) (mkConst `LandauChallenge.KineticFocusing) both do
    throw <| IO.userError "Unexpected type for the combined theorem"
  IO.println "Confirmed exact theorem types for kinetic focusing, Remark 2 and sharpness."

end LandauAudit

/-- Audit every project module, followed by the supplied declaration lists. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (output, lists) ← match args with
    | "--roots-file" :: file :: rest => pure (some file, rest)
    | ["--roots-file"] => throw <| IO.userError "Missing declaration list output path"
    | files => pure (none, files)
  let env ← importModules #[{module := `Landau}, {module := `Solution}] {}
  let mut roots := #[]
  let mut project : NameSet := {}
  let mut theorems := 0
  let mut modules := 0
  let mut generated := 0
  let mut baseImports : NameSet := {}
  let mut projectInfo : Std.HashMap Name ConstantInfo := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !LandauAudit.projectModule m then continue
    modules := modules + 1
    for imp in data.imports do
      if !LandauAudit.projectModule imp.module then baseImports := baseImports.insert imp.module
    for name in data.constNames do
      if project.contains name then continue
      project := project.insert name
      let some info := env.toKernelEnv.find? name | throw <| IO.userError s!"Missing {m}.{name}"
      if info.isUnsafe || info.isPartial then
        -- Compiler-generated companions to a total recursive definition
        -- and an inductive discriminator. Neither is used to prove a theorem.
        unless [`Landau.Linear.euler._unsafe_rec,
            `Landau.Conservation.Invariant.ctorIdx._impl].contains name do
          throw <| IO.userError s!"Unexpected compiler implementation {name}"
        IO.println s!"Compiler implementation: {name}"
        generated := generated + 1
      else projectInfo := projectInfo.insert name info
      if info.isTheorem then theorems := theorems + 1
      roots := roots.push name
  IO.println s!"Loaded {modules} modules, including {theorems} kernel theorem declarations."
  LandauAudit.checkStatement env
  for root in [`Landau.kinetic_focusing_holds, `LandauChallenge.kinetic_focusing,
      `Landau.kinetic_focusing_quantitative, `LandauChallenge.kinetic_focusing_with_bounds] do
    LandauAudit.checkConstruction env project root
  for file in lists do LandauAudit.checkNames project file
  LandauAudit.checkDependencies env roots
  IO.println s!"Replaying {projectInfo.size} declarations without {generated} compiler implementations."
  let base ← importModules (baseImports.toArray.map fun m => { module := m }) {}
  unless base.header.moduleNames.all (!LandauAudit.projectModule ·) do
    throw <| IO.userError "Unexpected project code in the base environment"
  let checked ← base.toKernelEnv.replay projectInfo
  for (name, _) in projectInfo do
    if (checked.find? name).isNone then
      throw <| IO.userError s!"Kernel replay did not return {name}"
  IO.println "Kernel replay passed for the complete project."
  if let some path := output then
    IO.FS.withFile path .write fun f => do
      for name in roots do
        if !projectInfo.contains name then continue
        unless Syntax.decodeNameLit ("`" ++ name.toString) == some name do
          throw <| IO.userError s!"Cannot round-trip {name} as a declaration literal"
        f.putStrLn name.toString
    IO.println s!"Wrote {projectInfo.size} safe declarations for independent replay to {path}."
