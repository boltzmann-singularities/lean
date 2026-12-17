module

public import Lake.Check.Axioms
public import Lake.Check.Compare

/-!
# Compare a standalone statement export with the full proof export

Load two data files, each produced by Lean's declaration exporter.
Check every constant in the problem, including the *bodies* of all
its definitions, with the comparison routine bundled in Lake.
Then match the closed theorem types, and check their axiom closures.
-/

@[expose] public section
open Lean

/-- The three propositions whose definitions can be reviewed independently. -/
def statements : Array Name :=
  #[`LandauChallenge.KineticFocusing, `LandauChallenge.ExponentTwo, `LandauChallenge.Sharpness]

/-- The two separate proofs of Remark 2 share the same exact type. -/
def solutions : Array (Name × Expr) :=
  let main := mkConst `LandauChallenge.KineticFocusing
  let remark := mkConst `LandauChallenge.ExponentTwo
  let sharp := mkConst `LandauChallenge.Sharpness
  #[(`LandauChallenge.kinetic_focusing, main),
    (`LandauChallenge.exponent_two, remark),
    (`LandauChallenge.exponent_two_holder, remark),
    (`LandauChallenge.sharpness, sharp),
    (`LandauChallenge.manuscript, mkApp2 (mkConst ``And) main (mkApp2 (mkConst ``And) remark sharp))]

/-- Supply no implementation holes. The final array is the initial worklist
for exact comparison, including the statements and all their dependencies. -/
def compareFiles (first second : String) : IO Unit := do
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk first .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk second .read)
  for name in statements do
    let some (.defnInfo _) := challenge.constMap[name]?
      | throw <| IO.userError s!"Standalone export lacks {name}"
  IO.ofExcept <| Lake.Check.compareAt challenge solution #[] #[] challenge.constOrder
  for (name, expected) in solutions do
    let some (.thmInfo proof) := solution.constMap[name]?
      | throw <| IO.userError s!"No proof of {name}"
    unless proof.type == expected do
      throw <| IO.userError s!"Wrong exported type for {name}"
  IO.ofExcept <| Lake.Check.checkAxioms solution (solutions.map Prod.fst) #[]
    #[`Classical.choice, `propext, `Quot.sound]
  IO.println s!"Matched {challenge.constOrder.size} constants in the standalone export."
  IO.println s!"Lake.Check verified all {solutions.size} theorem signatures and axiom closures."

/-- Command-line entry point. Accept a standalone export and a complete project export. -/
def main (args : List String) : IO Unit := do
  match args with
  | [a,b] => compareFiles a b
  | _ => throw <| IO.userError "expected a statement export and a proof export"
