module

public import BoltzmannBlowup.Torus.Regularity.Jet
public import BoltzmannBlowup.Torus.Regularity.Time
public import BoltzmannBlowup.Torus.Datum.Analytic

/-!
# Regularity before focusing: the analytic input

Definitions shared by §3 (`sec:reg`) and the two analytic lemmas of §3.1–§3.3
(`collision_regular`, `signedIter_jet_volterra`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- A gas is phase regular of order eight before the focus: `C⁸` in
`(x,v)` at each `t ∈ [0,1)`, with derivatives jointly continuous on
`[0,1) × ℝ⁶`. -/
def PhaseRegular (g : Gas) : Prop := FamilyRegular 8 (fun t (z : Vel × Vel) => g t z.1 z.2)

/-- The collision term `Q(g,g)` as a function of time, position and velocity. -/
def collisionGas (g : Gas) : Gas := fun s y v => collisionRhs κ g s y v

/-- The periodic datum (1.2) is `C⁸` (indeed real analytic, §2.1). -/
theorem datum_contDiff (d : ℝ) : ContDiff ℝ 8 (fun z : Vel × Vel => datum d z.1 z.2) :=
  contDiffOn_univ.mp ((datum_analyticOnNhd d).contDiffOn uniqueDiffOn_univ)

/-- The difference `g^{n+1} - gⁿ` of consecutive signed iterates. -/
def iterDiff (d : ℝ) (n : ℕ) : Gas := fun t x v => signedIter d (n + 1) t x v - signedIter d n t x v

end BoltzmannBlowup.Torus
