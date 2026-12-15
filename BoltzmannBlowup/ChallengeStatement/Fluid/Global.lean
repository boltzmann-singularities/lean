module

public import BoltzmannBlowup.ChallengeStatement.Statement
public import BoltzmannBlowup.ChallengeStatement.Fluid.Solutions
public import BoltzmannBlowup.Fluid.LerayEntropy.Leray
public import BoltzmannBlowup.Fluid.Global.SmallEntropy
public import BoltzmannBlowup.Fluid.LerayAveraging.Spacetime

/-!
# Global limits in the standalone statement

The global continuations in Remark 4 (`sec:conclude`) preserve the initial
mild time interval. Unfold the balance laws for the same global gas and
the same weakly continuous velocity on the same subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Registry

open BoltzmannBlowupChallenge

open LerayEntropy

variable {S T ε : ℝ} {F h : Gas} {u v w : Field} {A : MatrixField}
    {e : ℕ → ℝ} {P G : ℕ → Gas} {σ : ℕ → ℕ} {q : Rate}

/-- No normalizing function is excluded in the standalone equation. -/
theorem normalizer {Γ γ : ℝ → ℝ} (h : Incompressible.Normalizer Γ γ) :
    Renormalized.Normalizer Γ γ :=
  ⟨h.derivative, h.continuous, h.bound⟩

/-- Preserve all endpoint integrals in both balance laws. -/
theorem balance {R W : ℝ → Phase → ℝ} (hb : Renormalized.Balance S T R W) :
    Incompressible.Balance S T R W :=
  ⟨hb.boundary, hb.rate, hb.identity⟩

/-- The global gas solves the renormalized equation with mass conservation
and the entropy inequality, including finiteness of the collision integrals. -/
theorem globalGas (hf : Renormalized ε S T F) : Incompressible.Renormalized ε S T F :=
  ⟨hf.knudsen, hf.ordered, hf.joint, hf.nonnegative, ⟨hf.phase.integrable, hf.phase.continuous⟩,
    hf.collision, fun Γ γ hg => hf.source_integrable Γ γ (normalizer hg),
    fun Γ γ hg φ hp => balance (hf.kinetic Γ γ (normalizer hg) φ hp),
    fun ψ hp => balance (hf.mass ψ hp), ⟨hf.entropy_law.finite, hf.entropy_law.pairs,
      hf.entropy_law.production, hf.entropy_law.dissipation, hf.entropy_law.inequality⟩⟩

/-- The representative is a global Leray solution with viscosity two. -/
theorem leray (hr : LerayRepresentative w v A u T) : Incompressible.Leray T u v A :=
  ⟨hr.agreement, hr.strong_initial, hr.weak, hr.flow.meas, hr.flow.mem,
    fun i j => ⟨hr.flow.gradient.meas i j, hr.flow.gradient.mem i j, hr.flow.gradient.weak i j⟩,
    fun _ hU _ hφ hs => hr.spacetime_incompressible hU hφ hs,
    fun _ hU _ hw hs hd => hr.spacetime hU hw hs hd, hr.energy⟩

/-- The local and global conclusions hold for the very same sequence. -/
theorem family (hT : 0 < T) (ha : GlobalFamily e T u P G)
    (hl : LerayLimit e G T u σ h q v A) : Incompressible.Family e T u σ P :=
  ⟨preparation ha.prepared, ha.prepared.entropy_tendsto ha.positive ha.small, G, v, A,
    fun n U hU => globalGas (ha.global_solution n U hU),
    fun n => ⟨Parabolic.U T n, Parabolic.U_gt hT n, fun t ht => ha.agreement n t ht.2⟩,
    leray hl.fluid, hl.currents⟩

end BoltzmannBlowup.Fluid.Registry
