module

public import BoltzmannBlowup.Fluid.PacketJets.Plane

/-!
# Fields and packets for the plane formula

For (3.1)–(3.3), `eq:lift`, `eq:liftdecay` and `eq:net`,
`Admissible` records the spectral assumptions on the prescribed
field. An `Exact` packet has this field as its actual current and
satisfies the unnormalised transform formula at every admissible speed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PlaneApprox

/-- Hypotheses on the prescribed field in §3.1, with continuity and
absolute integrability for the pointwise Fourier inversion. -/
structure Admissible (U : Field) : Prop where
  /-- Joint continuity. -/
  continuous : Continuous (Function.uncurry U)
  /-- Integrability in time and space. -/
  integrable : Integrable (Function.uncurry U)
  /-- Every spatial slice is divergence free. -/
  solenoidal : ∀ t, Fluid.solenoidal (U t)
  /-- Smoothness of the unnormalised joint Fourier transform. -/
  smooth : ∀ i, ContDiff ℝ ∞ (JointLift.paperTransform U i)
  /-- Compact joint support. -/
  compact : ∀ i, HasCompactSupport (JointLift.paperTransform U i)
  /-- The support misses the line of zero spatial frequency. -/
  away : ∀ i p, p ∈ tsupport (JointLift.paperTransform U i) → p.2 ≠ 0

/-- A packet given by (3.1), with the mixed derivative bounds of (3.2). -/
structure Exact (P : Lift.Packet) : Prop extends Admissible P.U where
  /-- The literal transverse plane formula for the packet itself. -/
  identity : JointLift.PlaneIdentity P P.U
  /-- Arbitrarily many joint generators followed by ordinary derivatives. -/
  mixed : PacketJets.Mixed P.A P.K₀

/-- Use the exact plane construction without changing the prescribed field. -/
theorem Admissible.packet {U : Field} (h : Admissible U) :
    ∃ P : Lift.Packet, Exact P ∧ P.U = U := by
  obtain ⟨P,rfl,hp,hm⟩ := PacketJets.joint_lift U h.continuous h.integrable h.solenoidal
    h.smooth h.compact h.away
  exact ⟨P,⟨h,hp,hm⟩,rfl⟩

end BoltzmannBlowup.Fluid.PlaneApprox
