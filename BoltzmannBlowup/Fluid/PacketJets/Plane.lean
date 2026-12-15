module

public import BoltzmannBlowup.Fluid.PacketJets.Average
public import BoltzmannBlowup.Fluid.JointLift.Main

/-!
# The literal transverse lift with all the mixed estimates

The identity `eq:lift` (3.1) and the mixed version of `eq:liftdecay`
(3.2) hold for one packet at all admissible scales. See `joint_lift`
for a continuous integrable field and `joint_lift_schwartz` for a
Schwartz field. No separation of variables is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.PacketJets

open JointLift

/-- Full mixed parameter bounds for the literal plane construction. -/
theorem plane_controlled (u : Spectrum) : Controlled u.planePacket.A 1 := by
  rw [u.planePacket_A]
  exact average_controlled u.symbol_shell

/-- The ordinary derivatives after any number of joint generators have
the same velocity and spatial decay as in (3.2). -/
theorem plane_mixed (u : Spectrum) : Mixed u.planePacket.A u.planePacket.K₀ := by
  rw [u.planePacket_A]
  exact (average_mixed u.symbol_shell).mono u.planePacket.one_le

/-- The identity (3.1) and every ordered mixed derivative bound in (3.2)
for one right inverse with the prescribed current. -/
theorem joint_lift (U : Field)
    (hu : Continuous (Function.uncurry U)) (hi : Integrable (Function.uncurry U))
    (hd : ∀ t, solenoidal (U t)) (hs : ∀ i, ContDiff ℝ ∞ (paperTransform U i))
    (hc : ∀ i, HasCompactSupport (paperTransform U i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform U i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = U ∧ PlaneIdentity P U ∧ Mixed P.A P.K₀ := by
  obtain ⟨u,hg,he⟩ := spectrum_of_paper_transform U hu hi hd hs hc ha
  exact ⟨u.planePacket,he,fun _ hK k z =>
    ⟨u.planePacket_integrable hg hK k z,u.planePacket_formula hg hK k z⟩,plane_mixed u⟩

/-- The same joint result for a real Schwartz field, with just the
solenoidal condition and support hypotheses on its Fourier transform. -/
theorem joint_lift_schwartz (f : 𝓢(Space,Vel))
    (hd : ∀ t, solenoidal (Function.curry f t))
    (hc : ∀ i, HasCompactSupport (paperTransform (Function.curry f) i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform (Function.curry f) i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = Function.curry f ∧ PlaneIdentity P (Function.curry f) ∧
      Mixed P.A P.K₀ :=
  joint_lift (Function.curry f) f.continuous
    (by rw [Function.uncurry_curry,Measure.volume_eq_prod ℝ Vel]; exact f.integrable)
    hd (smooth_paper_schwartz f) hc ha

end BoltzmannBlowup.Fluid.PacketJets
