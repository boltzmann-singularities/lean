module

public import BoltzmannBlowup.Fluid.JointLift.Moments

/-!
# The packet of a compact joint spectrum

This is the right inverse of §3, `eq:lift`, with the full radial
primitive normalised by its central plane integral. The packet
includes both families of derivative estimates in `eq:liftdecay`.
No separation of the time frequency from the space frequency is
required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- The right inverse, with all shell scales and derivative bounds. -/
def Spectrum.packet (u : Spectrum) : Lift.Packet where
  U := field u.modes
  A := average (kernel u.weighted)
  K₀ := u.threshold
  one_le := u.one_le
  U_mem := field_mem _
  A_smooth _ hK := average_smooth _ (u.one_le.trans hK)
  support _ hK y z :=
    average_support _ (kernel_shell _) (zero_lt_one.trans_le (u.one_le.trans hK)) (y,z)
  P_zero _ hK := mass_eq u.weighted_transverse (zero_lt_one.trans_le (u.one_le.trans hK))
  J_eq _ hK := u.current hK
  bound j L := by
    obtain ⟨C,hC,h⟩ := average_bound _ (kernel_shell u.weighted) j L
    exact ⟨C,hC,fun K hK => h K (u.one_le.trans hK)⟩
  joint_bound j L := by
    obtain ⟨C,hC,h⟩ := average_joint_bound _ (kernel_shell u.weighted) j L
    exact ⟨C,hC,fun K hK => h K (u.one_le.trans hK)⟩

/-- The prescribed field is the synthesis of the given joint spectrum. -/
theorem Spectrum.packet_U (u : Spectrum) : u.packet.U = field u.modes := rfl

attribute [simp] Spectrum.packet_U

/-- Physical formula for the packet as a line integral. -/
theorem Spectrum.packet_A (u : Spectrum) (K : ℝ) (y z : Vel) :
    u.packet.A K (y,z) = (K⁻¹)^3 *
      ∫ t : ℝ, kernel u.weighted (t,y - t • z,K⁻¹ • z) := rfl

/-- Explicit joint Fourier integral giving each component of the transported current. -/
theorem Spectrum.packet_coordinate (u : Spectrum) (t : ℝ) (y : Vel) (i : Fin 3) :
    u.packet.U t y i = (∫ p : Space, wave (phase p (t,y)) * u.modes i p).re := by
  rw [packet_U,field_apply,inverse_apply]

/-- A packet exists for the real part of every compact smooth transverse
joint synthesis avoiding zero spatial frequency. -/
theorem packet_of_synthesis (f : Fin 3 → Space → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (ha : ∀ i p, p ∈ tsupport (f i) → p.2 ≠ 0)
    (ho : ∀ p : Space, ∑ i, (p.2 i : ℂ) * f i p = 0) :
    ∃ P : Lift.Packet, ∀ t y i, P.U t y i = (∫ p : Space, wave (phase p (t,y)) * f i p).re := by
  let u : Spectrum := ⟨fun i => (hc i).toSchwartzMap (hs i), hc, ha, ho⟩
  exact ⟨u.packet,u.packet_coordinate⟩

end BoltzmannBlowup.Fluid.JointLift
