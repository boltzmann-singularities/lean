module

public import BoltzmannBlowup.Fluid.JointLift.PlaneRecovery

/-!
# The transverse packet on the joint spectrum

The plane construction of §3, `eq:lift`, gives an exact right
inverse with the two families of estimates in `eq:liftdecay`.
The same scaled-velocity symbol works at every sufficiently large K.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Spectrum

variable (u : Spectrum)

/-- The plane packet uses the fixed transverse profile with normalised second moment. -/
def planePacket : Lift.Packet where
  U := field u.modes
  A := average u.symbol.physical
  K₀ := u.threshold
  one_le := u.one_le
  U_mem := field_mem _
  A_smooth _ hK := average_smooth _ (u.one_le.trans hK)
  support _ hK y z :=
    average_support _ u.symbol_shell (zero_lt_one.trans_le (u.one_le.trans hK)) (y,z)
  P_zero _ hK := u.plane_density hK
  J_eq _ hK := u.plane_recovery hK
  bound j L := by
    obtain ⟨C,hC,h⟩ := average_bound _ u.symbol_shell j L
    exact ⟨C,hC,fun K hK => h K (u.one_le.trans hK)⟩
  joint_bound j L := by
    obtain ⟨C,hC,h⟩ := average_joint_bound _ u.symbol_shell j L
    exact ⟨C,hC,fun K hK => h K (u.one_le.trans hK)⟩

/-- The projected current of the plane packet is the prescribed joint synthesis. -/
theorem planePacket_U : u.planePacket.U = field u.modes := rfl

attribute [simp] planePacket_U

/-- All scales share one fixed real Schwartz amplitude. -/
theorem planePacket_A : u.planePacket.A = average u.symbol.physical := rfl

/-- Full transverse spatial synthesis for the real part of arbitrary joint data. -/
theorem planePacket_integral {K : ℝ} (hK : u.threshold ≤ K) (y z : Vel) :
    u.planePacket.A K (y,z) = (K⁻¹)^3 *
      (∫ k : Vel, wave ⟪k,y⟫ * ∑ i, Plane.factor (Plane.normal k) (K⁻¹ • z) i •
        u.weighted i (⟪k,z⟫,k)).re := by
  rw [u.planePacket_A]
  have hz : wave 0 = 1 := by simp [wave]
  simpa only [zero_smul,add_zero,Partial.Symbol.oscillation,zero_mul,hz,one_mul,u.sample_eq hK]
    using u.symbol.transported K 0 y z

end Spectrum

/-- A transverse packet for any compact joint synthesis. -/
theorem planePacket_of_synthesis (f : Fin 3 → Space → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (ha : ∀ i p, p ∈ tsupport (f i) → p.2 ≠ 0)
    (ho : ∀ p : Space, ∑ i, (p.2 i : ℂ) * f i p = 0) :
    ∃ P : Lift.Packet, ∀ t y i, P.U t y i = (∫ p : Space, wave (phase p (t,y)) * f i p).re := by
  let u : Spectrum := ⟨fun i => (hc i).toSchwartzMap (hs i),hc,ha,ho⟩
  refine ⟨u.planePacket,fun t y i => ?_⟩
  rw [u.planePacket_U,field_apply,inverse_apply]
  rfl

end BoltzmannBlowup.Fluid.JointLift
