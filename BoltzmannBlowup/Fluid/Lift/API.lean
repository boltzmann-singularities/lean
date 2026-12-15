module

public import BoltzmannBlowup.Fluid.Space

/-!
# Packets for the right inverse of the current

The statement of the lifting problem in §3, `sec:inverse`, `eq:lift`,
`eq:liftdecay` and `eq:net`. The uniform derivative estimates for
`Packet` include all joint linear perturbations, in particular rotations
and dilations. The axial decay is expressed using the full scaled norm.
`Approximation` asks for the individual approximations used in a finite net.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- Component perpendicular to the velocity. -/
def transverse (z y : Vel) : Vel := y - (⟪y, z⟫ / ‖z‖ ^ 2) • z

/-- A single fixed field and a family of shell realisations indexed by the speed scale. -/
structure Packet where
  /-- The prescribed field in scaled time and space. -/
  U : Field
  /-- The signed phase density at speed scale K. -/
  A : ℝ → Phase → ℝ
  /-- Minimum admissible speed scale. -/
  K₀ : ℝ
  /-- All estimates are at scales at least one. -/
  one_le : 1 ≤ K₀
  /-- Spatial regularity and integrability. -/
  U_mem : ∀ s, MemX (U s)
  /-- Smoothness of the lift. -/
  A_smooth : ∀ K ≥ K₀, ContDiff ℝ ∞ (A K)
  /-- Localisation in the velocity shell. -/
  support : ∀ K ≥ K₀, ∀ y z, A K (y, z) ≠ 0 → K ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * K
  /-- The transported density vanishes identically. -/
  P_zero : ∀ K ≥ K₀, ∀ (s : ℝ) (y : Vel), (∫ z : Vel, A K (y + s • z, z)) = 0
  /-- The transported first moment is the prescribed field. -/
  J_eq : ∀ K ≥ K₀, ∀ s y, (∫ z : Vel, A K (y + s • z, z) • z) = U s y
  /-- Anisotropic decay for ordinary phase derivatives. -/
  bound : ∀ j L : ℕ, ∃ C > (0 : ℝ), ∀ K ≥ K₀, ∀ y z,
    ‖iteratedFDeriv ℝ j (A K) (y,z)‖ ≤ C * K^(-4:ℝ) *
      (bracket (transverse z y))^(-(L:ℝ)) * (bracket (K⁻¹ • y))^(-(L:ℝ))
  /-- The same bound for simultaneous linear changes of both variables and velocity shifts. -/
  joint_bound : ∀ j L : ℕ, ∃ C > (0 : ℝ), ∀ K ≥ K₀, ∀ y z,
    ‖iteratedFDeriv ℝ j (fun p : (Vel →L[ℝ] Vel) × Vel =>
      A K (y + p.1 y, z + p.1 z + p.2)) 0‖ ≤ C * K^(-4:ℝ) *
      (bracket (transverse z y))^(-(L:ℝ)) * (bracket (K⁻¹ • y))^(-(L:ℝ))

/-- Individual approximation in the weighted uniform topology of `eq:net`. -/
def Approximation : Prop :=
  ∀ (W : Field) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
    (∀ s, s ∉ Ioo ((1:ℝ)/4) 4 → χ s = 0) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, MemX (W s)) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, solenoidal (W s)) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, Tendsto (fun t => xNorm (W t - W s))
      (𝓝[Icc ((1:ℝ)/4) 4] s) (𝓝 0)) →
    ∀ δ > (0:ℝ), ∃ P : Packet, ∀ s, (1+s^2) * xNorm (P.U s - χ s • W s) ≤ δ

end BoltzmannBlowup.Fluid.Lift
