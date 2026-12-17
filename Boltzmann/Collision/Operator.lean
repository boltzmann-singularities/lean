module

public import Boltzmann.Collision.Azimuth
public import Boltzmann.Angular.Law
public import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Collisions, angular truncations and the Carleman formula

§§1–2 (`eq:boltz` (1.1), `eq:change`). The two outgoing velocities and the
proofs of the elastic identities are adapted from the Apache-2.0
`boltzmann-singularities/lean` focusing branch, Collision/Geometry.lean.
The scattering law here uses the folded density in the new manuscript.

`scatteringIntegral` averages first in azimuth. The second formulation
`carleman` uses the outgoing partner as a variable. For a pure power
`carleman_power` factors the radial weight out of the difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Boltzmann

/-- First outgoing velocity in `eq:boltz`. -/
def postV (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)

/-- Second outgoing velocity in `eq:boltz`. -/
def postW (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)

/-- Momentum is conserved, including when the relative velocity vanishes. -/
theorem collision_momentum (v w σ : Vel) : postV v w σ + postW v w σ = v + w := by
  unfold postV postW
  module

/-- The outgoing relative velocity has the prescribed direction and speed. -/
theorem collision_relative (v w σ : Vel) :
    postV v w σ - postW v w σ = ‖v - w‖ • σ := by
  unfold postV postW
  module

/-- The sum of squared norms is invariant after a common translation
and scalar multiplication of both velocities. -/
theorem shifted_energy (x v w σ : Vel) (c : ℝ) (hσ : ‖σ‖ = 1) :
    ‖x + c • postV v w σ‖ ^ 2 + ‖x + c • postW v w σ‖ ^ 2 =
      ‖x + c • v‖ ^ 2 + ‖x + c • w‖ ^ 2 := by
  have hs : x + c • postV v w σ + (x + c • postW v w σ) =
      x + c • v + (x + c • w) := by
    unfold postV postW
    module
  have hd : ‖x + c • postV v w σ - (x + c • postW v w σ)‖ =
      ‖x + c • v - (x + c • w)‖ := by
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub,
      collision_relative]
    simp only [norm_smul, hσ, mul_one, Real.norm_of_nonneg (norm_nonneg (v - w))]
  have h := parallelogram_law_with_norm ℝ (x + c • postV v w σ) (x + c • postW v w σ)
  rw [hs, hd] at h
  linarith only [h, parallelogram_law_with_norm ℝ (x + c • v) (x + c • w)]

/-- Kinetic energy is conserved in `eq:boltz`. -/
theorem collision_energy (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖postV v w σ‖ ^ 2 + ‖postW v w σ‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simpa only [one_smul, zero_add] using shifted_energy 0 v w σ 1 hσ

/-- Collision invariant used for the Povzner estimate in §5, `eq:mom`. -/
theorem collision_H_sq (t : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    H t x (postV v w σ) ^ 2 + H t x (postW v w σ) ^ 2 =
      H t x v ^ 2 + H t x w ^ 2 := by
  simp only [H, Y, bracket_sq]
  linarith only [shifted_energy x v w σ (1 - t) hσ]

/-- The scattering direction σ given the incoming direction n, the
half-angle tangent ρ and the azimuthal direction ω. -/
def scatter (n : Vel) (ρ : ℝ) (ω : Vel) : Vel :=
  ((1 - ρ ^ 2) / (1 + ρ ^ 2)) • n + (2 * ρ / (1 + ρ ^ 2)) • ω

/-- The original collision operator for a given angular measure in ρ. -/
def scatteringIntegral (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ w : Vel, a ‖v - w‖ * ∫ ρ, (∫ ω,
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    g (postW v w σ) * h (postV v w σ) - g w * h v ∂azimuth (v - w)) ∂μ

/-- The integral in the Carleman formulation of `eq:change`. -/
def carleman (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ z : Vel, g z * ∫ ρ,
    ((Real.sqrt (1 + ρ ^ 2)) ^ 3 * a (‖z - v‖ * Real.sqrt (1 + ρ ^ 2)) *
      (∫ ω, h (v + (‖z - v‖ * ρ) • ω) ∂azimuth (z - v)) - a ‖z - v‖ * h v) ∂μ

/-- Angular integral J in §2. The subtraction stays inside the integral. -/
def slow (γ : ℝ) (μ : Measure ℝ) (h : Vel → ℝ) (v : Vel) (r : ℝ) (e : Vel) : ℝ :=
  ∫ ρ, ((Real.sqrt (1 + ρ ^ 2)) ^ (3 + γ) *
    (∫ ω, h (v + (r * ρ) • ω) ∂azimuth e) - h v) ∂μ

/-- The limiting operator for a pure power kernel, expressed using J. -/
def collision (γ : ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ z : Vel, ‖z - v‖ ^ γ * g z * slow γ μ h v ‖z - v‖ (z - v)

/-- Extraction of the radial power in §2. This identity holds for all real
γ, including the cutoff and the soft potential cases. -/
theorem carleman_power (γ : ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) :
    carleman (fun r => r ^ γ) μ g h v = collision γ μ g h v := by
  unfold carleman collision slow
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm (‖z - v‖ ^ γ) (g z), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext ρ
  have hs : 0 < Real.sqrt (1 + ρ ^ 2) := by positivity
  rw [Real.mul_rpow (norm_nonneg _) hs.le, Real.rpow_add hs, Real.rpow_ofNat]
  ring

end Boltzmann
