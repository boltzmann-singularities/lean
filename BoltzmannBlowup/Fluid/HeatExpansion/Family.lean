module

public import BoltzmannBlowup.Fluid.HeatExpansion.Equation
public import BoltzmannBlowup.Fluid.Expansion.Coefficients

/-!
# Uniform estimates of the temperature-dependent coefficients

On the full unit interval of amplitudes the solution of the heat
equation has uniform derivative bounds of every required spatial
order. For §2 (`sec:regular`, `eq:approx`) we show `Family.first`,
`Family.timeFirst` and `Family.preimage` are finite separated sums,
so their weighted kinetic energy is bounded independently of ε.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- A family of differentiated velocity, pressure and temperature profiles with the
uniform spatial regularity needed for comparison. -/
structure Family (S : ℝ) (P : Amplitude → ℝ → Vel → Point) : Prop where
  /-- Uniform regularity of the ordinary fluid fields. -/
  jet : JetFamily S (fun a t x => (P a t x).jet)
  /-- The spatial Hessian of the thermal fluctuation. -/
  hessian : ∀ i j, Spatial S (fun a t x => (P a t x).jet.ddTheta i j)
  /-- The temperature time derivative. -/
  dot : Spatial S (fun a t x => (P a t x).dot)
  /-- Gradient of the time derivative. -/
  gradDot : ∀ i, Spatial S (fun a t x => (P a t x).gradDot i)

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Sampling the fluid fields gives a uniformly controlled family. -/
theorem family (hu : HydroSolution S U p) (h : Heat S U θ) :
    Family S (fun a => value S U p θ a.val) := by
  have hv (i : Idx) := spatial_fluid (ι := Amplitude) (hu.velocity i).toHydroRegular
  have ht (i : Idx) := spatial_fluid (ι := Amplitude) (hu.velocity i).time
  have hθ := spatial_fluid (ι := Amplitude) h.toHydroRegular
  have hd := spatial_fluid (ι := Amplitude) h.time
  have ha (a : Amplitude) : |a.val| ≤ 1 := a.property
  exact {
    jet := {
      u := hv
      p := spatial_fluid hu.pressure.toHydroRegular
      theta := hθ.scale zero_le_one ha
      du := fun i j => (hv i).jet [j]
      ddu := fun i j k => (hv i).jet [k,j]
      dTheta := fun i => (hθ.jet [i]).scale zero_le_one ha
      uTime := ht
      duTime := fun i j => (ht i).jet [j]
      pTime := spatial_fluid hu.pressure.time
    }
    hessian := fun i j => (hθ.jet [j,i]).scale zero_le_one ha
    dot := hd.scale zero_le_one ha
    gradDot := fun i => (hd.jet [i]).scale zero_le_one ha
  }

namespace Family

variable {P : Amplitude → ℝ → Vel → Point}

/-- First correction of the exact thermal expansion. -/
theorem first (h : Family S P) : Separated S (fun a t x v => (P a t x).first v) :=
  h.jet.first.add ((Separated.spatial h.jet.theta).square.mul_velocity linear_offset.growth)

/-- Time derivative of the first correction, including differentiated temperature terms. -/
theorem timeFirst (h : Family S P) :
    Separated S (fun a t x v => (P a t x).timeFirst v) := by
  have hd := Separated.spatial h.dot
  have hg := separated_form (A := fun a t x => (P a t x).gradDot) h.gradDot
  have h₁ := (Function.HasTemperateGrowth.const (3:ℝ)).mul
    ((Function.HasTemperateGrowth.const (1:ℝ)).sub temperate_C)
  have h₂ := (Function.HasTemperateGrowth.const (2:ℝ)).mul linear_offset.growth
  exact ((((h.jet.timeFirst.add (h.jet.zeroth.mul (hd.velocity_mul temperate_C))).sub
    (hd.mul h.jet.projection)).add (hg.velocity_mul h₁))).add
    ((Separated.spatial (h.jet.theta.mul h.dot)).velocity_mul h₂)

/-- Coefficient of the thermal fourth-order collision modes. -/
theorem matrix (h : Family S P) (i j : Idx) :
    Separated S (fun a t x _ => (P a t x).matrix i j) :=
  (Separated.spatial ((h.jet.u i).mul (h.jet.dTheta j))).sub
    ((Separated.spatial (h.hessian i j)).scale 3)

/-- Preimage of the full microscopic order-one residual. -/
theorem preimage (h : Family S P) :
    Separated S (fun a t x v => (P a t x).preimage v) := by
  have hQ := Separated.sum fun i => Separated.sum fun j =>
    (h.matrix i j).mul_velocity (linear_inverse_quartic (axis i) (axis j)).growth
  have hR := (Separated.sum fun i => h.matrix i i).mul_velocity linear_radial.growth
  have hF := h.jet.thermal_flux.velocity_mul
    ((Function.HasTemperateGrowth.const (2:ℝ)).mul temperate_factor)
  exact (h.jet.second.add (hQ.add hR)).add ((Separated.spatial h.jet.theta).mul hF)

end Family

end BoltzmannBlowup.Fluid.Thermal.Profile
