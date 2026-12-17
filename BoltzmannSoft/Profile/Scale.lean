module

public import BoltzmannSoft.Parameters
public import BoltzmannSoft.Profile.Rescaling
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Logarithmic scale and stencil coefficients

Section 2.5, `eq:profile` (2.10). The scale in `profileScale` includes an
arbitrary coefficient C, first the amplitude and then the full leading
factor. `axisCoefficient` records both powers of the cutoff radius.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft

/-- The positive scale multiplying the coefficient in (2.10). -/
def profileScale (C τ : ℝ) : ℝ :=
  C * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)

/-- Logarithmic growth for every positive coefficient, however small. -/
theorem profileScale_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (profileScale C) (𝓝[>] (0 : ℝ)) atTop :=
  RadialScale.scale_atTop hC

/-- Powered radial cutoff on the j-th line in (2.10). -/
def axisCoefficient (k : Kernel) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1 / (1 + widthExponent k)) ^ (1 - 9 / 10 : ℝ)
  else (b / widthExponent k) ^ (1 - 9 / 10 : ℝ)

end BoltzmannSoft
