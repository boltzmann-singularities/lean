module

public import BoltzmannBlowup.Fluid.Hydro.Scale
public import BoltzmannBlowup.Fluid.Space.Dilation

/-!
# The conditional whole-space Navier–Stokes input

This file states the part of [AB, Theorem 1.1, (1.2)–(1.6) and
Appendix A.2] used after Remark 2 of the fluid manuscript. Only the
whole-space solution at viscosity one enters. We take its strong
representative on compact time slabs, with the pressure gauge used
in `eq:NS`. The constants in (1.6) are for the equivalent sum of
column norms. Neither the periodic-domain result nor the certificate
enters this hypothesis. The verification of `eq:profile` for viscosity
two is separate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- Smoothness, decay and rotated periodicity of the profile. These are
the parts of (1.2)–(1.3) used for compactness. -/
structure RotatingProfile (W : Field) : Prop where
  /-- Spatial smoothness of the similarity profile. -/
  smooth : ∀ s, ContDiff ℝ ∞ (W s)
  /-- Joint continuity of the profile and its spatial derivative. -/
  continuous : Continuous (Function.uncurry W)
  /-- The full spatial derivative depends continuously on both variables. -/
  gradient : Continuous (fun z : ℝ × Vel => fderiv ℝ (W z.1) z.2)
  /-- The spatial decay bounds of (1.3). -/
  decay : ∃ C > (0 : ℝ), ∀ s x, ‖W s x‖ ≤ C / (1 + ‖x‖) ∧
    ‖fderiv ℝ (W s) x‖ ≤ C / (1 + ‖x‖)^2
  /-- A time shift by the period acts on both argument and value by an isometry. -/
  period : ∃ S > (0 : ℝ), ∃ R : Vel ≃ₗᵢ[ℝ] Vel, ∀ s x, W (s+S) x = R (W s (R.symm x))

/-- Formula (1.4) in physical variables at terminal time one. -/
def similarFlow (W : Field) (t : ℝ) :=
  rescale (ell 1 t)⁻¹ (W (-Real.log (1-t)))

/-- External input to the application of the fluid theorem. The estimates
are the whole-space blow-up rate and profile error from (1.6). -/
structure AlpogeBuckmaster (u : Field) : Prop where
  /-- The strong solution at viscosity one, with compactly supported smooth datum. -/
  flow : StrongFlow 1 1 u
  /-- Existence of the similarity profile and quantitative estimates. -/
  asymptotics : ∃ W : Field, RotatingProfile W ∧
    ∃ κ ∈ Ioo (0:ℝ) (1/4), ∃ c > (0:ℝ), ∃ C ≥ c, ∀ t ∈ Ico (0:ℝ) 1,
      c * (1-t) ^ (-(1:ℝ)/4) ≤ gradNorm (u t) ∧
      gradNorm (u t) ≤ C * (1-t) ^ (-(1:ℝ)/4) ∧
      gradNorm (u t - similarFlow W t) ≤ C * (1-t) ^ (κ-1/4)

/-- The viscosity-two trajectory in the manuscript. -/
def twice (u : Field) : Field := fun t x => (2 : ℝ) • u (2*t) x

/-- In the conditional application the terminal time becomes one half. -/
theorem AlpogeBuckmaster.ns {u : Field} (h : AlpogeBuckmaster u) : NS (1/2) (twice u) :=
  h.flow.double

end BoltzmannBlowup.Fluid
