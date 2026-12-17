module

public import Boltzmann.Conventions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The angular law and its regularisation

The assumptions in §1 (`eq:boltz` (1.1)) concern the folded density β on (0, π/2].
The measure `AngularLaw.μ` in §2 (`eq:change`) is the push-forward by
`rho`. Its mass may be infinite. `AngularLaw.μn` denotes the angular
regularisation in §4. `slowWeight` is B in `eq:slow`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set
open scoped Real ENNReal

/-- Grad's condition (C) expressed using the integral of a nonnegative function. -/
def AngularCutoff (β : ℝ → ℝ) : Prop :=
  0 < (∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (β θ)) ∧
  (∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (β θ)) < ∞

/-- Condition (N), with a common upper constant on the two parts of the interval. -/
def AngularNoncutoff (β : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ θ₀ ∈ Ioc (0 : ℝ) (π / 2), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ᵐ θ ∂volume.restrict (Ioo 0 θ₀),
      c * θ ^ (-1 - 2 * s) ≤ β θ ∧ β θ ≤ C * θ ^ (-1 - 2 * s)) ∧
    (∀ᵐ θ ∂volume.restrict (Icc θ₀ (π / 2)), β θ ≤ C)

/-- Folded angular density and its hypotheses. The laws are insensitive to the
choice of extension to angles outside (0, π/2]. -/
structure AngularLaw (s : ℝ) (N : Bool) where
  /-- The density with respect to dθ, with the azimuthal mass already included. -/
  β : ℝ → ℝ
  /-- Borel measurability of the density. -/
  measurable : Measurable β
  /-- Non-negativity on physical angles. -/
  nonneg : ∀ θ ∈ Ioc (0 : ℝ) (π / 2), 0 ≤ β θ
  /-- Lower bound on the angular order. -/
  s_nonneg : 0 ≤ s
  /-- Strict upper bound needed for the quadratic cancellation. -/
  s_lt : s < 1
  /-- Two-sided bounds near zero and the upper bound away from zero. -/
  noncutoff : N = true → AngularNoncutoff β s
  /-- Positive finite mass and order zero in the cutoff case. -/
  cutoff : N = false → s = 0 ∧ AngularCutoff β

/-- The half-angle variable of `eq:change`. -/
def rho (θ : ℝ) : ℝ := Real.tan (θ / 2)

/-- Inverse chart for nonnegative finite half-angle tangents. -/
def angle (r : ℝ) : ℝ := 2 * Real.arctan r

/-- Angular factor B in `eq:slow`. -/
def slowWeight (s : ℝ) (N : Bool) (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2) ^ (2 * s) * Real.log (2 + r) ^ nu N s

/-- Measurability of the half-angle variable. -/
theorem measurable_rho : Measurable rho := by
  unfold rho
  simp only [Real.tan_eq_sin_div_cos]
  fun_prop

/-- The inverse chart is strictly increasing. -/
theorem angle_strictMono : StrictMono angle := by
  intro r t h
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by norm_num)

/-- The chart sends unity to the equator. -/
theorem angle_one : angle 1 = π / 2 := by
  rw [angle, Real.arctan_one]
  ring

/-- The chart sends zero to the pole. -/
theorem angle_zero : angle 0 = 0 := by simp [angle]

/-- Substitution back into the half-angle tangent. -/
theorem rho_angle (r : ℝ) : rho (angle r) = r := by
  rw [rho, angle, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan]

/-- Inversion on physical angles. -/
theorem angle_rho {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) : angle (rho θ) = θ := by
  rw [angle, rho, Real.arctan_tan (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2, Real.pi_pos])]
  ring

/-- Equivalence of the physical intervals. -/
theorem angle_mem_iff {r : ℝ} : angle r ∈ Ioc (0 : ℝ) (π / 2) ↔ r ∈ Ioc (0 : ℝ) 1 := by
  change 0 < angle r ∧ angle r ≤ π / 2 ↔ _
  rw [← angle_zero, ← angle_one, angle_strictMono.lt_iff_lt, angle_strictMono.le_iff_le]
  rw [angle_zero]
  rfl

/-- The tangent of a physical half-angle belongs to (0,1]. -/
theorem rho_mem {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) : rho θ ∈ Ioc (0 : ℝ) 1 :=
  angle_mem_iff.mp (by rwa [angle_rho hθ])

namespace AngularLaw

variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- Measure β(θ) dθ on the physical interval. -/
def thetaMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) (π / 2))).withDensity (fun θ => ENNReal.ofReal (L.β θ))

/-- Angular measure in `eq:change`, before azimuthal averaging. -/
def μ : Measure ℝ := L.thetaMeasure.map rho

/-- The factor of the angular regularisation in §4. -/
def damping (s : ℝ) (n : ℕ) (r : ℝ) : ℝ := min 1 (((n : ℝ) * r) ^ (1 + 2 * s))

/-- Regularised angular measure from §4. -/
def μn (n : ℕ) : Measure ℝ :=
  if N then L.μ.withDensity (fun r => ENNReal.ofReal (damping s n r)) else L.μ

/-- The original measure is concentrated on the physical angles. -/
theorem ae_theta_mem : ∀ᵐ θ ∂L.thetaMeasure, θ ∈ Ioc (0 : ℝ) (π / 2) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- The transformed measure is concentrated on (0,1]. -/
theorem ae_mem : ∀ᵐ r ∂L.μ, r ∈ Ioc (0 : ℝ) 1 :=
  (ae_map_iff measurable_rho.aemeasurable measurableSet_Ioc).mpr
    (L.ae_theta_mem.mono fun _ h => rho_mem h)

/-- The transformed total mass is precisely the angular integral in §1. -/
theorem μ_univ : L.μ univ = ∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (L.β θ) := by
  rw [μ, Measure.map_apply measurable_rho MeasurableSet.univ, preimage_univ,
    thetaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The cutoff law is finite. -/
instance (A : AngularLaw s false) : IsFiniteMeasure A.μ where
  measure_univ_lt_top := by rw [μ_univ]; exact (A.cutoff rfl).2.2

end AngularLaw
end Boltzmann
