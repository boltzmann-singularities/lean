module

public import Boltzmann.Geometry.AngularMajorant

/-!
# Perpendicular exchange in the velocity-drop region

Section 3, `eq:large`. In the region V' < V/2 we use the exchanged
variables of `lintegral_exchange`. The jump q ranges over velocity space
and the old relative velocity h ranges over the plane perpendicular to q.

Equation (3.3) (`eq:large`). See `Geometry.velocityPolar` and `Geometry.velocity_exchange`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- Insert the density at the half-angle |q|/|h|, before the change of variables. -/
def velocityDensity (D σ p γ : ℝ) (l : ℕ) (t : ℝ) (x v h q : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (D * (‖q‖ / ‖h‖) ^ (-1 - 2 * σ)) *
    velocityTerm p γ l t x v (v + h) q

/-- Joint measurability needed for exchanging the two perpendicular variables. -/
theorem measurable_velocityDensity (D σ p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    Measurable (Function.uncurry (velocityDensity D σ p γ l t x v)) := by
  exact Measurable.mul (by fun_prop) ((measurable_velocityTerm p γ l t x v).comp
    (show Measurable (fun a : Vel × Vel => (v + a.1, a.2)) by fun_prop))

/-- Integrand in polar coordinates in the plane q⊥. -/
def velocityPolar (D σ p γ : ℝ) (l : ℕ) (t : ℝ) (x v q : Vel) (r : ℝ) (e : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (r / ‖q‖ ^ 2) * velocityDensity D σ p γ l t x v (r • e) q

/-- The inequality after inserting the non-cutoff density, enlarging the
angular domain and exchanging the perpendicular variables. -/
theorem velocity_exchange {s σ D : ℝ} {A : AngularLaw s true} (hd : DensityBound A σ D)
    (p γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    jumpIntegral A.μ v (velocityJump p γ l t x v) ≤
      ∫⁻ q, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ e, velocityPolar D σ p γ l t x v q r e ∂azimuth q := by
  unfold jumpIntegral velocityPolar
  rw [← lintegral_exchange (measurable_velocityDensity D σ p γ l t x v),
    ← lintegral_add_left_eq_self _ v]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : Vel)] with h hh
  apply (angular_density_le hd _ (velocityJump p γ l t x v (v + h))).trans
  refine le_trans ?_ (lintegral_mono_set (s := Ioc (0 : ℝ) 1) Ioc_subset_Ioi_self)
  rw [add_sub_cancel_left]
  refine setLIntegral_mono' measurableSet_Ioc fun ρ hρ => lintegral_mono_ae ?_
  filter_upwards [ae_azimuth h] with ω hω
  have hr := norm_pos_iff.mpr hh
  simp only [velocityDensity, velocityJump, jump, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hr.le hρ.1.le), hω.1, mul_one, mul_div_cancel_left₀ _ hr.ne', le_refl]

end Boltzmann.Geometry
