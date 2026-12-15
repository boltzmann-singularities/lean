module

public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# The second angular moment

In §2 (`sec:regular`) the polynomial collision calculation needs only
the second moments of the uniform angular measure. We recover them
from the Gaussian covariance by randomising the direction at fixed
radius, then polarising. The main result is `angular_covariance`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- The angular variable of an elastic collision. -/
abbrev Direction := sphere (0 : Vel) 1

/-- Every scattering direction has unit length. -/
theorem norm_direction (σ : Direction) : ‖σ.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using σ.property

/-- Continuous functions are integrable for the angular probability measure. -/
theorem integrable_angle {f : Direction → ℝ} (hf : Continuous f) : Integrable f scattering :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem radial_M (v : Vel) (σ : Direction) : M (‖v‖ • σ.val) = M v := by
  simp only [M, norm_smul, norm_direction, norm_norm, mul_one]

/-- Variance of the uniform angular measure in any direction. -/
theorem angular_variance (a : Vel) :
    (∫ σ : Direction, ⟪σ.val, a⟫ ^ 2 ∂scattering) = ‖a‖ ^ 2 / 3 := by
  let f (v : Vel) := ⟪v, a⟫ ^ 2 * M v
  let c := ∫ σ : Direction, ⟪σ.val, a⟫ ^ 2 ∂scattering
  have hfn (v : Vel) : 0 ≤ f v := mul_nonneg (sq_nonneg _) (M_pos _).le
  have hfc : Continuous f := (continuous_id.inner continuous_const).pow 2 |>.mul continuous_M
  have hc : 0 ≤ c := integral_nonneg (fun _ => sq_nonneg _)
  have hr (v : Vel) :
      (∫⁻ σ : Direction, ENNReal.ofReal (f (‖v‖ • σ.val)) ∂scattering) =
        ENNReal.ofReal (‖v‖ ^ 2 * M v * c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun σ : Direction => f (‖v‖ • σ.val))
      (integrable_angle (hfc.comp (show Continuous (fun σ : Direction => ‖v‖ • σ.val) by fun_prop)))
      (Filter.Eventually.of_forall fun σ => hfn _)]
    have h (σ : Direction) :
        f (‖v‖ • σ.val) = ‖v‖ ^ 2 * M v * ⟪σ.val, a⟫ ^ 2 := by
      unfold f
      rw [radial_M, real_inner_smul_left]
      ring
    simp_rw [h, integral_const_mul]
    rfl
  have he : (∫ v : Vel, ‖v‖ ^ 2 * M v * c) = ∫ v, f v := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun v =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (M_pos v).le) hc)
      ((integrable_norm_pow_mul_M 2).mul_const c).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfn)
        hfc.aestronglyMeasurable,
      ← lintegral_scattering_radial hfc.measurable.ennreal_ofReal]
    simp_rw [hr]
  unfold f at he
  rw [integral_mul_const, integral_norm_sq_mul_M, integral_inner_sq_mul_M] at he
  change c = _
  linarith only [he]

/-- The angular covariance is one third of the Euclidean metric. -/
theorem angular_covariance (a b : Vel) :
    (∫ σ : Direction, ⟪σ.val, a⟫ * ⟪σ.val, b⟫ ∂scattering) = ⟪a, b⟫ / 3 := by
  have h := angular_variance (a + b)
  have hi (u : Vel) :
      Integrable (fun σ : Direction => ⟪σ.val, u⟫ ^ 2) scattering :=
    integrable_angle ((continuous_subtype_val.inner continuous_const).pow 2)
  have hi' : Integrable (fun σ : Direction => ⟪σ.val, a⟫ * ⟪σ.val, b⟫) scattering :=
    integrable_angle ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))
  have he (σ : Direction) :
      ⟪σ.val, a + b⟫ ^ 2 =
      ⟪σ.val, a⟫ ^ 2 + ⟪σ.val, b⟫ ^ 2 + 2 * (⟪σ.val, a⟫ * ⟪σ.val, b⟫) := by
    rw [inner_add_right]
    ring
  simp_rw [he] at h
  rw [integral_add, integral_add (hi a) (hi b), integral_const_mul, angular_variance,
    angular_variance, norm_add_sq_real] at h
  · linarith only [h]
  · exact (hi a).add (hi b)
  · exact hi'.const_mul 2

end BoltzmannBlowup.Fluid.Expansion
