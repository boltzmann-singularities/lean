module

public import BoltzmannSoft.Plane.Angular.Polar

/-!
# Mass of a cutoff angular distribution

Remark 4 on dimension two. In the planar analogue of §1.1, `eq:be` (1.1), the raw
density is normalised against circular measure. Applying this condition to the
incoming axis and its antipode proves `Kernel.b_integral`. Theorem
`integral_angularWeight` gives the angular mass used in `eq:shell` (2.2).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft.Plane

/-- The normalised relative velocity has unit length off the diagonal. -/
theorem relative_direction_norm {u : Vel} (hu : u ≠ 0) :
    ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- The even part has mass one for every incoming direction. -/
theorem Kernel.b_integral (k : Kernel) (e : Dir) :
    (∫ σ : Dir, k.b ⟪e.val, σ.val⟫ ∂scattering) = 1 := by
  let e' : Dir := ⟨-e.val, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg]
    using e.property⟩
  have h₁ := k.angular.integral e
  have h₂ : (∫ σ : Dir, k.angular.density (-⟪e.val, σ.val⟫) ∂scattering) = 1 := by
    simpa only [e', inner_neg_left] using k.angular.integral e'
  unfold b
  rw [integral_div, integral_add (Integrable.of_integral_ne_zero (h₁.trans_ne one_ne_zero))
    (Integrable.of_integral_ne_zero (h₂.trans_ne one_ne_zero)), h₁, h₂]
  norm_num

/-- The conditional angular law is a probability distribution for every
nonzero relative velocity. -/
theorem integral_angularWeight (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ σ, angularWeight k u σ ∂scattering) = 1 :=
  k.b_integral ⟨‖u‖⁻¹ • u, by rw [Metric.mem_sphere, dist_zero_right, relative_direction_norm hu]⟩

/-- The angular weight is integrable, including its constant value
on the exceptional diagonal. -/
theorem angularWeight_integrable (k : Kernel) (u : Vel) :
    Integrable (angularWeight k u) scattering := by
  by_cases hu : u = 0
  · subst u
    unfold angularWeight
    simpa only [smul_zero, inner_zero_left]
      using (integrable_const (μ := scattering) (k.b 0))
  exact Integrable.of_integral_ne_zero ((integral_angularWeight k hu).trans_ne one_ne_zero)

/-- Angular normalisation for nonnegative extended integrals. -/
theorem lintegral_angularWeight (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (angularWeight k u σ) ∂scattering) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (angularWeight_integrable k u)
    (ae_of_all _ (angularWeight_nonneg k u)), integral_angularWeight k hu, ENNReal.ofReal_one]

/-- Multiplying by the fixed relative speed factor retains angular integrability. -/
theorem collisionWeight_integrable (k : Kernel) (u : Vel) :
    Integrable (collisionWeight k u) scattering :=
  (angularWeight_integrable k u).const_mul _

/-- The angular integral of the physical collision density is the
relative speed factor. -/
theorem integral_collisionWeight (k : Kernel) (u : Vel) :
    (∫ σ, collisionWeight k u σ ∂scattering) = ‖u‖ ^ k.γ := by
  unfold collisionWeight
  rw [integral_const_mul]
  by_cases hu : u = 0
  · rw [hu, norm_zero, Real.zero_rpow k.neg.ne, zero_mul]
  rw [integral_angularWeight k hu, mul_one]

/-- Angular mass of the collision density in extended integrals. -/
theorem lintegral_collisionWeight (k : Kernel) (u : Vel) :
    (∫⁻ σ, ENNReal.ofReal (collisionWeight k u σ) ∂scattering) =
      ENNReal.ofReal (‖u‖ ^ k.γ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (collisionWeight_integrable k u)
    (ae_of_all _ (collisionWeight_nonneg k u)), integral_collisionWeight]

end BoltzmannSoft.Plane
