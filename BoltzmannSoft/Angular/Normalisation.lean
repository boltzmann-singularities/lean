module

public import BoltzmannSoft.Angular.Projection

/-!
# Mass of a cutoff angular distribution

Section 1.1, `eq:be` (1.1), and §2.1, `eq:shell` (2.2). The cosine for each
nonzero relative velocity has density 1/2 on [−1,1]. Theorems
`integral_angularWeight` and `lintegral_angularWeight` obtain unit mass. After
multiplication by the relative speed factor the identity holds even on the
velocity diagonal, where Lean assigns zero to a negative real power of zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- The normalised relative velocity has unit length off the diagonal. -/
theorem relative_direction_norm {u : Vel} (hu : u ≠ 0) :
    ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- A nonnegative measurable function of the collision cosine has the
same integral as under uniform measure on [−1,1]. -/
theorem integral_scattering_inner {e : Vel} (he : ‖e‖ = 1)
    {F : ℝ → ℝ} (hm : Measurable F) (hn : ∀ s, 0 ≤ F s) :
    (∫ σ, F ⟪e, σ.val⟫ ∂scattering) = 1 / 2 * ∫ s in Icc (-1) 1, F s := by
  have hm' : Measurable (fun σ : Dir => F ⟪e, σ.val⟫) := hm.comp (by fun_prop)
  have hn' : 0 ≤ᵐ[scattering] (fun σ : Dir => F ⟪e, σ.val⟫) :=
    ae_of_all _ fun σ => hn _
  have hnc : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] F := ae_of_all _ hn
  have hproj := lintegral_scattering_inner he (F := fun s => ENNReal.ofReal (F s))
    hm.ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae hn' hm'.aestronglyMeasurable, hproj,
    Measure.restrict_congr_set Ioo_ae_eq_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    integral_eq_lintegral_of_nonneg_ae hnc hm.aestronglyMeasurable]

/-- The conditional angular law is a probability distribution for every
nonzero relative velocity. -/
theorem integral_angularWeight (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ σ, angularWeight k u σ ∂scattering) = 1 := by
  unfold angularWeight
  rw [integral_scattering_inner (relative_direction_norm hu) k.b_measurable k.b_nonneg,
    k.b_integral]
  norm_num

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

end BoltzmannSoft
