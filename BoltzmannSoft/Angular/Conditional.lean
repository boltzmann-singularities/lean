module

public import BoltzmannSoft.Angular.Direction
public import BoltzmannSoft.Angular.Average

/-!
# The normalised angular law in the shell proof

In §2.1, `eq:shell` (2.2) and `eq:shift` (2.3), conditioning on μ = e ⋅ σ gives
the density b(μ)/2. The theorem `lintegral_conditional_shift` expresses the
conditional law of each outgoing displacement divided by the relative speed. The
sign a = −1 corresponds to v−v′ and the sign a = 1 to v−w′. All nonnegative
measurable tests are allowed, before any finiteness assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace BoltzmannSoft

/-- The cosine under the full scattering law has density b(μ)/2. -/
theorem lintegral_angular_cosine (k : Kernel) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Dir × Dir, F ⟪z.1.val, z.2.val⟫ ∂angularLaw k) =
      ENNReal.ofReal (1 / 2) * ∫⁻ μ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (k.b μ) * F μ := by
  have hm : Measurable (fun z : Dir × Dir => F ⟪z.1.val, z.2.val⟫) := hF.comp (by fun_prop)
  have hc (e : Dir) :
      (∫⁻ σ : Dir, ENNReal.ofReal (angularWeight k e.val σ) * F ⟪e.val, σ.val⟫ ∂scattering) =
        ENNReal.ofReal (1 / 2) * ∫⁻ μ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (k.b μ) * F μ := by
    have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
    simp only [angularWeight, he, inv_one, one_smul]
    exact lintegral_scattering_inner he (k.b_measurable.ennreal_ofReal.mul hF)
  rw [angularLaw_lintegral k hm]
  simp only [hc, lintegral_const, measure_univ, mul_one]

/-- Disintegration of either outgoing displacement at fixed cosine.
Multiplication by the given relative speed can be included in F. -/
theorem lintegral_conditional_shift (k : Kernel) {a : ℝ} (ha : |a| = 1)
    {F : ℝ × Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Dir × Dir, F (⟪z.1.val, z.2.val⟫, (1 / 2 : ℝ) • (z.1.val + a • z.2.val))
      ∂angularLaw k) =
    ENNReal.ofReal (1 / 2) * ∫⁻ μ in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (k.b μ) * ∫⁻ ω, F (μ, Real.sqrt ((1 + a * μ) / 2) • ω.val) ∂scattering := by
  have hm : Measurable (fun p : ℝ × Dir => F (p.1, Real.sqrt ((1 + a * p.1) / 2) • p.2.val)) :=
    hF.comp (by fun_prop)
  exact (Isotropy.lintegral_conditional_direction (scatteringLaw k) ha hF).trans
    (lintegral_angular_cosine k hm.lintegral_prod_right')

end BoltzmannSoft
