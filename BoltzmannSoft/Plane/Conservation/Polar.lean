module

public import BoltzmannSoft.Plane.Angular.Normalisation

/-!
# Exchange of incoming and outgoing directions

In §2.2 the change of variables in (1.1), `eq:be`, exchanges two
unit directions. At each positive radius the angular density is
symmetric in these directions and has unit marginal. We use Tonelli
so the equality applies before finiteness has been established.
This extends the argument to the dimension-two remark.

Main declaration `lintegral_scattering_radial`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannSoft.Plane

private theorem radial_unit_norm {r : ℝ} (hr : 0 < r) (e : Dir) :
    ‖r • e.val‖ = r := by
  have h : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg hr.le]

private theorem angular_swap (k : Kernel) {r : ℝ} (hr : 0 < r) (e σ : Dir) :
    angularWeight k (r • e.val) σ = angularWeight k (r • σ.val) e := by
  rw [angularWeight, angularWeight, radial_unit_norm hr, radial_unit_norm hr,
    inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne', real_inner_comm]

private theorem surface_eq_scaled_scattering (F : Dir → ℝ≥0∞) :
    (∫⁻ e, F e ∂(volume : Measure Vel).toSphere) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ e, F e ∂scattering := by
  rw [scattering, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, one_mul]

private theorem average_direction (k : Kernel) {F : Vel → ℝ≥0∞}
    (hF : Measurable F) {r : ℝ} (hr : 0 < r) :
    (∫⁻ e, ∫⁻ σ, ENNReal.ofReal (angularWeight k (r • e.val) σ) * F (r • σ.val)
      ∂scattering ∂scattering) = ∫⁻ e, F (r • e.val) ∂scattering := by
  let G (e σ : Dir) := ENNReal.ofReal (angularWeight k (r • e.val) σ) * F (r • σ.val)
  have hm : Measurable (Function.uncurry G) :=
    ((measurable_angularWeight k).comp
      (show Measurable (fun p : Dir × Dir => (r • p.1.val,p.2)) by fun_prop)).ennreal_ofReal.mul
      (hF.comp (show Measurable (fun p : Dir × Dir => r • p.2.val) by fun_prop))
  refine (lintegral_lintegral_swap (μ := scattering) (ν := scattering) (f := G)
    hm.aemeasurable).trans ?_
  refine lintegral_congr fun σ => ?_
  have hne : r • σ.val ≠ (0 : Vel) :=
    norm_pos_iff.mp (by rw [radial_unit_norm hr]; exact hr)
  have hi : Measurable (fun e : Dir => ENNReal.ofReal (angularWeight k (r • σ.val) e)) :=
    ((measurable_angularWeight k).comp
      (show Measurable (fun e : Dir => (r • σ.val,e)) by fun_prop)).ennreal_ofReal
  have he (e : Dir) : G e σ = ENNReal.ofReal (angularWeight k (r • σ.val) e) * F (r • σ.val) :=
    by unfold G; rw [angular_swap k hr e σ]
  rw [lintegral_congr he, lintegral_mul_const _ hi, lintegral_angularWeight k hne, one_mul]

/-- Averaging over the outgoing relative direction according to the
cutoff density preserves the radial disintegration of Lebesgue measure. -/
theorem lintegral_scattering_radial (k : Kernel) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Vel, ∫⁻ σ, ENNReal.ofReal (angularWeight k y σ) * F (‖y‖ • σ.val)
      ∂scattering) = ∫⁻ y, F y := by
  have hm : Measurable (fun p : Vel × Dir =>
      ENNReal.ofReal (angularWeight k p.1 p.2) * F (‖p.1‖ • p.2.val)) :=
    (measurable_angularWeight k).ennreal_ofReal.mul (hF.comp (by fun_prop))
  rw [velocity_lintegral_polar (hm.lintegral_prod_right' (ν := scattering)),
    velocity_lintegral_polar hF]
  refine lintegral_congr fun r => ?_
  have hr : 0 < r.val := r.property
  rw [surface_eq_scaled_scattering, surface_eq_scaled_scattering]
  congr 1
  simp only [radial_unit_norm hr]
  exact average_direction k hF hr

end BoltzmannSoft.Plane
