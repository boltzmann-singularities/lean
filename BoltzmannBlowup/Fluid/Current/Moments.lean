module

public import BoltzmannBlowup.Fluid.Current.Slice

/-!
# Differentiating the current and density

For §6 (`eq:match`, `eq:rho`) local domination of phase jets permits
differentiation inside the velocity integral before any spatial norm
is estimated. The resulting identities hold at every position. Main
results `Slice.current_derivative` and `Slice.rho_derivative`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

namespace Slice

variable {F : Gas} {t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Vel → E} (h : Slice F t)
include h

/-- Integrability of a velocity observable with at most two powers of velocity. -/
theorem integrable (hw : Continuous w) (hw' : ∀ v, ‖w v‖ ≤ bracket v ^ 2) (x : Vel) :
    Integrable (fun v => F t x v • w v) := by
  have hi := ((h.dominated hw hw').integrable 0 x).norm
  simp only [norm_iteratedFDeriv_zero] at hi
  exact hi.mono' (((h.phase.continuous.comp
    (continuous_const.prodMk continuous_id)).smul hw).aestronglyMeasurable)
    (ae_of_all _ fun _ => le_rfl)

omit h in
private theorem space_formula
    (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (w : Vel → E)
    (i : Fin 3) (x v : Vel) :
    (iteratedFDeriv ℝ 1 (fun y => F t y v • w v) x) (fun _ => axis i) =
      Pulse.dx F i t x v • w v := by
  have hf : ContDiff ℝ ∞ (fun y => F t y v) := hs.comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedFDeriv_one_apply, fderiv_smul_const (hf.differentiable (by simp) x)]
  rfl

/-- The derivative of the moment integrand is integrable at every position. -/
theorem dx_integrable (hw : Continuous w) (hw' : ∀ v, ‖w v‖ ≤ bracket v ^ 2)
    (i : Fin 3) (x : Vel) : Integrable (fun v => Pulse.dx F i t x v • w v) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vel) E (fun _ => axis i)
  have hi := L.integrable_comp ((h.dominated hw hw').integrable 1 x)
  simp_rw [← space_formula h.phase w i x]
  exact hi

variable [CompleteSpace E]

/-- Differentiation of any moment of at most quadratic growth. -/
theorem derivative (hw : Continuous w) (hw' : ∀ v, ‖w v‖ ≤ bracket v ^ 2)
    (i : Fin 3) (x : Vel) :
    fderiv ℝ (fun y => ∫ v, F t y v • w v) x (axis i) = ∫ v, Pulse.dx F i t x v • w v := by
  have hd := h.dominated hw hw'
  have he := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun y => ∫ v, F t y v • w v)
    (x := x) (fun _ => axis i)
  rw [hd.formula 1, ContinuousMultilinearMap.integral_apply (hd.integrable 1 x)] at he
  exact he.symm.trans (integral_congr_ae (ae_of_all _ (space_formula h.phase w i x)))

omit h in
private theorem unit_bound (v : Vel) : ‖(1 : ℝ)‖ ≤ bracket v ^ 2 := by
  rw [norm_one]
  exact one_le_pow₀ (bracket_one v)

omit h in
private theorem velocity_bound (v : Vel) : ‖v‖ ≤ bracket v ^ 2 :=
  (norm_le_bracket v).trans (by nlinarith [bracket_one v])

/-- The velocity density is integrable. -/
theorem mass_integrable (x : Vel) : Integrable (F t x) := by
  simpa only [smul_eq_mul, mul_one] using h.integrable continuous_const unit_bound x

/-- The vector-valued momentum density is integrable. -/
theorem momentum_integrable (x : Vel) : Integrable (fun v => F t x v • v) :=
  h.integrable continuous_id velocity_bound x

/-- The spatial derivative has a finite mass. -/
theorem density_gradient_integrable (i : Fin 3) (x : Vel) :
    Integrable (Pulse.dx F i t x) := by
  simpa only [smul_eq_mul, mul_one] using h.dx_integrable continuous_const unit_bound i x

/-- The spatial derivative has a finite momentum. -/
theorem current_gradient_integrable (i : Fin 3) (x : Vel) :
    Integrable (fun v => Pulse.dx F i t x v • v) :=
  h.dx_integrable continuous_id velocity_bound i x

/-- The density is smooth. -/
theorem rho_smooth : ContDiff ℝ ∞ (rho F t) := by
  unfold rho mass
  simpa only [smul_eq_mul, mul_one] using
    (h.dominated continuous_const unit_bound).contDiff

/-- The full current is smooth. -/
theorem current_smooth (ε : ℝ) : ContDiff ℝ ∞ (current ε F t) :=
  (h.dominated continuous_id velocity_bound).contDiff.const_smul _

/-- The spatial derivative of the mass density. -/
theorem rho_derivative (i : Fin 3) (x : Vel) :
    fderiv ℝ (rho F t) x (axis i) = ∫ v, Pulse.dx F i t x v := by
  unfold rho mass
  simpa only [smul_eq_mul, mul_one] using h.derivative continuous_const unit_bound i x

/-- Each derivative column of the full current is the velocity integral
of the corresponding spatial derivative. -/
theorem current_derivative (ε : ℝ) (i : Fin 3) (x : Vel) :
    spatialDerivative i (current ε F t) x = ε⁻¹ • ∫ v, Pulse.dx F i t x v • v := by
  have hs := (h.dominated continuous_id velocity_bound).contDiff
  simp only [id_eq] at hs
  unfold spatialDerivative current
  rw [fderiv_fun_const_smul (hs.differentiable (by simp) x)]
  exact congrArg (ε⁻¹ • ·) (h.derivative continuous_id velocity_bound i x)

end Slice

end BoltzmannBlowup.Fluid.Current
