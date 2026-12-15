module

public import BoltzmannBlowup.Fluid.Pressure.Product
public import BoltzmannBlowup.Fluid.Pressure.Plancherel
public import BoltzmannBlowup.Fluid.Expansion.Moments
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier decay of the pressure source

For `sec:regular`, a spatial derivative of the tensor square in `eq:NS` multiplies its
Fourier transform by the corresponding frequency. This gives uniform
decay to arbitrary order by iterating the L¹ bounds for derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform Real
open BoltzmannBlowup.Fluid.Regular

/-- Complexification of a spatial slice. -/
def toComplex (f : Vel → ℝ) : Vel → ℂ := fun x => f x

/-- Integral Fourier transform of a real spatial slice. -/
def hat (f : Vel → ℝ) : Vel → ℂ := 𝓕 (toComplex f)

/-- Multiplier of a single spatial derivative. -/
def freq (i : Idx) (k : Vel) : ℂ := 2 * (π : ℂ) * Complex.I * (k i : ℂ)

variable {S t : ℝ} {f : Scalar}

/-- Spatial integrability of the complex-valued source. -/
theorem Source.integrable (hf : Source S f) (ht : t ∈ Icc 0 S) :
    Integrable (toComplex (f t)) := by
  obtain ⟨_, _, h⟩ := hf.one []
  exact (h t ht).1.ofReal

/-- Spatial differentiability commutes with complexification. -/
theorem Source.deriv_complex (hf : Source S f) (ht : t ∈ Icc 0 S) (x : Vel) (i : Idx) :
    fderiv ℝ (toComplex (f t)) x (axis i) = toComplex (dx i f t) x := by
  have h := (hf.smooth t ht).differentiable (by simp) x
  exact congrArg (fun A : Vel →L[ℝ] ℂ => A (axis i))
    (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv

private theorem complex_fderiv_integrable (hf : Source S f) (ht : t ∈ Icc 0 S) :
    Integrable (fderiv ℝ (toComplex (f t))) := by
  have hs : ContDiff ℝ ∞ (toComplex (f t)) :=
    Complex.ofRealCLM.contDiff.comp (hf.smooth t ht)
  have hi (i : Idx) (_ : i ∈ Finset.univ) := ((hf.coord i).integrable ht).norm
  refine (integrable_finsetSum _ hi).mono'
    (hs.continuous_fderiv (by simp)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [hf.deriv_complex ht] using norm_le_sum_axis (fderiv ℝ (toComplex (f t)) x)

/-- Fourier differentiation for a spatial source. -/
theorem Source.hat_dx (hf : Source S f) (ht : t ∈ Icc 0 S) (i : Idx) (k : Vel) :
    hat (dx i f t) k = freq i k * hat (f t) k := by
  have hi := complex_fderiv_integrable hf ht
  have hd : Differentiable ℝ (toComplex (f t)) :=
    Complex.ofRealCLM.differentiable.comp ((hf.smooth t ht).differentiable (by simp))
  have h := Real.fourier_continuousLinearMap_apply (v := k) (a := axis i) hi
  simp only [hf.deriv_complex ht, Real.fourier_fderiv (hf.integrable ht) hd hi,
    VectorFourier.fourierSMulRight_apply, neg_apply,
    show innerSL ℝ k (axis i) = _ from Expansion.inner_axis k i, neg_smul, Complex.real_smul, smul_eq_mul] at h
  unfold hat freq
  rw [← h]
  ring

private theorem coord_hat_le (hf : Source S f) (ht : t ∈ Icc 0 S) (k : Vel) (i : Idx) :
    ‖k i‖ * ‖hat (f t) k‖ ≤ ‖hat (dx i f t) k‖ := by
  rw [hf.hat_dx ht]
  simp only [freq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

private theorem norm_le_sum_coord (k : Vel) : ‖k‖ ≤ ∑ i, ‖k i‖ := by
  have h := norm_sum_le (Finset.univ : Finset Idx) (fun i => k i • axis i)
  simpa only [sum_axis, norm_smul, Expansion.norm_axis, mul_one] using h

private theorem hat_step (hf : Source S f) (ht : t ∈ Icc 0 S) (k : Vel) :
    (1 + ‖k‖) * ‖hat (f t) k‖ ≤
      ‖hat (f t) k‖ + ∑ i, ‖hat (dx i f t) k‖ := by
  rw [add_mul, one_mul]
  refine add_le_add_right ((mul_le_mul_of_nonneg_right (norm_le_sum_coord k)
    (norm_nonneg _)).trans ?_) _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => coord_hat_le hf ht k i

/-- Uniform decay to arbitrary polynomial order. -/
theorem Source.rapid (hf : Source S f) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ k,
      (1 + ‖k‖)^n * ‖hat (f t) k‖ ≤ B := by
  induction n generalizing f with
  | zero =>
    obtain ⟨B, hB, hb⟩ := hf.one []
    refine ⟨B, hB, fun t ht k => ?_⟩
    rw [pow_zero, one_mul]
    have h := norm_integral_le_integral_norm (μ := volume)
      (fun x : Vel => Real.fourierChar (-⟪x, k⟫) • toComplex (f t) x)
    simp only [Circle.norm_smul, toComplex, Complex.norm_real] at h
    exact h.trans (hb t ht).2
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih hf
    choose B hB hb using fun i => ih (hf.coord i)
    refine ⟨A + ∑ i, B i, add_nonneg hA (Finset.sum_nonneg fun i _ => hB i),
      fun t ht k => ?_⟩
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hat_step hf ht k) (by positivity :
      0 ≤ (1 + ‖k‖)^n)).trans ?_
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (ha t ht k) (Finset.sum_le_sum fun i _ => hb i t ht k)

end BoltzmannBlowup.Fluid.Pressure
