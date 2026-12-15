module

public import BoltzmannBlowup.Fluid.Pressure.Symbol

/-!
# Classical spatial pressure and its derivatives

For the pressure of `eq:NS` used in `sec:regular`, all derivatives are taken on integral
representatives. The integrability of every frequency moment gives
smoothness and allows the spatial derivative to act on the source.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform Real
open BoltzmannBlowup.Fluid.Regular

variable {S t : ℝ} {f : Scalar}

private theorem inverse_deriv {g : Vel → ℂ} (hg : Integrable g)
    (hm : Integrable (fun k => ‖k‖ * ‖g k‖)) (a : Idx) (x : Vel) :
    fderiv ℝ (fun y => (𝓕⁻ g y).re) x (axis a) =
      (𝓕⁻ (fun k => freq a k * g k) x).re := by
  let L : Vel →L[ℝ] Vel →L[ℝ] ℝ := innerSL ℝ
  have hi : Integrable (VectorFourier.fourierSMulRight L g) := by
    refine (hm.const_mul (2 * π * ‖L‖)).mono' hg.aestronglyMeasurable.fourierSMulRight
      (ae_of_all _ fun k => ?_)
    rw [← mul_assoc]
    exact VectorFourier.norm_fourierSMulRight_le L g k
  have hd := Real.hasFDerivAt_fourier hg hm (-x)
  have he := Complex.reCLM.hasFDerivAt.comp x (hd.comp x (hasFDerivAt_id x).neg)
  simp_rw [Real.fourierInv_eq_fourier_neg]
  change fderiv ℝ (Complex.reCLM ∘ ((𝓕 g) ∘ fun y => -y)) x (axis a) = _
  rw [he.fderiv]
  change (𝓕 (VectorFourier.fourierSMulRight L g) (-x) (-axis a)).re = _
  rw [Real.fourier_continuousLinearMap_apply hi]
  have h (k : Vel) : VectorFourier.fourierSMulRight L g k (-axis a) =
      freq a k * g k := by
    simp only [VectorFourier.fourierSMulRight_apply, map_neg,
      show L k (axis a) = _ from Expansion.inner_axis k a,
      Complex.real_smul, smul_eq_mul, freq]
    ring
  simp_rw [h]

/-- Smoothness of the pressure contribution on every spatial slice. -/
theorem Source.solve_smooth (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    ContDiff ℝ ∞ (solve i j f t) := by
  have hc : ContDiff ℝ ∞ (𝓕 (weighted i j (f t))) :=
    Real.contDiff_fourier (N := ⊤) fun n _ => hf.weighted_moment ht i j n
  unfold solve
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact Complex.reCLM.contDiff.comp (hc.comp contDiff_id.neg)

/-- A spatial derivative may be passed to the source. -/
theorem Source.solve_dx (hf : Source S f) (ht : t ∈ Icc 0 S) (i j a : Idx) :
    dx a (solve i j f) t = solve i j (dx a f) t := by
  have hm := hf.weighted_moment ht i j 1
  simp only [pow_one] at hm
  funext x
  change fderiv ℝ (fun y => (𝓕⁻ (weighted i j (f t)) y).re) x (axis a) = _
  rw [inverse_deriv (hf.integrable_weighted ht i j) hm]
  unfold solve
  rw [funext (hf.weighted_dx ht i j a)]

/-- Every spatial derivative may be passed to the source. -/
theorem Source.solve_jet (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx)
    (l : List Idx) :
    xDeriv l (solve i j f t) = solve i j (jet l f) t := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [xDeriv, ih]
    exact (hf.spatial l).solve_dx ht i j a

/-- Inversion of the unweighted spatial Fourier transform. -/
theorem Source.inverse_hat (hf : Source S f) (ht : t ∈ Icc 0 S) :
    𝓕⁻ (hat (f t)) = toComplex (f t) :=
  (Complex.continuous_ofReal.comp (hf.smooth t ht).continuous).fourierInv_fourier_eq
    (hf.integrable ht) (hf.integrable_hat ht)

/-- Integrability of the inverse transform integrand at each point. -/
theorem inverse_integrable {g : Vel → ℂ} (hg : Integrable g) (x : Vel) :
    Integrable (fun k => Real.fourierChar ⟪k, x⟫ • g k) := by
  have h := (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ Vel)
    Real.continuous_fourierChar continuous_inner (-x)).mpr hg
  simpa using! h

/-- The multiplier gives the Poisson equation pointwise. -/
theorem Source.poisson (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) (x : Vel) :
    (∑ a : Idx, xDeriv [a,a] (solve i j f t) x) = - xDeriv [i,j] (f t) x := by
  have h (k : Vel) : (∑ a : Idx, weighted i j (jet [a,a] f t) k) =
      -hat (jet [i,j] f t) k := by
    have he (a : Idx) : weighted i j (jet [a,a] f t) k =
        freq a k * freq a k * weighted i j (f t) k := by
      change weighted i j (dx a (dx a f) t) k = _
      rw [(hf.coord a).weighted_dx ht, hf.weighted_dx ht, mul_assoc]
    simp_rw [he]
    rw [← Finset.sum_mul, weighted, Pi.mul_apply, ← mul_assoc, coeff_laplacian]
    change _ = -hat (dx i (dx j f) t) k
    rw [(hf.coord j).hat_dx ht, hf.hat_dx ht, neg_mul, mul_assoc]
  have h₂ : (∑ a : Idx, 𝓕⁻ (weighted i j (jet [a,a] f t)) x) =
      -(toComplex (jet [i,j] f t) x) := by
    rw [← (hf.spatial [i,j]).inverse_hat ht]
    simp_rw [Real.fourierInv_eq]
    rw [← integral_finsetSum _ fun a _ =>
      inverse_integrable ((hf.spatial [a,a]).integrable_weighted ht i j) x]
    simp_rw [← Finset.smul_sum, h, smul_neg, integral_neg]
  have h₃ := congrArg Complex.re h₂
  rw [Complex.re_sum, Complex.neg_re] at h₃
  simp_rw [hf.solve_jet ht]
  exact h₃

end BoltzmannBlowup.Fluid.Pressure
