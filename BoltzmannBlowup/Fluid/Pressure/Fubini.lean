module

public import BoltzmannBlowup.Fluid.Pressure.Time
public import BoltzmannBlowup.Fluid.Pressure.Contraction

/-!
# Passing time integrals through the pressure operator

On the slab of `sec:regular`, a product rule for `eq:NS` supplies the integrated equation for
the tensor square. We apply Fubini in the spatial and frequency
variables separately. The latter application uses uniform Fourier
decay and the boundedness of the double Riesz symbol.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform Real
open BoltzmannBlowup.Fluid.Regular

variable {S t : ℝ} {f g : Scalar}

/-- Absolute integrability of the complexified tensor source. -/
theorem Source.slab_complex (hf : Source S f) (ht : t ∈ Icc 0 S) :
    Integrable (fun z : ℝ × Vel => toComplex (f z.1) z.2) (slab t) := by
  obtain ⟨B, _, hb⟩ := hf.one []
  have h : Integrable (Function.uncurry f) (slab t) :=
    integrable_slab (measurable_slab hf.joint ht)
      (fun s hs => hb s ⟨hs.1, hs.2.trans ht.2⟩)
  exact h.ofReal

private theorem measurable_weighted {F : Scalar} (hf : Continuous (Function.uncurry F))
    (i j : Idx) : Measurable (fun z : ℝ × Vel => weighted i j (F z.1) z.2) := by
  have hc : Continuous (fun z : (ℝ × Vel) × Vel =>
      Real.fourierChar (-⟪z.2, z.1.2⟫) • toComplex (F z.1.1) z.2) := by
    exact (Real.continuous_fourierChar.comp
      (continuous_snd.inner (continuous_snd.comp continuous_fst)).neg).smul
        (Complex.continuous_ofReal.comp (hf.comp (continuous_fst.fst.prodMk continuous_snd)))
  exact ((coeff_measurable i j).comp measurable_snd).mul
    hc.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_weighted_on (hf : Source S f) (ht : t ∈ Icc 0 S)
    (i j : Idx) :
    AEStronglyMeasurable (fun z : ℝ × Vel => weighted i j (f z.1) z.2) (slab t) := by
  let F : Scalar := fun s => f (max 0 (min S s))
  have hF : Continuous (Function.uncurry F) :=
    hf.joint.comp_continuous (f := fun z : ℝ × Vel => (max 0 (min S z.1), z.2))
      (by fun_prop) fun _ =>
        ⟨⟨le_max_left .., max_le (ht.1.trans ht.2) (min_le_left ..)⟩, trivial⟩
  rw [slab, Measure.restrict_prod_eq_prod_univ]
  refine (measurable_weighted hF i j).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  simp only [F, min_eq_right (hz.1.2.trans ht.2), max_eq_right hz.1.1]

/-- The weighted transform is integrable jointly in time and frequency. -/
theorem Source.slab_weighted (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    Integrable (fun z : ℝ × Vel => weighted i j (f z.1) z.2) (slab t) := by
  obtain ⟨B, _, h⟩ := hf.tail 0
  refine integrable_slab (F := fun s => weighted i j (f s))
    (B := ∫ k, B * Regular.tail k) (measurable_weighted_on hf ht i j) ?_
  intro s hs
  have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans ht.2⟩
  have hi := hf.integrable_weighted hs' i j
  refine ⟨hi, integral_mono hi.norm (integrable_tail.const_mul B) fun k =>
    (weighted_le _ _ _ _).trans ?_⟩
  simpa only [pow_zero, one_mul] using h s hs' k

private theorem integrable_char {F : ℝ → Vel → ℂ}
    (h : Integrable (Function.uncurry F) (slab t)) {c : Vel → Circle} (hc : Continuous c) :
    Integrable (Function.uncurry fun s x => c x • F s x) (slab t) := by
  refine h.mono ((hc.comp continuous_snd).aestronglyMeasurable.fun_smul
    h.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  exact (Circle.norm_smul _ _).le

private theorem weighted_integral (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    weighted i j (primitive f t) = fun k => ∫ s in Icc 0 t, weighted i j (f s) k := by
  funext k
  have hc : Continuous (fun x : Vel => Real.fourierChar (-⟪x, k⟫)) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
  have hi := integrable_char (F := fun s => toComplex (f s)) (hf.slab_complex ht) hc
  simp only [weighted, Pi.mul_apply, hat, Real.fourier_eq]
  rw [integral_const_mul, integral_integral_swap hi]
  simp only [Circle.smul_def, integral_smul, toComplex, integral_complex_ofReal, primitive]

/-- The classical pressure operation commutes with integration in time. -/
theorem Source.solve_primitive (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    solve i j (primitive f) t = primitive (solve i j f) t := by
  funext x
  have hc : Continuous (fun k : Vel => Real.fourierChar ⟪k, x⟫) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  have hi := integrable_char (F := fun s => weighted i j (f s))
    (hf.slab_weighted ht i j) hc
  simp only [solve, weighted_integral hf ht, Real.fourierInv_eq]
  unfold primitive
  simp only [solve, Real.fourierInv_eq]
  change _ = ∫ s in Icc 0 t, RCLike.re
    (∫ k, Real.fourierChar ⟪k, x⟫ • weighted i j (f s) k)
  rw [integral_re (f := fun s => ∫ k, Real.fourierChar ⟪k, x⟫ • weighted i j (f s) k)
    hi.integral_prod_left, integral_integral_swap hi]
  simp only [Circle.smul_def, integral_smul]
  rfl

/-- For an integrated equation between sources the pressure
contributions satisfy the corresponding integrated equation. -/
theorem Evolves.solve (h : Evolves S f g) (hf : Source S f) (hg : Source S g) (i j : Idx) :
    Evolves S (Pressure.solve i j f) (Pressure.solve i j g) := by
  intro t ht
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [← hg.solve_primitive ht i j]
  funext x
  simp only [Pi.sub_apply, Pressure.solve, ← h t ht, weighted_sub i j (hf.integrable ht)
    (hf.integrable hz), inverse_sub (hf.integrable_weighted ht i j)
    (hf.integrable_weighted hz i j), Complex.sub_re]

end BoltzmannBlowup.Fluid.Pressure
