module

public import BoltzmannBlowup.Fluid.Pressure.Time
public import BoltzmannBlowup.Fluid.Classical.Integral

/-!
# Spatial derivatives and L² regularity of time primitives

The integrated equations for `eq:NS` are valid on the full closed
slab of `sec:regular`. Spatial differentiation commutes with integration, and the L²
bounds persist by Cauchy–Schwarz in time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

variable {S t : ℝ} {f : Scalar}

private theorem primitive_step (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) (x : Vel) :
    HasFDerivAt (primitive f t) (∫ s in Icc 0 t, fderiv ℝ (f s) x) x ∧
    IntegrableOn (fun s => fderiv ℝ (f s) x) (Icc 0 t) := by
  choose B _ hb using fun i => (hf.coord i).bounded
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc 0 t), Differentiable ℝ (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hf.smooth s ⟨hs.1, hs.2.trans ht.2⟩).differentiable (by simp)
  have hm := fun y => (time_int hf ht y).aestronglyMeasurable
  have hfm := Classical.derivative_measurable hdiff hm x
  have hbound : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ y ∈ (univ : Set Vel),
      ‖fderiv ℝ (f s) y‖ ≤ ∑ i, B i := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro y _
    refine (norm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs]
    exact hb i s ⟨hs.1, hs.2.trans ht.2⟩ y
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => f s y) (F' := fun y s => fderiv ℝ (f s) y)
    univ_mem (Eventually.of_forall hm) (time_int hf ht x) hfm hbound
    (integrableOn_const measure_Icc_lt_top.ne) ?_,
    IntegrableOn.of_bound measure_Icc_lt_top hfm (∑ i, B i)
      (hbound.mono fun _ h => h x trivial)⟩
  exact hdiff.mono fun _ h y _ => (h y).hasFDerivAt

/-- Spatial differentiability of the time primitive. -/
theorem primitive_diff (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) :
    Differentiable ℝ (primitive f t) :=
  fun x => (primitive_step hf ht x).1.differentiableAt

/-- Pass an arbitrary spatial derivative through the time integral. -/
theorem primitive_jet (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) (l : List Idx) :
    xDeriv l (primitive f t) = primitive (jet l f) t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    obtain ⟨hd, hi⟩ := primitive_step (hf.spatial l) ht x
    simp only [xDeriv, ih]
    rw [hd.fderiv, ContinuousLinearMap.integral_apply hi]
    rfl

/-- Uniform L² bounds on slices imply absolute integrability of the
square in space and time. -/
theorem slab_square (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) :
    Integrable (fun z : ℝ × Vel => f z.1 z.2 ^ 2) (slab t) := by
  obtain ⟨B, _, h⟩ := hf.regular.bounds []
  refine integrable_slab (F := fun s x => f s x ^ 2) (B := B)
    (measurable_slab (hf.joint.pow 2) ht) ?_
  intro s hs
  obtain ⟨_, hi, hb⟩ := h s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨hi, ?_⟩
  simp only [Real.norm_eq_abs, abs_sq]
  exact hb

private theorem cs_time {u : ℝ → ℝ} (h : MemLp u 2 (volume.restrict (Icc 0 t))) :
    (∫ s in Icc 0 t, u s)^2 ≤ volume.real (Icc 0 t) * ∫ s in Icc 0 t, u s ^ 2 := by
  have h₀ : MemLp u (ENNReal.ofReal 2) (volume.restrict (Icc 0 t)) := by
    norm_num; exact h
  have h₁ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) h₀
  have h₂ := norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 t)) u
  simp only [norm_one, one_mul, one_pow, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    setIntegral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at h₁
  rw [Real.norm_eq_abs] at h₂
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (h₂.trans h₁) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h₃

/-- The time primitive is still square integrable in space. -/
theorem primitive_mem (hf : SobolevSlab S f) (ht : t ∈ Icc 0 S) :
    MemLp (primitive f t) 2 volume := by
  have hm := (primitive_diff hf ht).continuous.aestronglyMeasurable (μ := volume)
  have hi := slab_square hf ht
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (hi.integral_prod_right.const_mul (volume.real (Icc 0 t))).mono'
    ((primitive_diff hf ht).continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards [hi.prod_left_ae] with x hx
  rw [Real.norm_eq_abs, abs_sq]
  exact cs_time ((memLp_two_iff_integrable_sq (time_int hf ht x).aestronglyMeasurable).mpr hx)

end BoltzmannBlowup.Fluid.Pressure
