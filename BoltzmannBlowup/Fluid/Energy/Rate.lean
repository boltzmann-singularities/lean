module

public import BoltzmannBlowup.Fluid.Energy.Transport

/-!
# Integrability of the energy rate

For `sec:regular`, the exponentially weighted derivative of a square
has a well-defined space-time integral. The proof of `squareRate_integrable`
uses only uniform L² bounds on the fluctuation and its source. It does
not require a common decaying spatial majorant for the time slices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

/-- Pointwise derivative of the square, after multiplication by
the integrating factor. -/
def squareRate (c : ℝ) (f q : Series) : Series := fun t z =>
  Real.exp (-c * t) * (f t z * (2 * q t z - c * f t z))

/-- The integrated energy rate of a single word of derivatives. -/
def rate (c : ℝ) (f q : Series) (t : ℝ) : ℝ :=
  ∫ z, squareRate c f q t z ∂phaseVolume

variable {A B S c t : ℝ} {f q : Series}

/-- The exponential factor is bounded by one at nonnegative times. -/
theorem discount_le (hc : 0 ≤ c) (ht : 0 ≤ t) : Real.exp (-c * t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)

/-- Scalar product expression for the integrated energy rate. -/
theorem rate_eq (c : ℝ) (hf : SquareBound phaseVolume (f t) A)
    (hq : SquareBound phaseVolume (q t) B) :
    rate c f q t = Real.exp (-c * t) *
      (2 * (∫ z, f t z * q t z ∂phaseVolume) - c * ∫ z, f t z ^ 2 ∂phaseVolume) := by
  have hid (z : Phase) :
      f t z * (2 * q t z - c * f t z) = 2 * (f t z * q t z) - c * f t z ^ 2 := by ring
  unfold rate squareRate
  simp_rw [hid]
  rw [integral_const_mul, integral_sub ((hf.mul hq).const_mul 2) (hf.int.const_mul c),
    integral_const_mul, integral_const_mul]

/-- Joint continuity of the local energy rate. -/
theorem continuousOn_squareRate (c : ℝ) (hf : Strip S f) (hq : Strip S q) :
    ContinuousOn (Function.uncurry (squareRate c f q)) (Icc 0 S ×ˢ univ) := by
  have h : Continuous (fun p : ℝ × Phase => Real.exp (-c * p.1)) := by fun_prop
  exact h.continuousOn.mul (hf.cont.mul ((hq.cont.const_mul 2).sub (hf.cont.const_mul c)))

private theorem rate_integral_norm (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : SquareBound phaseVolume (f t) A) (hq : SquareBound phaseVolume (q t) B) :
    Integrable (squareRate c f q t) phaseVolume ∧
    (∫ z, ‖squareRate c f q t z‖ ∂phaseVolume) ≤ A + 2 * (2 ^ 2 * B + c ^ 2 * A) := by
  have h := (hq.scale 2).sub (hf.scale c)
  refine ⟨(hf.mul h).const_mul _, ?_⟩
  unfold squareRate
  simp_rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [integral_const_mul]
  refine (mul_le_of_le_one_left (integral_nonneg fun _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (discount_le hc ht)).trans ?_
  simpa only [norm_mul] using hf.integral_norm_mul h

/-- A continuous family with uniformly bounded L¹ norms on a compact time
interval is jointly integrable. -/
theorem integrable_time_phase {C : ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (hi : ∀ t ∈ Icc 0 S, Integrable (f t) phaseVolume ∧
      (∫ z, ‖f t z‖ ∂phaseVolume) ≤ C) :
    Integrable (Function.uncurry f) ((volume.restrict (Icc 0 S)).prod phaseVolume) := by
  have hm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 S)).prod phaseVolume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hi s hs).1
  · refine IntegrableOn.of_bound measure_Icc_lt_top hm.norm.integral_prod_right' C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hi s hs).2

/-- Absolute space-time integrability of the derivative of the square. -/
theorem squareRate_integrable (hc : 0 ≤ c) (hf : Strip S f) (hq : Strip S q)
    (hA : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (f t) A)
    (hB : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (q t) B) :
    Integrable (Function.uncurry (squareRate c f q))
      ((volume.restrict (Icc 0 S)).prod phaseVolume) :=
  integrable_time_phase (continuousOn_squareRate c hf hq)
    (fun t ht => rate_integral_norm hc ht.1 (hA t ht) (hB t ht))

/-- In particular the phase integral can be integrated over time. -/
theorem rate_integrableOn (hc : 0 ≤ c) (hf : Strip S f) (hq : Strip S q)
    (hA : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (f t) A)
    (hB : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (q t) B) :
    IntegrableOn (rate c f q) (Icc 0 S) :=
  (squareRate_integrable hc hf hq hA hB).integral_prod_left

end BoltzmannBlowup.Fluid.Energy
