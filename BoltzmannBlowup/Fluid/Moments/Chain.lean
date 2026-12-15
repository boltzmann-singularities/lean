module

public import BoltzmannBlowup.Fluid.Moments.Dissipation

/-!
# Entropy chain rule on characteristics

In the proof of `th:main` (i) in `sec:perturbation`, the transport
derivative can fail to exist at the exceptional time. Recover the entropy
integral from the two regular pieces, using the same characteristic value
on the common boundary and the integrability of the signed derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D t : ℝ} {F : Gas}

/-- The entropy derivative in initial coordinates with the kinetic scaling. -/
def movingRate (ε : ℝ) (F : Gas) (p : ℝ × Phase) :=
  moving ε (Mild.signed ε F) p.1 p.2.1 p.2.2 *
    logRatio p.2.2 (moving ε F p.1 p.2.1 p.2.2)

/-- The moving rate equals the scaled, transported Eulerian integrand. -/
theorem movingRate_eq (ε : ℝ) (F : Gas) (t : ℝ) (z : Phase) :
    movingRate ε F (t,z) = (ε ^ 2)⁻¹ * phaseRate (F t) (freeX ε t z.1 z.2,z.2) := by
  simp only [movingRate, moving, Mild.signed, phaseRate, entropyRate, mul_assoc]

namespace Control

/-- The logarithm along one characteristic is continuous and finite. -/
theorem log_line (h : Control ε T U B c D F) (y v : Vel) :
    ContinuousOn (fun t => logRatio v (moving ε F t y v)) (Icc 0 U) := by
  have hf := h.joint.line ε y v
  exact (hf.div_const (M v)).log fun t ht =>
    (div_pos (h.positive ht _ _) (M_pos _)).ne'

/-- The characteristic chain rule in integral form. -/
theorem chain (h : Control ε T U B c D F) (ht : t ∈ Icc 0 U) (z : Phase) :
    density (moving ε F t) z = density (F 0) z + ∫ s in Icc 0 t, movingRate ε F (s,z) := by
  have hc : ContinuousOn (fun s => moving ε F s z.1 z.2) (Icc 0 U) :=
    h.joint.line ε z.1 z.2
  have hl := h.log_line z.1 z.2
  have he : ContinuousOn (fun s => density (moving ε F s) z) (Icc 0 U) :=
    ((hc.mul hl).sub hc).add continuousOn_const
  have hi : IntegrableOn (fun s => movingRate ε F (s,z)) (Icc 0 U) :=
    (h.integrable z.1 z.2).mul_continuousOn hl isCompact_Icc
  have hd (s : ℝ) (hs : s ∈ Mild.regularTimes T U) :
      HasDerivWithinAt (fun u => density (moving ε F u) z)
        (movingRate ε F (s,z)) (Icc 0 U) s := by
    have h₁ := h.flow s hs.1 hs.2 z.1 z.2
    have h₂ := entropyTerm_deriv z.2 (h.positive hs.1 (freeX ε s z.1 z.2) z.2)
    rw [movingRate, mul_comm]
    exact h₂.comp_hasDerivWithinAt s h₁
  have hh := Mild.recover_integral h.focus he hi hd t ht
  simpa only [density,moving,Mild.freeX_zero] using hh

/-- Spacetime absolute integrability of the characteristic entropy derivative. -/
theorem movingRate_int (h : Control ε T U B c D F) :
    Integrable (movingRate ε F) ((volume.restrict (Icc 0 U)).prod (volume.prod volume)) := by
  let μ := (volume.restrict (Icc 0 U)).prod ((volume : Measure Vel).prod (volume : Measure Vel))
  obtain ⟨K,hK⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hs := hK.signed_source h.knudsen h.radius h.toSolution.weighted
  have hm := source_meas (moving_source hs ε)
  have hF : AEMeasurable (fun p : ℝ × Phase => moving ε F p.1 p.2.1 p.2.2) μ := by
    have he := joint_extend h.endpoint (moving_joint h.joint ε)
    refine (Measurable.aemeasurable he).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Mild.ae_regularTimes T U)] with p hp
    exact congrFun (congrFun (extend_eq _ hp.1) _) _
  have hl : AEMeasurable (fun p : ℝ × Phase => logRatio p.2.2 (moving ε F p.1 p.2.1 p.2.2)) μ :=
    (hF.div (continuous_M.measurable.comp measurable_snd.snd).aemeasurable).log
  refine (h.moving_int.const_mul (logConstant c (2*B))).mono'
    (hm.mul hl.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Mild.ae_regularTimes T U)] with p hp
  simp only [movingRate, Real.norm_eq_abs, abs_mul, movingWeight, phaseWeight, ← mul_assoc]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.log_le hp.1 _ _) (abs_nonneg _)

/-- Space integration at a regular time identifies the signed rate. -/
theorem movingRate_total (h : Control ε T U B c D F) (ht : t ∈ Mild.regularTimes T U) :
    (∫ z, movingRate ε F (t,z) ∂volume.prod volume) = -(ε ^ 2)⁻¹ * dissipation (F t) := by
  simp_rw [movingRate_eq]
  rw [integral_const_mul]
  have he : (∫ z : Phase, phaseRate (F t) (freeX ε t z.1 z.2,z.2) ∂volume.prod volume) =
      ∫ z, phaseRate (F t) z ∂volume.prod volume :=
    integral_flight_shear (t / ε) _
  rw [he, (h.production_eq ht).2, neg_mul_neg]

/-- The total dissipation is integrable in time on the closed slab. -/
theorem dissipation_int (h : Control ε T U B c D F) :
    IntegrableOn (fun t => dissipation (F t)) (Icc 0 U) := by
  refine (h.movingRate_int.integral_prod_left.const_mul (-(ε ^ 2))).congr ?_
  filter_upwards [Mild.ae_regularTimes T U] with s hs
  rw [h.movingRate_total hs, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀
    (pow_ne_zero _ h.knudsen.ne'), one_mul]

end Control

end BoltzmannBlowup.Fluid.Moments
