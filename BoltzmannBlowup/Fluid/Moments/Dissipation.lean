module

public import BoltzmannBlowup.Fluid.Moments.Production

/-!
# Space integration of the entropy dissipation

For the identity in `th:main` (i), the argument in `sec:perturbation`
starts with a production formula for almost every position. Its
nonnegativity and the bound for the signed source then justify the full
spatial integration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

variable {ε T U B c D t : ℝ} {F : Gas}

/-- The signed entropy rate on phase space before division by ε². -/
def phaseRate (f : Vel → Vel → ℝ) (z : Phase) := entropyRate (f z.1) z.2

/-- Production density on the full collision space including position. -/
def phaseProduction (f : Vel → Vel → ℝ) (z : Vel × Vel × CollisionSpace) :=
  production (f z.1) z.2

/-- Measurability of the signed entropy rate. -/
theorem phaseRate_meas {f : Vel → Vel → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (phaseRate f) :=
  (measurable_collision hf hf).mul (hf.div equilibrium_meas).log

/-- The dissipation is nonnegative for every positive input. -/
theorem dissipation_nonneg {f : Vel → Vel → ℝ} (hf : ∀ x v, 0 < f x v) :
    0 ≤ dissipation f :=
  integral_nonneg (fun z => production_nonneg (hf z.1) z.2)

namespace Control

/-- At regular times the entropy rate is absolutely integrable in phase space. -/
theorem phaseRate_int (h : Control ε T U B c D F) (ht : t ∈ Mild.regularTimes T U) :
    Integrable (phaseRate (F t)) (volume.prod volume) := by
  obtain ⟨K,_,hk⟩ := h.source_bound
  have hm := phaseRate_meas (h.joint.phase ht.1).measurable
  refine ((hk t ht).integrable.const_mul (logConstant c (2*B))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [phaseRate, entropyRate, Real.norm_eq_abs, abs_mul,
    phaseWeight, collision, ← mul_assoc]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.log_le ht.1 _ _) (abs_nonneg _)

/-- Spatially integrated form of the local entropy production identity.
Only the signed source appears on the right. -/
theorem production_eq (h : Control ε T U B c D F) (ht : t ∈ Mild.regularTimes T U) :
    Integrable (phaseProduction (F t)) (volume.prod collisionVolume) ∧
    dissipation (F t) = -(∫ z, phaseRate (F t) z ∂volume.prod volume) := by
  have hi := h.phaseRate_int ht
  have hlocal : ∀ᵐ x,
      Integrable (production (F t x)) collisionVolume ∧
      (∫ p, production (F t x) p ∂collisionVolume) = -(∫ v, entropyRate (F t x) v) := by
    filter_upwards [h.local_moment ht.1] with x hx
    exact local_identity hx (h.positive ht.1 x) (logConstant_pos _ _).le (h.log_le ht.1 x)
  have hm := production_meas (h.joint.phase ht.1).measurable
  have hn (z : Vel × Vel × CollisionSpace) : 0 ≤ phaseProduction (F t) z :=
    production_nonneg (h.positive ht.1 z.1) z.2
  have hp : Integrable (phaseProduction (F t)) (volume.prod collisionVolume) := by
    refine (integrate_bounds (u := phaseProduction (F t)) hm.aestronglyMeasurable hn
      hi.integral_prod_left.neg ?_).1
    filter_upwards [hlocal] with x hx
    exact ⟨hx.1,hx.2.le⟩
  refine ⟨hp,?_⟩
  change (∫ z, phaseProduction (F t) z ∂volume.prod collisionVolume) = _
  rw [integral_prod _ hp, integral_prod _ hi, ← integral_neg]
  exact integral_congr_ae (hlocal.mono fun _ hx => hx.2)

/-- Integrability of the full collision production for almost every time. -/
theorem production_ae (h : Control ε T U B c D F) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U),
      Integrable (phaseProduction (F t)) (volume.prod collisionVolume) :=
  (Mild.ae_regularTimes T U).mono fun _ ht => (h.production_eq ht).1

end Control

end BoltzmannBlowup.Fluid.Moments
