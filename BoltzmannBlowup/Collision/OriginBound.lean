module

public import BoltzmannBlowup.Collision.Product
public import BoltzmannBlowup.Collision.OriginFrame

/-!
# The integrability input for the gain in (1.3)

Integrate first over the incoming velocity in a frame adapted to the
scattering direction. The resulting constant is independent of that
direction, so integrating over the finite sphere introduces no singularity.

§2.6, the gain estimate for `eq:sing` (1.3). Main declarations `frame_integrable`,
`static_gain_integrable` and `breakdown_of_barriers`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- The angular measure used in the collision operator in (1.1). -/
def scattering : Measure (Metric.sphere (0 : Vel) 1) :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure Vel).toSphere

/-- The normalised angular measure has finite mass. -/
instance scattering_finite : IsFiniteMeasure scattering := by
  constructor
  unfold scattering
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (ENNReal.ofReal_pos.mpr (by positivity))) (measure_lt_top _ _)

/-- The product majorant integrates with respect to the true collision measure. -/
theorem frame_integrable :
    Integrable (fun z : CollisionSpace => frameWeight z.2 z.1) collisionMeasure := by
  obtain ⟨C, hC⟩ := frame_integrals
  have hm : Measurable (fun z : CollisionSpace => frameWeight z.2 z.1) := by
    unfold frameWeight
    fun_prop
  change Integrable _ ((volume : Measure Vel).prod scattering)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun σ => (hC σ).1, ?_⟩
  have he (σ : Metric.sphere (0 : Vel) 1) :
      (∫ w : Vel, ‖frameWeight σ w‖) = C := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (frameWeight_nonneg _ _)]
    exact (hC σ).2
  simp only [he]
  exact integrable_const C

/-- All admissible hard potentials have finite gain on the profile at v = 0. -/
theorem static_gain_integrable (k : Kernel) :
    Integrable (gainIntegrand k (profile k)) collisionMeasure := by
  have hm : Measurable (gainIntegrand k (profile k)) := by
    have hs := speed_measurable k
    unfold gainIntegrand profile bracket postV postW
    fun_prop
  refine (frame_integrable.const_mul 32).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hn : 0 ≤ gainIntegrand k (profile k) z :=
    mul_nonneg (speed_nonneg k _) (mul_nonneg (profile_pos k _).le (profile_pos k _).le)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact gain_integrand_le k z.1 z.2

/-- The two singularity limits (1.3) from the trace equation and (2.6).
No assumption on the collision integral or a gain bound remains. -/
theorem breakdown_of_barriers (k : Kernel) (f : Gas) {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      Measurable (f t 0) ∧
      (∀ w, c * free k d t 0 w ≤ f t 0 w) ∧
      (∀ w, f t 0 w ≤ 2 * d * profile k w * Real.exp (-(‖(1 - t) • w‖ ^ 2))) ∧
      HasDerivAt (fun s => f s 0 0) (originGain k f t - f t 0 0 * frequency k f t) t) :
    PointwiseBreakdown k f :=
  singularity_of_barriers k f hd hc (static_gain_integrable k) h

end BoltzmannBlowup
