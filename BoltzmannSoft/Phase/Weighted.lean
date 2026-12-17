module

public import BoltzmannSoft.Phase.Estimate
public import BoltzmannSoft.Phase.Linearity
public import BoltzmannSoft.Phase.Time

/-!
# Critical phase Sobolev continuity from a weighted mass estimate

Theorem 1 (`theo:main`, §2.4). To pass from the derivative estimates to
the endpoint, `DerivativeControl.sobolev` applies Plancherel to
directional differences on dyadic frequency bands. This replaces the
velocity partition and interpolation in the paper. The resulting
weighted mass bound and (`eq:sup`, (2.7)) give
`phaseContinuous_of_energy` by dominated convergence, including when
the exact exponent s* is an integer.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric Set Topology BoltzmannSoft.Regular

namespace BoltzmannSoft.PhaseDifference

variable {k : Kernel} {M : ℝ} {F : Phase → ℝ}

/-- A uniform constant depending only on the Sobolev order and the two
derivative bounds. It is also used for differences between time slices. -/
def energyConstant (k : Kernel) (M : ℝ) : ℝ :=
  (4 * (1 + (Module.finrank ℝ EuclideanPhase : ℝ))) ^ sobolevIndex k *
    (M + (Module.finrank ℝ EuclideanPhase : ℝ) * (4 * pairedConstant M))

/-- A single slice with the two derivative bounds and finite absolute
weighted mass has finite phase Sobolev norm at s*. -/
theorem DerivativeControl.sobolev (hF : DerivativeControl k M F)
    (hi : Integrable (weightedMass F) (volume.prod volume)) :
    IntegrablePhaseSobolev (sobolevIndex k) F ∧
    (∫ p, phaseWeight (sobolevIndex k) p * ‖realPhaseFourier F p‖ ^ 2 ∂volume.prod volume) ≤
      energyConstant k M * ∫ z, weightedMass F z ∂volume.prod volume := by
  obtain ⟨h₁,h₂,hE⟩ := hF.mass hi
  let f : EuclideanPhase → ℂ := fun z => (F z.ofLp : ℂ)
  have hm : Measurable (fun z => (F z : ℂ)) := hF.smooth.continuous.measurable.complex_ofReal
  have h₁' : Integrable f :=
    (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable h₁.ofReal
  have h₂' : Integrable (fun z => ‖f z‖ ^ 2) := by
    simp only [f, Complex.norm_real]
    exact (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₂)
  have heq : (∫ z, ‖f z‖ ^ 2) = ∫ z, ‖F z‖ ^ 2 ∂volume.prod volume := by
    simp only [f, Complex.norm_real]
    exact integral_ofLp (fun z => ‖F z‖ ^ 2)
  have hK := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (pairedConstant_nonneg hF.nonneg))
    (integral_nonneg (μ := volume.prod volume) (weightedMass_nonneg F))
  have hs : 0 ≤ sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
  obtain ⟨hI,hb⟩ := dyadic_sobolev hs h₁' h₂' hK (hF.dyadic_energy hi)
  refine ⟨⟨h₁,h₂,(phase_energy_iff hm h₁.ofReal _).mpr hI⟩, ?_⟩
  unfold realPhaseFourier energyConstant
  rw [phase_energy_eq hm h₁.ofReal, mul_assoc _ (M + _)]
  rw [heq] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_mul, mul_assoc (Module.finrank ℝ EuclideanPhase : ℝ)]
  exact add_le_add hE le_rfl

private theorem weightedMass_measurable (hF : Measurable F) : Measurable (weightedMass F) := by
  unfold weightedMass bracket
  fun_prop

private theorem weightedMass_sub (F G : Phase → ℝ) (z : Phase) :
    weightedMass (F-G) z ≤ weightedMass F z + weightedMass G z := by
  unfold weightedMass
  rw [Pi.sub_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)

/-- Continuity into the exact phase Sobolev space. The hypotheses only
require a common majorant for the absolute moment on the time set,
pointwise continuity and bounds on the values and tenth derivatives. -/
theorem phaseContinuous_of_energy {S : Set ℝ} {g : Field} {A : Phase → ℝ}
    (hA : Integrable A (volume.prod volume))
    (hb : ∀ t ∈ S, ∀ z, weightedMass (g t) z ≤ A z)
    (hc : ∀ z, ContinuousOn (fun t => g t z) S)
    (hd : ∀ t ∈ S, DerivativeControl k M (g t)) :
    PhaseContinuousOn (sobolevIndex k) g S := by
  have hm (t : ℝ) (ht : t ∈ S) := (hd t ht).smooth.continuous.measurable
  have hi (t : ℝ) (ht : t ∈ S) : Integrable (weightedMass (g t)) (volume.prod volume) := by
    refine hA.mono' (weightedMass_measurable (hm t ht)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (weightedMass_nonneg _ _)]
    exact hb t ht z
  have h₁ (t : ℝ) (ht : t ∈ S) := ((hd t ht).mass (hi t ht)).1
  refine ⟨fun t ht => ((hd t ht).sobolev (hi t ht)).1, ?_⟩
  intro t ht
  let W := fun u => weightedMass (g u - g t)
  have hW (u : ℝ) (hu : u ∈ S) : Integrable (W u) (volume.prod volume) := by
    refine ((hi u hu).add (hi t ht)).mono'
      (weightedMass_measurable ((hm u hu).sub (hm t ht))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (weightedMass_nonneg _ _)]
    exact weightedMass_sub _ _ _
  have hlim : Tendsto (fun u => ∫ z, W u z ∂volume.prod volume) (𝓝[S] t) (𝓝 0) := by
    rw [← integral_zero Phase ℝ (μ := volume.prod volume)]
    refine tendsto_integral_filter_of_dominated_convergence (A + A) ?_ ?_ (hA.add hA)
      (ae_of_all _ fun z => ?_)
    · filter_upwards [eventually_mem_nhdsWithin] with u hu using (hW u hu).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with u hu
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (weightedMass_nonneg _ _)]
      exact (weightedMass_sub _ _ _).trans (add_le_add (hb u hu z) (hb t ht z))
    · simpa only [W, weightedMass, Pi.sub_apply, sub_self, abs_zero, zero_mul] using
        (((hc z t ht).tendsto.sub_const (g t z)).abs.mul_const (bracket z.2 ^ 2))
  have hbound := hlim.const_mul (energyConstant k (M+M))
  rw [mul_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · exact Eventually.of_forall fun _ =>
      integral_nonneg fun _ => mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  have h := (((hd u hu).sub (hd t ht)).sobolev (hW u hu)).2
  simp_rw [realPhaseFourier_sub (hm u hu) (hm t ht) (h₁ u hu) (h₁ t ht)] at h
  exact h

end BoltzmannSoft.PhaseDifference
