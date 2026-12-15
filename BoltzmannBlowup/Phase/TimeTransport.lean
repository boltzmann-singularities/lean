module

public import BoltzmannBlowup.Phase.Euclidean
public import BoltzmannBlowup.Conservation.Transport

/-!
# Time-dependent transport in phase Sobolev spaces

The H^s continuity clause of Theorem 1 (`theo:main`, §2.5) uses the
action of free transport on both physical and Fourier variables.
`phase_fourier_transport` computes the dual shear with Mathlib's 2π
convention. The weight estimate is uniform on bounded time intervals.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- Continuity into H^s on S, in terms of the squared H^s distance
between the pointwise Fourier representatives on phase space. -/
def PhaseContinuousOn (s : ℝ) (F : ℝ → Vel × Vel → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, IntegrablePhaseSobolev s (F t)) ∧
  ∀ t ∈ S, Tendsto (fun u => ∫ p, phaseWeight s p *
    ‖phaseFourier (fun z => (F u z : ℂ)) p - phaseFourier (fun z => (F t z : ℂ)) p‖ ^ 2
      ∂volume.prod volume) (𝓝[S] t) (𝓝 0)

/-- Fourier-space action of free transport. -/
def phaseDrift (t : ℝ) (p : Vel × Vel) : Vel × Vel := (p.1, p.2 + t • p.1)

/-- Shearing twice adds the times of flight. -/
theorem phaseDrift_add (a b : ℝ) (p : Vel × Vel) :
    phaseDrift a (phaseDrift b p) = phaseDrift (a + b) p := by
  simp only [phaseDrift, add_smul, add_assoc, add_comm (a • p.1) (b • p.1)]

/-- The shear is the identity when no time has elapsed. -/
theorem phaseDrift_zero (p : Vel × Vel) : phaseDrift 0 p = p := by
  simp [phaseDrift]

/-- Free transport preserves volume in the dual variables. -/
theorem measurePreserving_phaseDrift (t : ℝ) :
    MeasurePreserving (phaseDrift t) (volume.prod volume) (volume.prod volume) := by
  have h : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  exact h.comp ((measurePreserving_flight_shear t).comp h)

/-- Integral change of variables for the Fourier-space shear. -/
theorem integral_phaseDrift (t : ℝ) (g : Vel × Vel → ℝ) :
    (∫ p, g (phaseDrift t p) ∂volume.prod volume) = ∫ p, g p ∂volume.prod volume := by
  let e : Vel × Vel ≃ᵐ Vel × Vel := MeasurableEquiv.prodComm
  exact (measurePreserving_phaseDrift t).integral_comp
    (e.trans ((flightShear t).trans e)).measurableEmbedding g

/-- The phase transform of a free transport shear at any real time. -/
theorem phase_fourier_transport (f : Vel × Vel → ℂ) (t : ℝ) (p : Vel × Vel) :
    phaseFourier (fun z => f (z.1 - t • z.2, z.2)) p = phaseFourier f (phaseDrift t p) := by
  have he (v : Vel) :
      spatialTransform (fun z => f (z.1 - t • z.2, z.2)) (p.1, v) =
      fourierChar ⟪-(t • v), p.1⟫ • spatialTransform f (p.1, v) := by
    simp only [sub_eq_add_neg]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume
      (innerₗ Vel) (fun x => f (x, v)) (-(t • v))) p.1
  rw [phaseFourier, phaseFourier, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change fourierChar (-⟪v, p.2⟫) • spatialTransform
    (fun z => f (z.1 - t • z.2, z.2)) (p.1, v) =
      fourierChar (-⟪v, p.2 + t • p.1⟫) • spatialTransform f (p.1, v)
  rw [he, smul_smul, ← AddChar.map_add_eq_mul, inner_neg_left, real_inner_smul_left,
    inner_add_right, real_inner_smul_right, neg_add]

/-- Joint continuity of the classical Fourier representative of an
integrable Borel phase density. -/
theorem phase_fourier_continuous {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) : Continuous (phaseFourier f) := by
  have h := slice_fourier_continuous
    ((WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hi)
  have he : phaseFourier f = 𝓕 (fun w : EuclideanPhase => f (WithLp.ofLp w)) ∘
      (WithLp.toLp 2) := funext (phaseFourier_eq_fourier hm hi)
  rw [he]
  exact h.comp (WithLp.prod_continuous_toLp 2 Vel Vel)

/-- Distortion of the Sobolev weight under free transport on a bounded slab. -/
theorem phaseWeight_drift {s t T : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ T) (p : Vel × Vel) :
    phaseWeight s (phaseDrift t p) ≤ (2 + 2 * T ^ 2) ^ s * phaseWeight s p := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hstep : ‖p.2 + t • p.1‖ ≤ ‖p.2‖ + T * ‖p.1‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have hbd : 1 + ‖p.1‖ ^ 2 + ‖p.2 + t • p.1‖ ^ 2 ≤
      (2 + 2 * T ^ 2) * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    nlinarith only [hsq, sq_nonneg (‖p.2‖ - T * ‖p.1‖), sq_nonneg T,
      sq_nonneg ‖p.1‖, sq_nonneg (T * ‖p.2‖)]
  unfold phaseWeight
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hbd hs

/-- The inverse distortion bound in a form convenient for integration. -/
theorem phaseWeight_le_drift {s t T : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ T) (p : Vel × Vel) :
    phaseWeight s p ≤ (2 + 2 * T ^ 2) ^ s * phaseWeight s (phaseDrift t p) := by
  have h := phaseWeight_drift hs (t := -t) (T := T) (by simpa using ht) (phaseDrift t p)
  simpa only [phaseDrift_add, neg_add_cancel, phaseDrift_zero] using h

/-- Free transport preserves the phase Sobolev class at each fixed time. -/
theorem IntegrablePhaseSobolev.shear {s : ℝ} {g : Vel × Vel → ℝ}
    (hg : IntegrablePhaseSobolev s g) (hs : 0 ≤ s) (hm : Measurable g) (t : ℝ) :
    IntegrablePhaseSobolev s (fun p => g (p.1 - t • p.2, p.2)) := by
  have hp : MeasurePreserving (fun p : Vel × Vel => (p.1 - t • p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
    simpa only [neg_smul, sub_eq_add_neg] using measurePreserving_flight_shear (-t)
  refine ⟨hp.integrable_comp_of_integrable hg.1, hg.2.1.comp_measurePreserving hp, ?_⟩
  let f := fun p => (g p : ℂ)
  have he : Measurable (fun p : Vel × Vel =>
      phaseWeight s p * ‖phaseFourier f (phaseDrift t p)‖ ^ 2) := by
    have hf := (phase_fourier_measurable hm.complex_ofReal).comp
      (measurePreserving_phaseDrift t).measurable
    unfold phaseWeight
    exact (by fun_prop : Measurable (fun p : Vel × Vel =>
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ s)).mul (hf.norm.pow_const (2 : ℕ))
  change Integrable (fun p => phaseWeight s p *
    ‖phaseFourier (fun z => f (z.1 - t • z.2, z.2)) p‖ ^ 2) (volume.prod volume)
  simp only [phase_fourier_transport]
  have hi := (measurePreserving_phaseDrift t).integrable_comp_of_integrable hg.2.2
  refine (hi.const_mul ((2 + 2 * |t| ^ 2) ^ s)).mono' he.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold phaseWeight; positivity)]
  simp only [Function.comp_apply, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phaseWeight_le_drift hs le_rfl p) (sq_nonneg _)

end BoltzmannBlowup
