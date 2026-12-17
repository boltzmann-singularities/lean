module

public import BoltzmannSoft.Phase.Linearity
public import BoltzmannSoft.Phase.TimeTransport
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hilbert-space meaning of phase Sobolev continuity

Theorem 1 (`theo:main`, §2.4) requires strong H^s continuity. For
integrable densities, the Fourier formulation of `PhaseContinuousOn`
is equivalent to continuity in ordinary L² of the weighted Fourier
representative. The theorems `phaseSobolevL2_dist_sq` and
`phaseContinuousOn_iff_continuous` make this identification explicit.
Null-set changes of the density preserve its transform.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

variable {s : ℝ} {f g : Vel × Vel → ℝ}

/-- The iterated Fourier transform of an integrable density does not
depend on a representative, including on exceptional velocity slices. -/
theorem realPhaseFourier_congr_ae (he : f =ᵐ[volume.prod volume] g) :
    realPhaseFourier f = realPhaseFourier g := by
  have hs : ∀ᵐ v, ∀ᵐ x, f (x,v) = g (x,v) :=
    Measure.ae_ae_of_ae_prod
      (he.comp_tendsto Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae)
  funext p
  unfold realPhaseFourier phaseFourier
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [hs] with v hv
  congr 1
  unfold spatialTransform
  rw [Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])

/-- Integrability of the density suffices for measurability of its
transform, even without a pointwise Borel hypothesis. -/
theorem realPhaseFourier_measurable (hf : Integrable f (volume.prod volume)) :
    Measurable (realPhaseFourier f) := by
  rw [realPhaseFourier_congr_ae hf.aestronglyMeasurable.ae_eq_mk]
  exact phase_fourier_measurable hf.aestronglyMeasurable.measurable_mk.complex_ofReal

/-- The function representing f in the L² model of H^s. -/
def weightedTransform (s : ℝ) (f : Vel × Vel → ℝ) (p : Vel × Vel) : ℂ :=
  Real.sqrt (phaseWeight s p) • realPhaseFourier f p

private theorem weightedTransform_sq (s : ℝ) (f : Vel × Vel → ℝ) (p : Vel × Vel) :
    ‖weightedTransform s f p‖ ^ 2 = phaseWeight s p * ‖realPhaseFourier f p‖ ^ 2 := by
  rw [weightedTransform, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (phaseWeight_nonneg _ _)]

/-- A density in the integrable Sobolev class has square-integrable
weighted Fourier transform. -/
theorem IntegrablePhaseSobolev.weighted_memLp (hf : IntegrablePhaseSobolev s f) :
    MemLp (weightedTransform s f) 2 (volume.prod volume) := by
  have hm : Measurable (weightedTransform s f) := by
    have h := realPhaseFourier_measurable hf.1
    unfold weightedTransform phaseWeight
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [weightedTransform_sq]
  exact hf.2.2

/-- A phase density in the L² model of H^s, modulo equality almost everywhere. -/
def phaseSobolevL2 (hf : IntegrablePhaseSobolev s f) :
    Lp (α := Vel × Vel) ℂ 2 (volume.prod volume) :=
  hf.weighted_memLp.toLp _

/-- The difference in the Fourier formula for continuity always has
integrable weighted square. -/
theorem phaseSobolev_gap_integrable (hf : IntegrablePhaseSobolev s f)
    (hg : IntegrablePhaseSobolev s g) :
    Integrable (phaseGapDensity s (realPhaseFourier f) (realPhaseFourier g)) (volume.prod volume) :=
  phase_gap_integrable (realPhaseFourier_measurable hf.1) (realPhaseFourier_measurable hg.1)
    hf.2.2 hg.2.2

/-- Hilbert distance squared is exactly the integral in the statement
of phase Sobolev continuity. -/
theorem phaseSobolevL2_dist_sq (hf : IntegrablePhaseSobolev s f)
    (hg : IntegrablePhaseSobolev s g) :
    dist (phaseSobolevL2 hf) (phaseSobolevL2 hg) ^ 2 =
      ∫ p, phaseGapDensity s (realPhaseFourier f) (realPhaseFourier g) p ∂volume.prod volume := by
  rw [phaseSobolevL2, phaseSobolevL2, dist_eq_norm, ← hf.weighted_memLp.toLp_sub hg.weighted_memLp,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.weighted_memLp.sub hg.weighted_memLp).coeFn_toLp] with p hp
  rw [real_inner_self_eq_norm_sq, hp, Pi.sub_apply, weightedTransform, weightedTransform,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (phaseWeight_nonneg _ _)]
  rfl

/-- The H^s continuity condition is precisely continuity into the
Hilbert space of square-integrable weighted Fourier transforms.
The subtype of times gives the relative topology at endpoints. -/
theorem phaseContinuousOn_iff_continuous {S : Set ℝ} {F : ℝ → Vel × Vel → ℝ} :
    PhaseContinuousOn s F S ↔ ∃ h : ∀ t ∈ S, IntegrablePhaseSobolev s (F t),
      Continuous (fun t : S => phaseSobolevL2 (h t t.property)) := by
  constructor
  · rintro ⟨hF,h⟩
    refine ⟨hF,continuous_iff_continuousAt.mpr fun t => ?_⟩
    have ht := h t t.property
    rw [nhdsWithin_eq_map_subtype_coe t.property, tendsto_map'_iff] at ht
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hsq : Tendsto (fun u : S => dist (phaseSobolevL2 (hF u u.property))
        (phaseSobolevL2 (hF t t.property)) ^ 2) (𝓝 t) (𝓝 0) := by
      simp only [phaseSobolevL2_dist_sq]
      exact ht
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsq.sqrt
  · rintro ⟨hF,h⟩
    refine ⟨hF,fun t ht => ?_⟩
    rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff]
    have hl := (tendsto_iff_dist_tendsto_zero.mp (h.tendsto ⟨t,ht⟩)).pow 2
    simp only [phaseSobolevL2_dist_sq, zero_pow (by decide : 2 ≠ 0)] at hl
    exact hl

end BoltzmannSoft
