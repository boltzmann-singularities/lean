module

public import BoltzmannSoft.Phase.Fourier

/-!
# The mixed norm in Theorem 1, `eq:sob` (1.4)

Section 2.6. The physical velocity variable is retained in `spatialEnergy`. We first apply
Plancherel in space, then in velocity to show that the full phase Sobolev
hypothesis implies finiteness of the mixed norm at all smaller nonnegative
orders. Both steps use classical Fourier integrals on integrable functions.

Main declarations `mixedNorm`, `phase_to_spatial` and `spatialEnergy_integrable`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

/-- Density of the squared mixed L²_v H^s_x norm, integrated over (ξ,v). -/
def spatialEnergy (s : ℝ) (g : Vel × Vel → ℝ) (p : Vel × Vel) : ℝ :=
  (1 + ‖p.1‖ ^ 2) ^ s * ‖spatialTransform (fun z => (g z : ℂ)) p‖ ^ 2

/-- The mixed L²_v H^s_x norm for an integrable phase density of finite spatial energy. -/
def mixedNorm (s : ℝ) (g : Vel × Vel → ℝ) : ℝ :=
  Real.sqrt (∫ p, spatialEnergy s g p ∂volume.prod volume)

/-- Finiteness and infinite upper limit in (1.4), when χ is one on a neighbourhood of zero. -/
def MixedBlowup (f : Gas) (s : ℝ) (χ : Vel × Vel → ℝ) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, Integrable (spatialEnergy s (fun p => χ p * f t p.1 p.2))
    (volume.prod volume)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    M < mixedNorm s (fun p => χ p * f t p.1 p.2)

/-- Nonnegativity of the density of the squared mixed norm. -/
theorem spatialEnergy_nonneg (s : ℝ) (g : Vel × Vel → ℝ) (p : Vel × Vel) :
    0 ≤ spatialEnergy s g p := by
  unfold spatialEnergy
  positivity

/-- Squaring the mixed norm recovers its defining integral. -/
theorem mixedNorm_sq (s : ℝ) (g : Vel × Vel → ℝ) :
    mixedNorm s g ^ 2 = ∫ p, spatialEnergy s g p ∂volume.prod volume :=
  Real.sq_sqrt (integral_nonneg (spatialEnergy_nonneg s g))

/-- Spatial Plancherel on almost every velocity slice gives unweighted
square integrability of the partial transform. -/
theorem spatial_transform_sq_integrable {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (h₂ : MemLp f 2 (volume.prod volume)) :
    Integrable (fun z => ‖spatialTransform f z‖ ^ 2) (volume.prod volume) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp h₂
  have hs : ∀ᵐ v : Vel ∂volume, Integrable (fun ξ => ‖spatialTransform f (ξ, v)‖ ^ 2) ∧
      (∫ ξ, ‖spatialTransform f (ξ, v)‖ ^ 2) = ∫ x, ‖f (x, v)‖ ^ 2 := by
    filter_upwards [hi.prod_left_ae, hsq.prod_left_ae] with v hv hv'
    exact slice_plancherel hv hv'
  have hm' := ((spatialTransform_measurable hm).norm.pow_const (2 : ℕ))
  refine (integrable_prod_iff' hm'.aestronglyMeasurable).mpr ⟨hs.mono (fun _ h => h.1), ?_⟩
  refine hsq.integral_prod_right.congr ?_
  filter_upwards [hs] with v hv
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), hv.2]

/-- Velocity Plancherel transfers a weight depending only on ξ from the
joint transform to the mixed transform. -/
theorem phase_to_spatial {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (h₂ : MemLp f 2 (volume.prod volume)) (s : ℝ)
    (hs : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier f z‖ ^ 2)
      (volume.prod volume)) :
    Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2)
      (volume.prod volume) := by
  have hsq := spatial_transform_sq_integrable hm hi h₂
  have hw : Measurable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2) := by
    have hsm := spatialTransform_measurable hm
    fun_prop
  refine (integrable_prod_iff hw.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [hsq.prod_right_ae] with ξ hξ
    exact hξ.const_mul ((1 + ‖ξ‖ ^ 2) ^ s)
  · refine hs.integral_prod_left.congr ?_
    filter_upwards [hsq.prod_right_ae] with ξ hξ
    have he : (∫ η : Vel, ‖phaseFourier f (ξ, η)‖ ^ 2) =
        ∫ v, ‖spatialTransform f (ξ, v)‖ ^ 2 :=
      (slice_plancherel (spatial_transform_integrable hm hi ξ) hξ).2
    have hk (r : ℝ) : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * r ^ 2 := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg (hk _), integral_const_mul, he]

/-- The mixed norm is finite up to and including the full phase Sobolev order. -/
theorem spatialEnergy_integrable {g : Vel × Vel → ℝ} {s r : ℝ}
    (hm : Measurable g) (hg : IntegrablePhaseSobolev r g) (hs : 0 ≤ s) (hr : s ≤ r) :
    Integrable (spatialEnergy s g) (volume.prod volume) := by
  have hmc := hm.complex_ofReal
  refine phase_to_spatial hmc hg.1.ofReal hg.2.1.ofReal s ?_
  have hw : Measurable (fun z => (1 + ‖z.1‖ ^ 2) ^ s *
      ‖phaseFourier (fun p => (g p : ℂ)) z‖ ^ 2) := by
    have hphase := phase_fourier_measurable hmc
    fun_prop
  refine hg.2.2.mono' hw.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hr).trans
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) (hs.trans hr))

end BoltzmannSoft
