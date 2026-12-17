module

public import BoltzmannSoft.Sobolev.Norm
public import BoltzmannSoft.Sobolev.Fourier
public import BoltzmannSoft.Spatial.LogDifference

/-!
# Localisation of the parallel stencils in Theorem 1

Section 2.6. The points in `eq:diff` (2.11) stay in the region where χ equals one
for all velocities in a fixed small ball. For `eq:sob` (1.4),
`spatial_stencil_bound` gives an almost-everywhere upper estimate with the
exact mesh h = τ^(1/η), using the finite energy of spatial slices.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped FourierTransform

namespace BoltzmannSoft

/-- Absolute difference at one end of the slab in (2.11). -/
def spatialStencil (k : Kernel) (b τ t : ℝ) (g : Vel × Vel → ℝ) (v : Vel) : ℝ :=
  |spatialDifference k (fun j => g (parallelPoint b j τ t v, v))|

/-- Integral of the squared mixed norm density over spatial frequencies. -/
def velocityEnergy (s : ℝ) (g : Vel × Vel → ℝ) (v : Vel) : ℝ :=
  ∫ ξ : Vel, spatialEnergy s g (ξ, v)

/-- The slice energy is nonnegative at every velocity. -/
theorem velocityEnergy_nonneg (s : ℝ) (g : Vel × Vel → ℝ) (v : Vel) :
    0 ≤ velocityEnergy s g v :=
  integral_nonneg fun _ => spatialEnergy_nonneg _ _ _

/-- Fubini recovers the squared mixed norm from the velocity energies. -/
theorem integral_velocityEnergy {s : ℝ} {g : Vel × Vel → ℝ}
    (he : Integrable (spatialEnergy s g) (volume.prod volume)) :
    (∫ v, velocityEnergy s g v) = mixedNorm s g ^ 2 := by
  rw [mixedNorm_sq, integral_prod_symm _ he]
  rfl

private theorem equal_stencil_values (k : Kernel) {u v : ℕ → ℝ}
    (h : ∀ j ≤ 3, u j = v j) : spatialDifference k u = spatialDifference k v := by
  rcases spatial_difference_cases k with ⟨_, hΔ⟩ | ⟨_, hΔ⟩ <;>
    simp only [hΔ, secondDiff, thirdDiff, h 0 (by decide), h 1 (by decide),
      h 2 (by decide), h 3 (by decide)]

private theorem parallelPoint_small {τ t b : ℝ} {v : Vel} {j : ℕ} (hj : j ≤ 3)
    (hτ : 0 < τ) (ht : t ∈ Icc (1 - τ) (1 - τ / 2)) (hv : ‖v‖ ≤ 1) :
    ‖parallelPoint b j τ t v‖ ≤ 3 * τ ^ b + τ := by
  have hstep : 0 ≤ τ ^ b := Real.rpow_nonneg hτ.le _
  unfold parallelPoint
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstep)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hstep
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hv).trans
      (by linarith only [ht.2, hτ])

/-- The cutoff can be removed simultaneously from both differences over
a velocity ball whose radius is positive and independent of the mesh. -/
theorem cutoff_stencils (k : Kernel) {χ : Vel × Vel → ℝ}
    (hχ : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v ∈ Metric.ball (0 : Vel) r,
        ∀ g : Vel × Vel → ℝ,
          spatialStencil k b τ t (fun p => χ p * g p) v = spatialStencil k b τ t g v := by
  obtain ⟨δ, hδ, hc⟩ := Metric.mem_nhds_iff.mp hχ
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _, ?_⟩
  have hl : Tendsto (fun τ : ℝ => 3 * τ ^ b + τ) (𝓝[>] 0) (𝓝 0) := by
    have hu : Continuous (fun τ : ℝ => 3 * τ ^ b + τ) :=
      (continuous_const.mul (Real.continuous_rpow_const hb.le)).add continuous_id
    simpa only [Real.zero_rpow hb.ne', mul_zero, add_zero] using
      (hu.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  filter_upwards [hl.eventually (gt_mem_nhds hδ), eventually_mem_nhdsWithin] with τ hτ hp
  intro t ht v hv g
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hv
  unfold spatialStencil
  congr 1
  refine equal_stencil_values k (fun j hj => ?_)
  have he : χ (parallelPoint b j τ t v, v) = 1 := by
    apply hc
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
    exact max_lt ((parallelPoint_small hj hp ht hv.1.le).trans_lt hτ) hv.2
  simp only [he, one_mul]

/-- Constant in the spatial estimate at mesh h = τ^(1/η). -/
def stencilConstant (k : Kernel) (s η : ℝ) : ℝ :=
  (2 + 2 * π) ^ differenceOrder k * spatialEmbeddingConstant s η

/-- The difference upper bound with exactly one power of τ before
squaring. The frequency integral and the classical inversion formula
are justified on almost every velocity slice. -/
theorem spatial_stencil_bound (k : Kernel) {η s τ : ℝ} (t : ℝ) (hη : 0 < η)
    (hm : η ≤ (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2) (hτ : 0 < τ)
    {g : Vel × Vel → ℝ} (hg : Continuous g) (hi : Integrable g (volume.prod volume))
    (he : Integrable (spatialEnergy s g) (volume.prod volume)) :
    ∀ᵐ v : Vel ∂volume, spatialStencil k (1 / η) τ t g v ^ 2 ≤
      τ ^ 2 * (stencilConstant k s η ^ 2 * velocityEnergy s g v) := by
  filter_upwards [hi.prod_left_ae, he.prod_left_ae] with v hiv hev
  have hgv : Continuous (fun x => g (x, v)) := hg.comp (continuous_id.prodMk continuous_const)
  have hbd := spatial_difference_fourier_bound k hη.le hm hgap
    (Real.rpow_nonneg hτ.le (1 / η)) hgv hiv hev ((t - (1 - τ)) • v)
  rw [← Real.rpow_mul hτ.le, div_mul_cancel₀ _ hη.ne', Real.rpow_one] at hbd
  change spatialStencil k (1 / η) τ t g v ≤
    (2 + 2 * π) ^ differenceOrder k * τ *
      (spatialEmbeddingConstant s η * Real.sqrt (velocityEnergy s g v)) at hbd
  refine (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (velocityEnergy_nonneg _ _ _)]
  unfold stencilConstant
  ring

end BoltzmannSoft
