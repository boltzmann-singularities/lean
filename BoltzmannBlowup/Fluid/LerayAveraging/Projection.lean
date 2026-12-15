module

public import BoltzmannBlowup.Fluid.LerayAveraging.Translations
public import BoltzmannBlowup.Fluid.Spectral.Projection

/-!
# Spatial equicontinuity of the hydrodynamic projection

In the Leray limit for Remark 4 of `sec:conclude`, the projection onto
the collision invariants has just five coefficients. Applying the L² averaging
estimate to these five tests simultaneously controls spatial
translations of the whole projection, with unrestricted velocities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging Spectral

variable {e : ℕ → ℝ} {H : ℕ → Gas} {G : Gas} {U R C δ : ℝ}

/-- Estimate a finite sum by summing its squared representatives. -/
theorem sum_bound {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {f : I → X → ℝ}
    (hf : ∀ i, SquareBound μ (f i) C) :
    SquareBound μ (fun x => ∑ i, f i x) ((Fintype.card I : ℝ) ^ 2 * C) := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset I)) : Integrable (fun x => f i x ^ 2) μ :=
    (hf i).int
  have hm (i) := (hf i).meas
  refine .of_le (by fun_prop) ((integrable_finsetSum _ hi).const_mul (Fintype.card I : ℝ))
    (.of_forall fun x => ?_) ?_
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => f i x)
  rw [integral_const_mul, integral_finsetSum _ hi, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hf i).le)

/-- Each Maxwellian mode is a unit vector in ordinary velocity L². -/
theorem mode_bound (i : Fin 5) : SquareBound volume (basis i) 1 := by
  refine ⟨(basis_continuous i).measurable, (basis_memLp i).integrable_sq, ?_⟩
  simp only [sq, basis_orthonormal, ↓reduceIte, le_refl]

/-- Project the gas on the chosen time slab and extend by zero. -/
def projected (U : ℝ) (G : Gas) (p : ST × Vel) :=
  ∑ i : Fin 5, moment U (basis i) G p.1 * basis i p.2

/-- The extension agrees with the velocity projection at all physical times. -/
theorem projected_eq (G : Gas) {p : ST × Vel} (ht : p.1.1 ∈ Icc 0 U) :
    projected U G p = P (G p.1.1 p.1.2) p.2 := by
  unfold projected
  simp_rw [fun i => moment_eq ht (basis i) G]
  rfl

/-- Global square integrability of the projected field with a common bound. -/
theorem projected_bound (hG : SquareBound volume (restrictTime U G) C) :
    SquareBound volume (projected U G) (25 * C) := by
  have ht (i : Fin 5) := (moment_bound hG zero_lt_one (mode_bound i)).tensor (mode_bound i)
  rw [Measure.volume_eq_prod ST Vel]
  unfold projected
  have hs := sum_bound ht
  norm_num at hs
  exact hs

/-- The prescribed squared integral of every translated moment controls the projection. -/
theorem projected_shift (hG : SquareBound volume (restrictTime U G) C)
    {y : Vel} (h : ∀ i : Fin 5,
      (∫ z, shift y (average (basis i) G) z ^ 2 ∂box U R) ≤ δ) :
    SquareBound (cylinder U R) (translate y (projected U G)) (25 * δ) := by
  have hs (i) : SquareBound (box U R) (shift y (moment U (basis i) G)) δ := by
    have hb := shift_bound (moment_bound hG zero_lt_one (mode_bound i)) y
    have hi := reduce hb (ν := box U R) (by rw [box_eq]; exact Measure.restrict_le_self)
    exact ⟨hi.meas, hi.int, (integral_congr_ae (shift_moment_eq U R (basis i) G y)).le.trans
      (h i)⟩
  have ht (i : Fin 5) := (hs i).tensor (mode_bound i)
  have he : translate y (projected U G) = fun p : ST × Vel =>
      ∑ i : Fin 5, shift y (moment U (basis i) G) p.1 * basis i p.2 := by
    funext p
    simp only [translate, projected, spatialMap, ← Finset.sum_sub_distrib, shift, sub_mul]
  rw [he, cylinder]
  have hs := sum_bound ht
  norm_num at hs
  exact hs

/-- Spatial translations of the projected fields tend to zero uniformly in L². -/
theorem Family.projected_spatial (h : Family e H) (hU : 0 < U) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
      SquareBound (cylinder U R) (translate y (projected U (H n))) δ := by
  obtain ⟨C, _, hb⟩ := h.energy U hU
  have he : ∀ᶠ y in 𝓝 (0 : Vel), ∀ i : Fin 5, ∀ n,
      (∫ z, shift y (average (basis i) (H n)) z ^ 2 ∂box U R) ≤ δ / 25 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [h.spatial (basis_memLp i) U R (δ / 25) hU hR
      (by positivity)] with y hy n using (hy n).2
  filter_upwards [he] with y hy n
  exact (projected_shift (hb n) (fun i => hy i n)).widen (by linarith)

end BoltzmannBlowup.Fluid.LerayAveraging
