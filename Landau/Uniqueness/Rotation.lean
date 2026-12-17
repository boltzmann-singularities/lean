module

public import Landau.Construction.Equation
public import Landau.Kernel.Transport

/-!
# Orthogonal covariance of the Coulomb integrals

The radial factors of (1.2) and the dot products of the Coulomb kernel
are invariant under every simultaneous orthogonal transformation. We
transport the integral identities by volume preservation, keeping the
absolute convergence assumptions explicit.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

variable (R : Vel ≃ₗᵢ[ℝ] Vel)

/-- The moving profile is invariant under simultaneous rotations. -/
theorem P_rotate (y v : Vel) : P (R y) (R v) = P y v := by
  simp only [P, bracket, Phi, R.norm_map, ← map_smul]

/-- The bilinear form of the Coulomb kernel is orthogonally covariant. -/
theorem form_K_rotate (u x y : Vel) :
    form (K (R u)) (R x) (R y) = form (K u) x y := by
  rw [form_K, form_K, R.norm_map, R.inner_map_map, R.inner_map_map, R.inner_map_map]

/-- Integration over velocity is invariant under orthogonal changes of frame. -/
theorem integral_rotate (F : Vel → ℝ) : (∫ u, F (R u)) = ∫ u, F u :=
  R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding F

/-- Rotations commute with the shifted argument of a rotation-invariant function. -/
theorem shift_rotate {h : Phase → ℝ} (hr : ∀ y v, h (R y, R v) = h (y, v))
    (s : ℝ) (y v u : Vel) : h (shift s (R y, R v) (R u)) = h (shift s (y, v) u) := by
  simpa only [shift, map_sub, map_smul] using hr (y - s • u) (v - u)

/-- Orthogonal covariance of the moving diffusion as a bilinear form. -/
theorem form_diffusion_rotate {h : Phase → ℝ} (hr : ∀ y v, h (R y, R v) = h (y, v))
    (s : ℝ) (hm : Measurable h) (hi : ∀ q, HasPotential (h ∘ shift s q))
    (y v a b : Vel) :
    form (diffusion s h (R y, R v)) (R a) (R b) = form (diffusion s h (y, v)) a b := by
  have he (q : Phase) := (hi q).entry (hm.comp (continuous_shift s q).measurable)
  rw [diffusion_eq_average, diffusion_eq_average,
    form_average_of_entries (he _), form_average_of_entries (he _), ← integral_rotate R]
  simp only [Function.comp_apply, form_K_rotate, shift_rotate R hr]

/-- The trace of the diffusion of a symmetric input is invariant. -/
theorem trace_diffusion_rotate {h : Phase → ℝ} (hr : ∀ y v, h (R y, R v) = h (y, v))
    (s : ℝ) (hm : Measurable h) (hi : ∀ q, HasPotential (h ∘ shift s q))
    (y v : Vel) :
    (diffusion s h (R y, R v)).trace = (diffusion s h (y, v)).trace := by
  rw [trace_diffusion (hi _) hm, trace_diffusion (hi _) hm, ← integral_rotate R]
  simp only [R.norm_map, shift_rotate R hr]

/-- In particular this applies to the initial diffusion trace used in §4.5. -/
theorem trace_diffusion_initial_rotate {s : ℝ} (hs : 0 < s) (y v : Vel) :
    (diffusion s initial (R y, R v)).trace = (diffusion s initial (y, v)).trace :=
  trace_diffusion_rotate R (h := initial) (P_rotate R) s continuous_P.measurable
    (fun q => coulomb_integrable hs q.1 q.2) y v

variable {h : Vel → ℝ} {v : Vel}

/-- Covariance preserves the absolute convergence needed in (1.1). -/
theorem finiteCollision_rotate (hm : Measurable h) (hi : FiniteCollision h (R v)) :
    FiniteCollision (h ∘ R) v := by
  apply (finiteCollision_iff (hm.comp R.continuous.measurable)).mpr
  have he := (R.measurePreserving.integrable_comp hi.potential.aestronglyMeasurable).mpr
    hi.potential
  simpa only [Function.comp_def, ← map_sub, R.norm_map] using he

/-- The physical collision matrix in the transformed frame. -/
theorem form_collisionMatrix_rotate (hm : Measurable h) (hi : FiniteCollision h (R v))
    (x y : Vel) :
    form (collisionMatrix h (R v)) (R x) (R y) = form (collisionMatrix (h ∘ R) v) x y := by
  rw [collisionMatrix_eq_average, collisionMatrix_eq_average,
    form_average_of_entries hi.entries,
    form_average_of_entries (finiteCollision_rotate R hm hi).entries, ← integral_rotate R]
  simp only [Function.comp_apply, form_K_rotate, map_sub]

end Landau
