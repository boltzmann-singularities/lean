module

public import Landau.Linear.Calculus
public import Landau.Linear.Taylor

/-!
# Slab calculus for the second order operator

The frozen non-divergence operator is additive on smooth functions
and takes spatially smooth families to spatially smooth families.
Its coefficients may vanish, including on an entire open set.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ} {V : Fin 3 → ℝ → E → E} {u : ℝ → E → ℝ}

/-- If all columns vanish at a point, the second-order operator is zero. -/
theorem diffusion_zero (v : Fin 3 → E) (hv : ∀ i, v i = 0) (g : E → ℝ) (x : E) :
    diffusion v g x = 0 := by
  simp [diffusion, ← second_eq_iterated, second, hv]

/-- Additivity of the second-order operator on smooth functions. -/
theorem diffusion_add (v : Fin 3 → E) {g h : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : E) :
    diffusion v (g + h) x = diffusion v g x + diffusion v h x := by
  have he := iteratedFDeriv_add_apply (i := 2) (x := x) (hg.of_le (by simp)).contDiffAt
    (hh.of_le (by simp)).contDiffAt
  simp only [diffusion, he, add_apply, Finset.sum_add_distrib]

/-- The nondivergence operator preserves joint regularity on the slab. -/
theorem SpatiallySmooth.diffusion (hu : SpatiallySmooth a b u)
    (hV : ∀ i, SpatiallySmooth a b (V i)) :
    SpatiallySmooth a b (fun t x => Linear.diffusion (fun i => V i t x) (u t) x) := by
  simp only [Linear.diffusion, ← second_eq_iterated, second]
  exact SpatiallySmooth.sum _ (fun i _ => (hu.deriv.deriv.clm_apply (hV i)).clm_apply (hV i))

end Landau.Linear
