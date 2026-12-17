module

public import Landau.Uniqueness.Comparison
public import Landau.Uniqueness.Equivariance

/-!
# Uniqueness and simultaneous rotation invariance

By `Controlled.unique`, the rotation of the constructed solution must
coincide with it. The velocity test in the proof only needed the
regularity imposed in `Competitor`. Orthogonal transformations preserve
that entire class, including the pointwise envelope on each slab.
This proves the symmetry used in §§4.3–4.5.
-/

@[expose] public section
noncomputable section

open Set

namespace Landau

/-- Simultaneous change of frame in physical space and velocity. -/
def rotated (R : Vel ≃ₗᵢ[ℝ] Vel) (f : Gas) : Gas := fun t x v => f t (R x) (R v)

/-- The full comparison class is preserved by rotations and reflections. -/
theorem Competitor.rotate {ε : ℝ} {f : Gas} (hf : Competitor ε f) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Competitor ε (rotated R f) where
  datum_eq := fun x v => by
    rw [rotated, hf.datum_eq, datum, datum, ← map_add, P_rotate]
  nonneg := fun _ ht x v => hf.nonneg _ ht (R x) (R v)
  continuous := fun T hT =>
    (hf.continuous _ hT).comp
      (f := fun p : ℝ × Phase => (p.1, (R p.2.1, R p.2.2)))
      (by fun_prop) (fun _ hp => ⟨hp.1, trivial⟩)
  velocity := fun t ht x => (hf.velocity t ht (R x)).comp R.contDiff
  equation := by
    constructor
    · intro t ht x v
      exact finiteCollision_rotate R (hf.velocity t ht (R x)).continuous.measurable
        (hf.equation.1 _ ht (R x) (R v))
    intro t ht x v
    have he (r : ℝ) : rotated R f r (x + r • v) = f r (R x + r • R v) ∘ R := by
      funext w
      simp [rotated, map_add, map_smul]
    simp only [he, Function.comp_apply]
    rw [collision_rotate R (hf.velocity _ ht _) (hf.equation.1 _ ht _ _)]
    exact hf.equation.2 t ht (R x) (R v)
  bound := by
    intro T hT
    obtain ⟨A, hA⟩ := hf.bound T hT
    refine ⟨A, fun t ht x v => ?_⟩
    simpa only [rotated, ← map_smul, ← map_add, P_rotate] using hA t ht (R x) (R v)

/-- The moving solution is invariant under every simultaneous orthogonal
transformation of its arguments before focusing. -/
theorem Controlled.rotation {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) :
    RotationInvariant g := by
  intro t ht R y v
  have he := hg.unique _ (hg.competitor.rotate R) t ht (y - (1 - t) • v) v
  apply mul_left_cancel₀ hg.pos.ne'
  simpa only [rotated, physical, map_sub, map_smul, sub_add_cancel] using he

end Landau
