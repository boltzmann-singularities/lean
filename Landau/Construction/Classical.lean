module

public import Landau.Construction.Equation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Pointwise partial derivatives in the kinetic equation

The characteristic formulation of (1.1) (`eq:Landau`) is equivalent to
the usual sum of the time and space derivatives on differentiable
functions. Here the time derivative is taken within [0,1), so the
formula includes the right derivative at time zero. We need only one
derivative to identify the transport term.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau

/-- The pointwise transport operator in (1.1), in physical variables. -/
def transportDerivative (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  derivWithin (fun r => f r x v) (Ico 0 1) t + fderiv ℝ (fun y => f t y v) x v

/-- Chain rule on a characteristic through a specified point. -/
theorem hasDerivWithinAt_characteristic {f : Gas} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (x v : Vel) (hd : DifferentiableWithinAt ℝ
      (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) (t, x, v)) :
    HasDerivWithinAt (fun r => f r (x - t • v + r • v) v)
      (transportDerivative f t x v) (Ico 0 1) t := by
  let F := fun p : ℝ × Phase => f p.1 p.2.1 p.2.2
  let A := fderivWithin ℝ F (Ico 0 1 ×ˢ univ) (t, x, v)
  have hA : HasFDerivWithinAt F A (Ico 0 1 ×ˢ univ) (t, x, v) := hd.hasFDerivWithinAt
  have h₁ : derivWithin (fun r => f r x v) (Ico 0 1) t = A (1, 0, 0) := by
    have hr := HasDerivAt.prodMk (hasDerivAt_id' t)
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_const t v))
    exact (hA.comp_hasDerivWithinAt_of_eq t (hr.hasDerivWithinAt (s := Ico 0 1))
      (fun _ h => ⟨h, trivial⟩) rfl).derivWithin (uniqueDiffOn_Ico _ _ _ ht)
  have h₂ : fderiv ℝ (fun y => f t y v) x v = A (0, v, 0) := by
    have hx := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L v)
      (hA.comp_hasFDerivAt_of_eq x hx (.of_forall fun _ => ⟨ht, trivial⟩) rfl).fderiv
  have hx := ((hasDerivAt_id' t).smul_const v).const_add (x - t • v)
  have hline := HasDerivAt.prodMk (hasDerivAt_id' t) (HasDerivAt.prodMk hx (hasDerivAt_const t v))
  have he : transportDerivative f t x v = A (1, (1 : ℝ) • v, 0) := by
    rw [transportDerivative, h₁, h₂, ← map_add]
    simp
  rw [he]
  exact hA.comp_hasDerivWithinAt_of_eq t (hline.hasDerivWithinAt (s := Ico 0 1))
    (fun _ h => ⟨h, trivial⟩) (by simp)

/-- The equation as printed in (1.1), including the initial endpoint. -/
theorem LandauEquation.pointwise {f : Gas} (he : LandauEquation f)
    (hs : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    derivWithin (fun r => f r x v) (Ico 0 1) t + fderiv ℝ (fun y => f t y v) x v =
      collision (f t x) v := by
  have hu := uniqueDiffOn_Ico _ _ _ ht
  have hd := hs.differentiableOn (by simp) (t, x, v) ⟨ht, trivial⟩
  have h := (hasDerivWithinAt_characteristic ht x v hd).derivWithin hu
  have h' := (he.2 t ht (x - t • v) v).derivWithin hu
  rw [sub_add_cancel] at h'
  exact h.symm.trans h'

end Landau
