module

public import BoltzmannBlowup.Fluid.Spectral.Quadratic
public import BoltzmannBlowup.Fluid.Spectral.Orthogonality
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Rigidity of continuous collision invariants

For Remark 4 after `sec:conclude`, every continuous function
whose sum on a pair depends only on the momentum and the relative
speed is a linear combination of the five classical modes. The
proof uses only orthogonal additivity and the one-dimensional
constant second difference identity.
The main declarations are `Invariant.orthogonal` and `Invariant.modes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Spectral

open Expansion

/-- The velocity sum is unchanged between pairs with the same
momentum and relative speed. -/
def Invariant (g : Vel → ℝ) : Prop :=
  ∀ v w x y : Vel, v + w = x + y → ‖v - w‖ = ‖x - y‖ → g v + g w = g x + g y

namespace Invariant

variable {g : Vel → ℝ}

/-- A pair centred at `x` can be rotated freely. -/
theorem rotate (hg : Invariant g) (x a b : Vel) (h : ‖a‖ = ‖b‖) :
    g (x + a) + g (x - a) = g (x + b) + g (x - b) := by
  apply hg _ _ _ _ (by abel)
  rw [show x + a - (x - a) = (2:ℝ) • a by module,
    show x + b - (x - b) = (2:ℝ) • b by module, norm_smul, norm_smul,h]

/-- The centred even part is radial. -/
theorem radial (hg : Invariant g) (a b : Vel) (h : ‖a‖ = ‖b‖) :
    g a + g (-a) = g b + g (-b) := by
  simpa only [zero_add,zero_sub] using hg.rotate 0 a b h

/-- Orthogonal additivity after subtracting the value at zero. -/
theorem orthogonal (hg : Invariant g) (a b : Vel) (h : ⟪a,b⟫ = 0) :
    g (a + b) + g 0 = g a + g b := by
  apply hg _ _ _ _ (add_zero _)
  rw [sub_zero]
  have he : ‖a + b‖ ^ 2 = ‖a - b‖ ^ 2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,h]
    ring
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

private theorem axes_orthogonal (i j : Fin 3) (h : i ≠ j) (r t : ℝ) :
    ⟪r • axis i,t • axis j⟫ = 0 := by
  rw [real_inner_smul_left,real_inner_smul_right,inner_axis]
  simp [axis,Ne.symm h]

/-- Axis restrictions have constant second differences, computed along
a perpendicular axis and then rotated back. -/
theorem second (hg : Invariant g) (i : Fin 3) (x y : ℝ) :
    g ((x + y) • axis i) + g ((x - y) • axis i) =
      2 * g (x • axis i) + g (y • axis i) + g ((-y) • axis i) - 2 * g ((0 : ℝ) • axis i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  have he : ‖y • axis i‖ = ‖y • axis j‖ := by simp [norm_smul,norm_axis]
  have hp := hg.orthogonal _ _ (axes_orthogonal i j (Ne.symm hj) x y)
  have hm := hg.orthogonal _ _ (axes_orthogonal i j (Ne.symm hj) x (-y))
  rw [neg_smul,← sub_eq_add_neg] at hm
  rw [add_smul,sub_smul,hg.rotate _ _ _ he,neg_smul,zero_smul]
  linarith only [hp,hm,hg.radial _ _ he]

/-- Reconstruction from the restrictions to the coordinate axes. -/
theorem axes (hg : Invariant g) (v : Vel) :
    g v + 2 * g 0 = ∑ i, g (v i • axis i) := by
  have h₁ := hg.orthogonal _ _ (axes_orthogonal 0 1 (by decide) (v 0) (v 1))
  have h₂ := hg.orthogonal (v 0 • axis 0 + v 1 • axis 1) (v 2 • axis 2) (by
    rw [inner_add_left,axes_orthogonal _ _ (by decide),axes_orthogonal _ _ (by decide),add_zero])
  have hv := sum_axis v
  rw [Fin.sum_univ_three] at hv ⊢
  rw [hv] at h₂
  linarith only [h₁,h₂]

/-- Rigidity in the polynomial normalisation used for the projection. -/
theorem modes (hg : Invariant g) (hc : Continuous g) :
    ∃ c : Fin 5 → ℝ, ∀ v : Vel, g v = ∑ i, c i * mode i v := by
  let a (i : Fin 3) := (g (axis i) - g (-(axis i))) / 2
  let b := (g (axis 0) + g (-(axis 0))) / 2 - g 0
  have he (i : Fin 3) (t : ℝ) : g (t • axis i) = g 0 + t * a i + t ^ 2 * b := by
    have h := quadratic_line (g := fun s : ℝ => g (s • axis i))
      (by fun_prop) (hg.second i) t
    have hr := hg.radial (axis i) (axis 0) (by rw [norm_axis,norm_axis])
    simpa only [zero_smul,one_smul,neg_smul,hr,a,b] using h
  refine ⟨![g 0 + 3*b,a 0,a 1,a 2,b*Real.sqrt 6],fun v => ?_⟩
  have ht : b * Real.sqrt 6 * thermal v = b * (‖v‖ ^ 2 - 3) := by
    unfold thermal
    have hp : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
  have h := hg.axes v
  simp_rw [he] at h
  rw [Fin.sum_univ_three] at h
  simp [mode,Fin.sum_univ_succ,ht,EuclideanSpace.real_norm_sq_eq]
  linarith only [h]

end Invariant

end BoltzmannBlowup.Fluid.Spectral
