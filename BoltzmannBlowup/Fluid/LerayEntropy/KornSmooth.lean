module

public import BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy
public import BoltzmannBlowup.Fluid.Pressure.Coordinates

/-!
# Korn's inequality for smooth square-integrable fields

For the Leray bound in Remark 4 of `sec:conclude` we first commute
derivatives in the integrated mixed contraction. The difference
between the symmetrised energy and the full gradient energy is a
nonnegative multiple of the squared divergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

/-- Sufficient regularity to commute mixed derivatives and integrate by parts. -/
structure Smooth (f : Vel → ℝ) : Prop where
  /-- Smooth spatial representative. -/
  smooth : ContDiff ℝ ∞ f
  /-- The function is square integrable. -/
  value : MemLp f 2 volume
  /-- First derivatives are square integrable. -/
  first : ∀ i, MemLp (D i f) 2 volume
  /-- Second derivatives are square integrable. -/
  second : ∀ i j, MemLp (D i (D j f)) 2 volume

variable {f g : Vel → ℝ}

/-- Integrate a second derivative by parts on the entire space. -/
theorem Smooth.by_parts (hf : Smooth f) (hg : Smooth g) (i j : Fin 3) :
    (∫ x, f x * D i (D j g) x) = -(∫ x, D i f x * D j g x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := D j g)
    (v := axis i) ((hf.first i).integrable_mul (hg.first j))
    (hf.value.integrable_mul (hg.second i j)) (hf.value.integrable_mul (hg.first j))
    (fun x _ => hf.smooth.differentiable (by simp) x)
    (fun x _ => (smooth_D hg.smooth j).differentiable (by simp) x)

/-- A mixed contraction transfers to the diagonal contraction. -/
theorem Smooth.mixed (hf : Smooth f) (hg : Smooth g) (i j : Fin 3) :
    (∫ x, D i f x * D j g x) = ∫ x, D j f x * D i g x := by
  apply neg_injective
  rw [← hf.by_parts hg,← hf.by_parts hg,D_comm hg.smooth]

/-- The diagonal contraction summed over components is nonnegative. -/
theorem diagonal_nonneg {u : Fin 3 → Vel → ℝ} (hu : ∀ i, Smooth (u i)) :
    0 ≤ ∑ i, ∑ j, ∫ x, D i (u i) x * D j (u j) x := by
  have hi (i j) : Integrable (fun x => D i (u i) x * D j (u j) x) :=
    ((hu i).first i).integrable_mul ((hu j).first j)
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hi i j))]
  refine integral_nonneg fun x => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul,← sq]
  exact sq_nonneg _

/-- Symmetric derivative with the normalization of the collision stress. -/
def symm (u : Fin 3 → Vel → ℝ) (i j : Fin 3) (x : Vel) :=
  -2 * (D i (u j) x + D j (u i) x)

variable {u : Fin 3 → Vel → ℝ}

/-- Expansion of the square of a component of the symmetric derivative. -/
theorem symm_square (hu : ∀ i, Smooth (u i)) (i j : Fin 3) :
    (∫ x, symm u i j x ^ 2) =
      4 * ((∫ x, D i (u j) x ^ 2) + ∫ x, D j (u i) x ^ 2) +
        8 * ∫ x, D j (u j) x * D i (u i) x := by
  have h (x) : symm u i j x ^ 2 =
      4 * (D i (u j) x ^ 2 + D j (u i) x ^ 2) +
        8 * (D i (u j) x * D j (u i) x) := by
    unfold symm
    ring
  have hi := ((hu j).first i).integrable_sq
  have hj := ((hu i).first j).integrable_sq
  have hij : Integrable (fun x => D i (u j) x * D j (u i) x) :=
    ((hu j).first i).integrable_mul ((hu i).first j)
  have hsum : Integrable (fun x => D i (u j) x ^ 2 + D j (u i) x ^ 2) := hi.add hj
  simp_rw [h]
  rw [integral_add (hsum.const_mul _) (hij.const_mul _),integral_const_mul,
    integral_const_mul,integral_add hi hj,(hu j).mixed (hu i) i j]

/-- Whole-space Korn inequality. The discarded term is the squared divergence,
which vanishes on solenoidal fields. -/
theorem smooth_bound (hu : ∀ i, Smooth (u i)) :
    8 * (∑ i, ∑ j, ∫ x, D i (u j) x ^ 2) ≤ ∑ i, ∑ j, ∫ x, symm u i j x ^ 2 := by
  simp_rw [symm_square hu,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ∫ x, D j (u i) x ^ 2),
    Finset.sum_comm (f := fun i j => ∫ x, D j (u j) x * D i (u i) x)]
  linarith only [diagonal_nonneg hu]

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
