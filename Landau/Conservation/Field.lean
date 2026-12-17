module

public import Landau.Conservation.RegularBounds

/-!
# Single integrations by parts for the regularised kernel

Sections 1.1 and 4.1, weak formulations of (1.1) (`eq:Landau`).
A scalar field with integrable decay through its first derivatives
is sufficient. This class includes the entropy test below and all
smooth compactly supported test functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

/-- A scalar field f and the array df of its three coordinate derivatives,
all controlled by an integrable velocity weight. -/
structure Field (f : Vel → ℝ) (df : Fin 3 → Vel → ℝ) : Prop where
  /-- Decay of f. -/
  value : Decays f
  /-- Decay of every coordinate derivative. -/
  grad : ∀ i, Decays (df i)
  /-- The declared gradient agrees with differentiation along each axis. -/
  partial_eq : ∀ i v, HasPartial i v f (df i v)

namespace Field

variable {f : Vel → ℝ} {df : Fin 3 → Vel → ℝ} {δ : ℝ} (hf : Field f df)
include hf

/-- Integration by parts against a translated smooth coefficient. -/
theorem integral_parts (i : Fin 3) (w : Vel) {a da : Vel → ℝ} (ha : BoundedCoefficient a)
    (hda : BoundedCoefficient da) (hd : ∀ u, HasPartial i u a (da u)) :
    (∫ v, a (v - w) * df i v) = -(∫ v, da (v - w) * f v) := by
  have h₁ := (hf.value.coeff_mul (hda.shift w)).integrable
  have h₂ := ((hf.grad i).coeff_mul (ha.shift w)).integrable
  rw [eq_neg_iff_add_eq_zero, add_comm, ← integral_add h₁ h₂]
  exact integral_partial_zero (hf.value.coeff_mul (ha.shift w)).integrable (h₁.add h₂)
    fun v => ((hd (v - w)).shift (v := v) w).mul (hf.partial_eq i v)

/-- Integration of the regularised matrix times a gradient. -/
theorem reg_parts (hδ : 0 < δ) (w : Vel) (j : Fin 3) :
    ∑ i, (∫ v, reg δ i j (v - w) * df i v) =
      -(∫ v, drift δ j (v - w) * f v) := by
  have he (i : Fin 3) := hf.integral_parts i w (bounded_reg hδ i j)
    (bounded_dReg hδ i j) (hasPartial_reg hδ i j)
  have hi (i : Fin 3) := (hf.value.coeff_mul ((bounded_dReg hδ i j).shift w)).integrable
  simp only [he, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.sum_mul, sum_dReg]

/-- Integration of the regularised drift times a gradient. -/
theorem drift_parts (hδ : 0 < δ) (w : Vel) :
    ∑ i, (∫ v, drift δ i (v - w) * df i v) =
      ∫ v, source δ (v - w) * f v := by
  have he (i : Fin 3) := hf.integral_parts i w (bounded_drift hδ i)
    (bounded_dDrift hδ i) (hasPartial_drift hδ i)
  have hi (i : Fin 3) := (hf.value.coeff_mul ((bounded_dDrift hδ i).shift w)).integrable
  simp only [he, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.sum_mul, sum_dDrift hδ, neg_mul, integral_neg, neg_neg]

end Field
end Landau.Conservation
