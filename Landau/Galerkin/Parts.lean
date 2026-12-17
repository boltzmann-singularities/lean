module

public import Landau.Galerkin.Divergence
public import Landau.Bernstein.Leibniz

/-!
# The principal integration-by-parts identity for Galerkin approximations

Section 3.1, the first display after the Galerkin projection following
(3.3) (`eq:delay`). Test the operator against the square of the field
and transfer both derivatives to the coefficients. The product rule
then isolates exactly the three favourable squares for the columns of V.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin

open Bernstein

variable {Q : Set Phase} {V : Fin 3 → Phase → Phase} {u : Phase → ℝ}

private theorem hessian_sq (hu : ContDiff ℝ ∞ u) (v x : Phase) :
    iteratedFDeriv ℝ 2 (fun y => u y ^ 2) x ![v,v] =
      2 * (u x * iteratedFDeriv ℝ 2 u x ![v,v] + (fderiv ℝ u x v) ^ 2) := by
  have hv := directional_smooth v hu
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [sq]
  rw [← directional_twice v v (hu.mul hu), funext (directional_mul v hu hu),
    directional_add _ (hu.mul hv) (hv.mul hu), directional_mul _ hu hv, directional_mul _ hv hu,
    directional_twice v v hu]
  unfold directional
  ring

/-- Product rule for the non-divergence form operator. The three
direction vectors are frozen at the evaluation point. -/
theorem op_sq (V : Fin 3 → Phase → Phase) (hu : ContDiff ℝ ∞ u) (x : Phase) :
    op V (fun y => u y ^ 2) x =
      2 * (u x * op V u x + ∑ l, (fderiv ℝ u x (V l x)) ^ 2) := by
  simp only [op, Linear.diffusion, hessian_sq hu, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- Continuity of the dissipation integrand for a single field. -/
theorem squares_continuous (hV : ∀ l, ContDiff ℝ ∞ (V l)) (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x => ∑ l, (fderiv ℝ u x (V l x)) ^ 2) :=
  continuous_finsetSum _ fun l _ => (((hu.fderiv_right
    (m := ∞) (by simp)).continuous.clm_apply (hV l).continuous).pow 2)

/-- The exact principal identity. All integrals are over the same
compact box and no boundary conditions on u are needed. -/
theorem integral_mul_op (hQ : IsCompact Q) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hs : ∀ l, ∀ x ∉ Q, V l x = 0) (hu : ContDiff ℝ ∞ u) :
    (∫ x in Q, u x * op V u x) =
      -(∫ x in Q, ∑ l, (fderiv ℝ u x (V l x)) ^ 2) +
        (1 / 2) * ∫ x in Q, divdiv V x * u x ^ 2 := by
  have h := integral_op hQ hV hs (hu.pow 2)
  have hi : IntegrableOn (fun x => u x * op V u x) Q volume :=
    (hu.continuous.mul (op_smooth hV hu).continuous).continuousOn.integrableOn_compact
    (μ := volume) hQ
  have hj := (squares_continuous hV hu).continuousOn.integrableOn_compact (μ := volume) hQ
  simp_rw [op_sq V hu] at h
  rw [integral_const_mul, integral_add hi hj] at h
  linarith only [h]

end Landau.Galerkin
