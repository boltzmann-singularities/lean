module

public import Landau.Galerkin.Boundary
public import Landau.Galerkin.Expansion
public import Landau.Linear.Calculus

/-!
# The double divergence of the column product

Section 3.1, the integrated principal term after (3.3) (`eq:delay`).
Taking the formal adjoint of the non-divergence form operator on the
constant function gives the double divergence of VVᵀ. Joint continuity
bounds this coefficient on the entire time slab and compact box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin

/-- Two divergences of VVᵀ, in the six fixed phase coordinates. -/
def divdiv (V : Fin 3 → Phase → Phase) (x : Phase) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (coeff V i j)) x (dir 1 i) (dir 1 j)

variable {Q : Set Phase} {V : Fin 3 → Phase → Phase} {u : Phase → ℝ}

/-- Continuity of the directional Hessian for a smooth scalar function. -/
theorem hessian_continuous (hu : ContDiff ℝ ∞ u) (v w : Phase) :
    Continuous (fun x => fderiv ℝ (fderiv ℝ u) x v w) :=
  (((hu.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).continuous.clm_apply continuous_const).clm_apply continuous_const

/-- Continuity of the double divergence for fixed smooth columns. -/
theorem divdiv_continuous (hV : ∀ l, ContDiff ℝ ∞ (V l)) : Continuous (divdiv V) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hessian_continuous (coeff_smooth hV i j) _ _

/-- Integration commutes with a finite sum of continuous functions on
the compact box. -/
theorem integral_sum_box {ι : Type} [Fintype ι] (hQ : IsCompact Q)
    (f : ι → Phase → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ x in Q, ∑ i, f i x) = ∑ i, ∫ x in Q, f i x :=
  integral_finsetSum _ (fun i _ => (hf i).continuousOn.integrableOn_compact hQ)

/-- Integrating the frozen operator transfers both derivatives to its
coefficient matrix. It is enough that the columns vanish outside Q. -/
theorem integral_op (hQ : IsCompact Q) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hs : ∀ l, ∀ x ∉ Q, V l x = 0) (hu : ContDiff ℝ ∞ u) :
    (∫ x in Q, op V u x) = ∫ x in Q, divdiv V x * u x := by
  let A := fun i j x => coeff V i j x * fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j)
  let B := fun i j x => fderiv ℝ (fderiv ℝ (coeff V i j)) x (dir 1 i) (dir 1 j) * u x
  have ha (i j : Direction) : Continuous (A i j) :=
    (coeff_smooth hV i j).continuous.mul (hessian_continuous hu _ _)
  have hb (i j : Direction) : Continuous (B i j) :=
    (hessian_continuous (coeff_smooth hV i j) _ _).mul hu.continuous
  have he (i j : Direction) (x : Phase) (hx : x ∉ Q) : coeff V i j x = 0 := by
    simp only [coeff, fun l => hs l x hx, ← Joint.coordinate_apply, map_zero,
      zero_mul, Finset.sum_const_zero]
  simp only [op_eq, divdiv, Finset.sum_mul]
  rw [integral_sum_box hQ (fun i x => ∑ j, A i j x)
      (fun i => continuous_finsetSum _ fun j _ => ha i j),
    integral_sum_box hQ (fun i x => ∑ j, B i j x)
      (fun i => continuous_finsetSum _ fun j _ => hb i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_box hQ (A i) (ha i), integral_sum_box hQ (B i) (hb i)]
  exact Finset.sum_congr rfl fun j _ =>
    integral_hessian hQ (coeff_smooth hV i j) hu (he i j) _ _

variable {a b : ℝ} {W : Fin 3 → ℝ → Phase → Phase}

/-- Time-continuous spatial smoothness of every coefficient. -/
theorem coeff_spatiallySmooth (hW : ∀ l, Linear.SpatiallySmooth a b (W l)) (i j : Direction) :
    Linear.SpatiallySmooth a b (fun t => coeff (fun l => W l t) i j) := by
  unfold coeff
  simp_rw [← Joint.coordinate_apply]
  exact Linear.SpatiallySmooth.sum Finset.univ fun l _ =>
    ((hW l).postcomp (Joint.coordinate i)).mul ((hW l).postcomp (Joint.coordinate j))

/-- The double divergence varies continuously on the full time slab with
all its spatial derivatives. -/
theorem divdiv_spatiallySmooth (hW : ∀ l, Linear.SpatiallySmooth a b (W l)) :
    Linear.SpatiallySmooth a b (fun t => divdiv (fun l => W l t)) :=
  Linear.SpatiallySmooth.sum Finset.univ fun i _ =>
    Linear.SpatiallySmooth.sum Finset.univ fun j _ =>
      ((coeff_spatiallySmooth hW i j).deriv.deriv.clm_apply
        (Linear.SpatiallySmooth.const (dir 1 i))).clm_apply
          (Linear.SpatiallySmooth.const (dir 1 j))

/-- A common bound on the zeroth-order coefficient over the compact box,
uniform in time and independent of the Fourier truncation. -/
theorem divdiv_bound (hQ : IsCompact Q) (hW : ∀ l, Linear.SpatiallySmooth a b (W l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ Q, |divdiv (fun l => W l t) x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn
    ((divdiv_spatiallySmooth hW).continuousOn.mono
      (Set.prod_mono (Subset.refl _) (subset_univ _)))
  exact ⟨|C|, abs_nonneg _, fun t ht x hx =>
    (Real.norm_eq_abs _).symm.trans_le ((hC (t,x) ⟨ht,hx⟩).trans (le_abs_self C))⟩

end Landau.Galerkin
