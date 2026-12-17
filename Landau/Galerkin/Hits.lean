module

public import Landau.Galerkin.FieldBounds
public import Landau.Galerkin.Expansion
public import Landau.Bernstein.Operator

/-!
# Commuting coordinate derivatives with column diffusion

In §3.1, after (3.3) (`eq:delay`), the contraction with the once
differentiated matrix still contains an undifferentiated column.
`columnHit_one` identifies the derivative in that column direction
of a word of the original length. `mixed_op_eq` gives the exact
Leibniz expansion for all lengths and repeated coordinate directions.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Galerkin
open Bernstein

variable {m n r : ℕ} {B : ℝ} {u : Phase → ℝ} {W : Phase → Phase}
  {V : Fin 3 → Phase → Phase}

/-- A Hessian contracted with one differentiated column square. -/
def columnHit (J : Word n) (W : Phase → Phase) (u : Phase → ℝ) (x : Phase) : ℝ :=
  ∑ i, ∑ j, mixed J 1 (pairEntry W i j) x *
    fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j)

/-- A differentiated coefficient contracted with a Hessian, grouped by columns. -/
def hit (J : Word n) (V : Fin 3 → Phase → Phase) (u : Phase → ℝ) (x : Phase) : ℝ :=
  ∑ l, columnHit J (V l) u x

/-- A Hessian row paired with an undifferentiated column is a good derivative. -/
theorem row_eq (hu : ContDiff ℝ ∞ u) (i : Direction) (x z : Phase) :
    ∑ j, phaseCoord z j * fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j) =
      fderiv ℝ (directional (dir 1 i) u) x z := by
  change _ = directional z (directional (dir 1 i) u) x
  rw [directional_twice z _ hu, hu.contDiffAt.isSymmSndFDerivAt (by simp) z (dir 1 i)]
  calc
    _ = fderiv ℝ (fderiv ℝ u) x (dir 1 i) (∑ j, phaseCoord z j • dir 1 j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [sum_phaseCoord_smul_dir]

/-- The two placements of the single derivative are equal by Hessian symmetry.
Combining the remaining column with one Hessian direction avoids an uncontrolled
derivative of order m+1. -/
theorem columnHit_one (hW : ColumnBound m B W) (hu : ContDiff ℝ ∞ u)
    (d : Direction) (I : Word r) (x : Phase) :
    columnHit ![d] W (mixed I 1 u) x =
      2 * ∑ i, mixed ![d] 1 (entry W i) x *
        fderiv ℝ (mixed (prepend i I) 1 u) x (W x) := by
  let D (i : Direction) := mixed ![d] 1 (entry W i) x
  let H (i j : Direction) := fderiv ℝ (fderiv ℝ (mixed I 1 u)) x (dir 1 i) (dir 1 j)
  have hI := mixed_smooth I 1 hu
  have hs : (∑ i, ∑ j, entry W i x * D j * H i j) =
      ∑ i, ∑ j, D i * entry W j x * H i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : H j i = H i j := hI.contDiffAt.isSymmSndFDerivAt (by simp) _ _
    rw [hsym, mul_comm (entry W j x)]
  have hd (i j : Direction) :
      mixed ![d] 1 (pairEntry W i j) x = entry W i x * D j + D i * entry W j x := by
    unfold D
    simp only [mixed_single]
    exact directional_mul _ (hW.smooth i) (hW.smooth j) x
  unfold columnHit
  simp only [hd, add_mul, Finset.sum_add_distrib]
  change (∑ i, ∑ j, entry W i x * D j * H i j) +
    (∑ i, ∑ j, D i * entry W j x * H i j) = _
  rw [hs, ← two_mul]
  refine congrArg (fun a : ℝ => 2 * a) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [mixed_cons i I 1 hu, ← row_eq hI]
  rfl

/-- Grouping the differentiated entries by columns does not change the operator. -/
theorem hit_eq (hV : ∀ l, ColumnBound m B (V l)) (J : Word n) (u : Phase → ℝ) (x : Phase) :
    hit J V u x = ∑ i, ∑ j, mixed J 1 (coeff V i j) x *
      fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j) := by
  have h (i j : Direction) :
      mixed J 1 (coeff V i j) x = ∑ l, mixed J 1 (pairEntry (V l) i j) x :=
    mixed_sum J 1 Finset.univ (fun l => pairEntry (V l) i j)
      (fun l _ => (hV l).pair_smooth i j) x
  simp only [h, Finset.sum_mul, hit, columnHit]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- With the coefficient undifferentiated this contraction is the original operator. -/
theorem hit_empty (hV : ∀ l, ColumnBound m B (V l)) (u : Phase → ℝ) (x : Phase) :
    hit ![] V u x = op V u x := by
  rw [hit_eq hV, op_eq]
  rfl

/-- Exact Leibniz expansion of the Galerkin operator. Each exceptional
term has at least one derivative on the matrix. -/
theorem mixed_op_eq (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    {I : Word n} (e : Bernstein.Expansion I) (x : Phase) :
    mixed I 1 (op V u) x = op V (mixed I 1 u) x +
      ∑ z, hit (e.part z).left V (mixed (e.part z).right 1 u) x := by
  let H (i j : Direction) (p : Phase) := fderiv ℝ (fderiv ℝ u) p (dir 1 i) (dir 1 j)
  let F (i j : Direction) (p : Phase) := coeff V i j p * H i j p
  have hH (i j : Direction) : ContDiff ℝ ∞ (H i j) := hessian_smooth _ _ hu
  have hQ (i j : Direction) : ContDiff ℝ ∞ (coeff V i j) :=
    ContDiff.sum (f := fun l => pairEntry (V l) i j) fun l _ => (hV l).pair_smooth i j
  have hF (i j : Direction) : ContDiff ℝ ∞ (F i j) := (hQ i j).mul (hH i j)
  have hsum (i : Direction) : ContDiff ℝ ∞ (fun p => ∑ j, F i j p) :=
    ContDiff.sum (fun j _ => hF i j)
  have hm (i j : Direction) : mixed I 1 (F i j) x = coeff V i j x *
      fderiv ℝ (fderiv ℝ (mixed I 1 u)) x (dir 1 i) (dir 1 j) +
      ∑ z, mixed (e.part z).left 1 (coeff V i j) x *
        fderiv ℝ (fderiv ℝ (mixed (e.part z).right 1 u)) x (dir 1 i) (dir 1 j) := by
    have he := e.mul 1 (hQ i j) (hH i j) x
    unfold H at he
    simp_rw [mixed_hessian _ 1 _ _ hu] at he
    exact he
  have he : mixed I 1 (op V u) x = ∑ i, ∑ j, mixed I 1 (F i j) x := by
    rw [funext (op_eq V u)]
    refine (mixed_sum I 1 Finset.univ (fun i p => ∑ j, F i j p) (fun i _ => hsum i) x).trans ?_
    exact Finset.sum_congr rfl fun i _ => mixed_sum I 1 Finset.univ (F i) (fun j _ => hF i j) x
  rw [he, op_eq]
  simp only [hm, Finset.sum_add_distrib, hit_eq hV]
  congr 1
  rw [Finset.sum_comm (f := fun z i => ∑ j, mixed (e.part z).left 1 (coeff V i j) x *
    fderiv ℝ (fderiv ℝ (mixed (e.part z).right 1 u)) x (dir 1 i) (dir 1 j))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Landau.Galerkin
