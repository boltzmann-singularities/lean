module

public import Landau.Galerkin.Hits

/-!
# Pointwise bounds for the differentiated Galerkin operator

The commutator in §3.1 following (3.3) (`eq:delay`) contains terms
with at least one derivative on the coefficient. Two or more already
leave enough derivatives for the ordinary Sobolev energy. In the remaining
case we first sum in the direction paired with an undifferentiated
column, then use a summand of the dissipation. This keeps the constants
independent of the projection dimension, without assuming ellipticity.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Galerkin
open Bernstein (Index indexOf index_le mixed_cons mixed_smooth directional_twice prepend expansion)

variable {m n k r : ℕ} {B : ℝ} {u : Phase → ℝ} {V : Fin 3 → Phase → Phase}

/-- Each individual coordinate derivative is bounded by the square root
of the energy through its order. -/
theorem mixed_le_sqrt_energy (hn : n ≤ m) (I : Word n) (u : Phase → ℝ) (x : Phase) :
    |mixed I 1 u x| ≤ Real.sqrt (energy m u x) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun y : Index m => mixed y.2 1 u x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (indexOf hn I)))

/-- Each directional square appears in the full sum of good squares. -/
theorem column_le_sqrt_dissipation (hn : n ≤ m) (I : Word n)
    (V : Fin 3 → Phase → Phase) (u : Phase → ℝ) (x : Phase) (l : Fin 3) :
    |fderiv ℝ (mixed I 1 u) x (V l x)| ≤ Real.sqrt (dissipation m V u x) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h (y : Index m) :
      (fderiv ℝ (mixed y.2 1 u) x (V l x)) ^ 2 ≤ dissipation m V u x := by
    let F (z : Index m) (j : Fin 3) := (fderiv ℝ (mixed z.2 1 u) x (V j x)) ^ 2
    have h₁ : F y l ≤ ∑ j, F y j :=
      Finset.single_le_sum (f := F y) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    have h₂ : (∑ j, F y j) ≤ ∑ z, ∑ j, F z j :=
      Finset.single_le_sum (f := fun z => ∑ j, F z j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y)
    exact h₁.trans h₂
  simpa only [indexOf] using h (indexOf hn I)

/-- The Hessian of a mixed derivative consumes two additional orders. -/
theorem hessian_le_sqrt_energy (hu : ContDiff ℝ ∞ u) (hr : r + 2 ≤ k) (I : Word r)
    (x : Phase) (i j : Direction) :
    |fderiv ℝ (fderiv ℝ (mixed I 1 u)) x (dir 1 i) (dir 1 j)| ≤ Real.sqrt (energy k u x) := by
  have h := mixed_le_sqrt_energy hr (prepend i (prepend j I)) u x
  rw [mixed_cons i _ 1 hu, mixed_cons j _ 1 hu, directional_twice _ _ (mixed_smooth I 1 hu)] at h
  exact h

private theorem sum_le_const {ι : Type} [Fintype ι] {f : ι → ℝ} {D : ℝ}
    (h : ∀ i, |f i| ≤ D) : |∑ i, f i| ≤ Fintype.card ι * D := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem sum_six {f : Direction → ℝ} {D : ℝ}
    (h : ∀ i, |f i| ≤ D) : |∑ i, f i| ≤ 6 * D := by
  simpa [Direction] using sum_le_const h

private theorem sum_three {f : Fin 3 → ℝ} {D : ℝ}
    (h : ∀ i, |f i| ≤ D) : |∑ i, f i| ≤ 3 * D := by
  simpa using sum_le_const h

/-- A termwise cost covering both possible counts of matrix derivatives. -/
def hitCost (m : ℕ) (B : ℝ) : ℝ := 108 * (2 ^ m * B ^ 2) + 36 * B

/-- The common constant is nonnegative. -/
theorem hitCost_nonneg (m : ℕ) (hB : 0 ≤ B) : 0 ≤ hitCost m B := by
  unfold hitCost
  positivity

/-- A contraction bounded by the ordinary energy whenever two more
derivatives are available. The coefficient can have any order through m. -/
theorem hit_le_energy (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    (hn : n ≤ m) (hr : r + 2 ≤ k) (J : Word n) (I : Word r) (x : Phase) :
    |hit J V (mixed I 1 u) x| ≤ hitCost m B * Real.sqrt (energy k u x) := by
  have hB := zero_le_one.trans (hV 0).one
  let X := Real.sqrt (energy k u x)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have h (l : Fin 3) : |columnHit J (V l) (mixed I 1 u) x| ≤
      6 * (6 * (2 ^ m * B ^ 2 * X)) := by
    unfold columnHit
    refine sum_six fun i => sum_six fun j => ?_
    rw [abs_mul]
    exact mul_le_mul ((hV l).pair_le hn J i j x) (hessian_le_sqrt_energy hu hr I x i j)
      (abs_nonneg _) (by positivity)
  refine (sum_three h).trans ?_
  change _ ≤ hitCost m B * X
  rw [hitCost, add_mul]
  exact (show _ = 108 * (2 ^ m * B ^ 2) * X by ring).trans_le
    (le_add_of_nonneg_right (by positivity))

/-- The one-derivative contraction only costs the square root of the
dissipation because of the remaining column. -/
theorem hit_one_le_dissipation (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    (hr : r + 1 ≤ m) (J : Word 1) (I : Word r) (x : Phase) :
    |hit J V (mixed I 1 u) x| ≤ hitCost m B * Real.sqrt (dissipation m V u x) := by
  have hB := zero_le_one.trans (hV 0).one
  let Y := Real.sqrt (dissipation m V u x)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have h (l : Fin 3) : |columnHit J (V l) (mixed I 1 u) x| ≤ 2 * (6 * (B * Y)) := by
    have heq : J = ![J 0] := by funext i; fin_cases i; rfl
    rw [heq, columnHit_one (hV l) hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    refine sum_six fun i => ?_
    rw [abs_mul]
    exact mul_le_mul ((hV l).deriv (by omega) ![J 0] i x)
      (column_le_sqrt_dissipation hr (prepend i I) V u x l) (abs_nonneg _) hB
  refine (sum_three h).trans ?_
  change _ ≤ hitCost m B * Y
  rw [hitCost, add_mul]
  exact (show _ = 36 * B * Y by ring).trans_le (le_add_of_nonneg_left (by positivity))

/-- Each non-leading term in the expansion is bounded with no loss
of derivatives outside the column dissipation. -/
theorem hit_le (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    (hn : 0 < n) (hnr : n + r ≤ m) (J : Word n) (I : Word r) (x : Phase) :
    |hit J V (mixed I 1 u) x| ≤
      hitCost m B * (Real.sqrt (energy m u x) + Real.sqrt (dissipation m V u x)) := by
  have hc := hitCost_nonneg m (zero_le_one.trans (hV 0).one)
  rw [mul_add]
  by_cases he : n = 1
  · subst n
    exact (hit_one_le_dissipation hV hu (by omega) J I x).trans
      (le_add_of_nonneg_left (by positivity))
  exact (hit_le_energy hV hu (by omega) (by omega) J I x).trans
    (le_add_of_nonneg_right (by positivity))

/-- A single energy word tested against the commutator. -/
theorem mixed_commutator_le (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    (hn : n ≤ m) (I : Word n) (x : Phase) :
    |mixed I 1 (op V u) x - op V (mixed I 1 u) x| ≤
      2 ^ m * hitCost m B * (Real.sqrt (energy m u x) + Real.sqrt (dissipation m V u x)) := by
  let e := expansion I
  rw [mixed_op_eq hV hu e, add_sub_cancel_left, mul_assoc]
  have hc := hitCost_nonneg m (zero_le_one.trans (hV 0).one)
  rw [← zero_add (∑ z, hit (e.part z).left V (mixed (e.part z).right 1 u) x)]
  refine e.abs_add_sum_le hn (by rw [abs_zero]; positivity) fun z => ?_
  exact hit_le hV hu (e.part z).pos ((e.part z).lengths.le.trans hn)
    (e.part z).left (e.part z).right x

/-- With two spare derivatives every term, including the principal
term, is bounded by the ordinary energy. -/
theorem mixed_op_le (hV : ∀ l, ColumnBound m B (V l)) (hu : ContDiff ℝ ∞ u)
    (hn : n ≤ m) (I : Word n) (x : Phase) :
    |mixed I 1 (op V u) x| ≤
      2 ^ m * hitCost m B * Real.sqrt (energy (m + 2) u x) := by
  let e := expansion I
  rw [mixed_op_eq hV hu e, mul_assoc]
  refine e.abs_add_sum_le hn ?_ ?_
  · rw [← hit_empty hV]
    exact hit_le_energy hV hu (Nat.zero_le m) (by omega) ![] I x
  · intro z
    have hlen := (e.part z).lengths
    exact hit_le_energy hV hu (by omega) (by omega) (e.part z).left (e.part z).right x

end Landau.Galerkin
