module

public import Landau.Galerkin.HitBounds

/-!
# The pointwise Galerkin energy estimates

For the Fourier projection argument of §3.1 following (3.3)
(`eq:delay`), `commutator_estimate` absorbs all derivatives above
order m into the column dissipation, with constants independent of
the Galerkin dimension. `energy_op_le` gives the bound used for the
time derivative, with two additional orders of the solution.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace Landau.Galerkin
open Bernstein (Index index_le)

variable {a b : ℝ} {K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}

private theorem absorb (D X Y : ℝ) :
    D * X * (X + Y) ≤ Y ^ 2 + (D + D ^ 2) * X ^ 2 := by
  linarith only [sq_nonneg (Y - D * X), sq_nonneg Y, sq_nonneg (D * X)]

/-- The commutator in the energy identity costs at most one copy of the
dissipation plus a multiple of the energy, uniformly in time and space. -/
theorem commutator_estimate (hV : ∀ l, Linear.SpatiallySmooth a b (V l)) (hK : IsCompact K)
    (hout : ∀ l t, t ∈ Icc a b → ∀ x ∉ K, V l t x = 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ x,
      (∑ i : Index m, mixed i.2 1 u x *
        (mixed i.2 1 (op (fun l => V l t) u) x - op (fun l => V l t) (mixed i.2 1 u) x)) ≤
        dissipation m (fun l => V l t) u x + C * energy m u x := by
  obtain ⟨B, hB, hb⟩ := exists_columnBound hV hK hout m
  let D := (Fintype.card (Index m) : ℝ) * (2 ^ m * hitCost m B)
  have hc := hitCost_nonneg m (zero_le_one.trans hB)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D + D ^ 2, by positivity, ?_⟩
  intro t ht u hu x
  let X := Real.sqrt (energy m u x)
  let Y := Real.sqrt (dissipation m (fun l => V l t) u x)
  have hX : X ^ 2 = energy m u x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : Y ^ 2 = dissipation m (fun l => V l t) u x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _i : Index m, X * (2 ^ m * hitCost m B * (X + Y)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mixed_commutator_le (fun l => hb l t ht) hu (index_le i) i.2 x
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (mixed_le_sqrt_energy (index_le i) i.2 u x) h (abs_nonneg _)
        (Real.sqrt_nonneg _)
    _ = D * X * (X + Y) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold D
      ring
    _ ≤ Y ^ 2 + (D + D ^ 2) * X ^ 2 := absorb _ _ _
    _ = _ := by rw [hY, hX]

/-- With two extra orders of input regularity, the full operator is
bounded on the order-m energy, uniformly over the slab. -/
theorem energy_op_le (hV : ∀ l, Linear.SpatiallySmooth a b (V l)) (hK : IsCompact K)
    (hout : ∀ l t, t ∈ Icc a b → ∀ x ∉ K, V l t x = 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ x,
      energy m (op (fun l => V l t) u) x ≤ C * energy (m + 2) u x := by
  obtain ⟨B, _, hb⟩ := exists_columnBound hV hK hout m
  let D := 2 ^ m * hitCost m B
  refine ⟨Fintype.card (Index m) * D ^ 2, by positivity, ?_⟩
  intro t ht u hu x
  have hE : 0 ≤ energy (m + 2) u x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ _i : Index m, D ^ 2 * energy (m + 2) u x := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : |mixed i.2 1 (op (fun l => V l t) u) x| ≤ D * Real.sqrt (energy (m + 2) u x) :=
        mixed_op_le (fun l => hb l t ht) hu (index_le i) i.2 x
      simpa only [sq_abs, mul_pow, Real.sq_sqrt hE] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Landau.Galerkin
