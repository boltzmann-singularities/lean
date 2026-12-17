module

public import Landau.Galerkin.Parts

/-!
# Uniform principal estimate for the Galerkin energy

Section 3.1, after (3.3) (`eq:delay`). Sum the integration-by-parts
identity over every ordered word of length at most m. The same
zeroth-order coefficient appears for every word. Compactness gives
a bound independent of m, time and Fourier dimension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin

open Bernstein

variable {Q K : Set Phase} {V : Fin 3 → Phase → Phase} {u : Phase → ℝ}

/-- Continuity of the pointwise squared norm of all the derivatives. -/
theorem energy_continuous (m : ℕ) (hu : ContDiff ℝ ∞ u) : Continuous (energy m u) :=
  continuous_finsetSum _ fun i _ => (mixed_smooth i.2 1 hu).continuous.pow 2

/-- Continuity of the sum of the good squares. -/
theorem dissipation_continuous (m : ℕ) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hu : ContDiff ℝ ∞ u) : Continuous (dissipation m V u) :=
  continuous_finsetSum _ fun i _ => squares_continuous hV (mixed_smooth i.2 1 hu)

/-- Continuity of the principal energy integrand. -/
theorem principal_continuous (m : ℕ) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x =>
      ∑ i : Index m, mixed i.2 1 u x * op V (mixed i.2 1 u) x) :=
  continuous_finsetSum _ fun i _ => (mixed_smooth i.2 1 hu).continuous.mul
    (op_smooth hV (mixed_smooth i.2 1 hu)).continuous

/-- Exact identity for the simultaneous principal terms through order m. -/
theorem integral_principal (m : ℕ) (hQ : IsCompact Q) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hs : ∀ l, ∀ x ∉ Q, V l x = 0) (hu : ContDiff ℝ ∞ u) :
    (∫ x in Q, ∑ i : Index m, mixed i.2 1 u x * op V (mixed i.2 1 u) x) =
      -(∫ x in Q, dissipation m V u x) + (1 / 2) * ∫ x in Q, divdiv V x * energy m u x := by
  have hd (i : Index m) := mixed_smooth i.2 1 hu
  let A := fun (i : Index m) x => mixed i.2 1 u x * op V (mixed i.2 1 u) x
  let B := fun (i : Index m) x => ∑ l, (fderiv ℝ (mixed i.2 1 u) x (V l x)) ^ 2
  let G := fun (i : Index m) x => divdiv V x * mixed i.2 1 u x ^ 2
  have ha (i : Index m) : Continuous (A i) :=
    (hd i).continuous.mul (op_smooth hV (hd i)).continuous
  have hb (i : Index m) : Continuous (B i) := squares_continuous hV (hd i)
  have hg (i : Index m) : Continuous (G i) :=
    (divdiv_continuous hV).mul ((hd i).continuous.pow 2)
  simp only [dissipation, energy, Finset.mul_sum]
  rw [integral_sum_box hQ A ha, integral_sum_box hQ B hb, integral_sum_box hQ G hg,
    ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_op hQ hV hs (hd i)

/-- One-sided estimate with the full negative dissipation. -/
theorem principal_le (m : ℕ) (hQ : IsCompact Q) (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (hs : ∀ l, ∀ x ∉ Q, V l x = 0) (hu : ContDiff ℝ ∞ u) {C : ℝ}
    (hC : ∀ x ∈ Q, |divdiv V x| ≤ C) :
    (∫ x in Q, ∑ i : Index m, mixed i.2 1 u x * op V (mixed i.2 1 u) x) ≤
      -(∫ x in Q, dissipation m V u x) + (C / 2) * energySq Q m u := by
  have he := energy_continuous m hu
  have h : (∫ x in Q, divdiv V x * energy m u x) ≤ ∫ x in Q, C * energy m u x := by
    refine setIntegral_mono_on
      (((divdiv_continuous hV).mul he).continuousOn.integrableOn_compact hQ)
      ((continuous_const.mul he).continuousOn.integrableOn_compact hQ)
      hQ.measurableSet (fun x hx => ?_)
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x hx))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [integral_const_mul] at h
  rw [integral_principal m hQ hV hs hu, energySq]
  linarith only [h]

/-- The constant is chosen once for the slab and box. No dependence on
the number of modes, the word length or the test field remains. -/
theorem Slab.exists_principal_le {a b : ℝ} {W : Fin 3 → ℝ → Phase → Phase}
    {F : ℝ → Phase → ℝ} (h : Slab a b K W F) (hQ : IsCompact Q) (hK : K ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ m : ℕ, ∀ u : Phase → ℝ, ContDiff ℝ ∞ u →
      (∫ x in Q, ∑ i : Index m,
        mixed i.2 1 u x * op (fun l => W l t) (mixed i.2 1 u) x) ≤
      -(∫ x in Q, dissipation m (fun l => W l t) u x) + C * energySq Q m u := by
  obtain ⟨C, hC, hb⟩ := divdiv_bound hQ h.columns
  refine ⟨C / 2, by positivity, fun t ht m u hu => principal_le m hQ
    (fun l => (h.columns l).smooth t ht) ?_ hu (hb t ht)⟩
  exact fun l x hx => (h.outside t ht x (fun h => hx (hK h))).2 l

end Landau.Galerkin
