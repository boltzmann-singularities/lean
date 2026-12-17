module

public import Boltzmann.Data.Entropy

/-!
# Local Gaussian decay and integrability of the initial datum

The spatial maximum of the datum in `eq:data` (1.2) has an algebraic tail
(`peak_bounds`), but on a bounded set of positions the data have two-sided
Gaussian decay in velocity. The upper estimate here works on any time interval a
positive distance from the focus. We also record the absolute entropy and spatial
second moment of the actual initial datum.

The main results are `datum_local_gaussian` and `datum_integrals`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set

/-- Upper Gaussian bound when x remains bounded and the time is separated
from one. The velocity decay rate is independent of the spatial radius. -/
theorem free_local_gaussian_upper {p ε t R δ : ℝ} (hp : 0 ≤ p) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) (ht : δ ≤ |1 - t|) {x : Vel} (hx : ‖x‖ ≤ R) (v : Vel) :
    free p ε t x v ≤ ε * Real.exp ((tilt p ^ 2 + R ^ 2) / 2) *
      Real.exp (-(δ ^ 2 * ‖v‖ ^ 2) / 4) := by
  have hv : δ * ‖v‖ ≤ ‖Y t x v‖ + R := by
    have hu := norm_sub_le (Y t x v) x
    rw [Y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hu
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
      (hu.trans (add_le_add le_rfl hx))
  have hsq := pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg v)) hv 2
  refine (free_upper p he t x v).trans ?_
  rw [mul_assoc ε (Real.exp _), ← Real.exp_add]
  refine mul_le_mul (mul_le_of_le_one_right he
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (neg_nonpos.mpr hp)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le he
  nlinarith only [hsq, sq_nonneg (‖Y t x v‖ - R)]

/-- A lower bound by a Gaussian of fixed decay rate, valid on the whole slab. -/
theorem free_local_gaussian_lower {p ε t R : ℝ} (hp : 0 ≤ p) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0 : ℝ) 2) {x : Vel} (hx : ‖x‖ ≤ R) (v : Vel) :
    ε * Real.exp (-((1 + p ^ 2) / 2) - tilt p ^ 2 / 4 - 4 * R ^ 2) *
      Real.exp (-(9 * ‖v‖ ^ 2) / 2) ≤ free p ε t x v := by
  have hτ : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hy : ‖Y t x v‖ ≤ R + ‖v‖ := by
    apply (norm_add_le x ((1 - t) • v)).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add hx (mul_le_of_le_one_left (norm_nonneg _) hτ)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hB := mul_le_mul_of_nonneg_right (Real.log_le_self (bracket_pos v).le) hp
  refine le_trans ?_ (free_lower p he t x v)
  rw [mul_assoc, mul_assoc ε (bracket _ ^ _), Real.rpow_def_of_pos (bracket_pos _),
    ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) he
  nlinarith only [hsq, sq_nonneg (R - ‖v‖), hB, sq_nonneg (p - bracket v), bracket_sq v]

/-- The two-sided local Gaussian comparison in §1 following `eq:data`. -/
theorem datum_local_gaussian {p ε : ℝ} (hp : 0 ≤ p) (he : 0 < ε) (R : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Vel, ‖x‖ ≤ R → ∀ v : Vel,
      c * Real.exp (-(9 * ‖v‖ ^ 2) / 2) ≤ datum p ε x v ∧
        datum p ε x v ≤ C * Real.exp (-(‖v‖ ^ 2) / 4) := by
  refine ⟨ε * Real.exp (-((1 + p ^ 2) / 2) - tilt p ^ 2 / 4 - 4 * R ^ 2),
    ε * Real.exp ((tilt p ^ 2 + R ^ 2) / 2), by positivity, by positivity, ?_⟩
  intro x hx v
  refine ⟨free_local_gaussian_lower hp he.le (by norm_num) hx v, ?_⟩
  simpa only [datum, one_pow, one_mul] using
    free_local_gaussian_upper hp he.le (δ := 1) zero_le_one (t := 0) (by simp) hx v

/-- Finite spatial moment and absolute entropy of the prescribed initial datum. -/
theorem datum_integrals {p ε : ℝ} (hp : 5 < p) (he : 0 < ε) :
    Integrable (fun z : Vel × Vel => ‖z.1‖ ^ 2 * datum p ε z.1 z.2) ∧
      Integrable (fun z : Vel × Vel => datum p ε z.1 z.2 * |Real.log (datum p ε z.1 z.2)|) := by
  have hm := (contDiff_omega_iff_analyticOnNhd.mpr (datum_analytic p ε)).continuous.measurable
  have hn (z : Vel × Vel) := (datum_pos p he z.1 z.2).le
  have hA := mul_nonneg (show 0 ≤ freeBound p from (Real.exp_pos _).le) he.le
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  exact ⟨(spatial_moment_of_W hp hA ht hm hn (free_le_W hp he.le 0)).1,
    (absolute_entropy_of_W hp hA ht hm hn (free_le_W hp he.le 0)).1⟩

end Boltzmann
