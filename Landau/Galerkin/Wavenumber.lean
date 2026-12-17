module

public import Landau.Galerkin.Modes

/-!
# Comparison of lattice frequency and physical angular frequency

For a general linear cube chart the six phase directions need not
be aligned with the reference coordinate axes. The inverse chart
gives a fixed bound for the Euclidean length of the lattice vector
in terms of the six physical derivatives of its angular phase.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace Landau.Galerkin

/-- The finite Fourier sums are nested as the radius grows. -/
theorem frequencies_mono : Monotone frequencies := by
  intro n m hnm k hk
  exact mem_frequencies.mpr ((mem_frequencies.mp hk).trans (Nat.pow_le_pow_left hnm _))

/-- Express the squared lattice norm using real coordinates. -/
theorem lengthSq_real (k : Lattice) :
    (lengthSq k : ℝ) = ∑ i, (k i : ℝ) ^ 2 := by
  rw [lengthSq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

namespace Cube

variable (c : Cube)

/-- Evaluating the angular phase in an inverse chart direction
recovers one lattice coordinate multiplied by 2π. -/
theorem angle_oscillator (k : Lattice) (i : Direction) :
    c.angle k (c.chart.symm (Pi.single i 1)) = 2 * π * k i := by
  rw [angle_apply, c.chart.apply_symm_apply]
  simp [Pi.single_apply]

/-- The square in any direction is bounded by the sum of the six
coordinate squares times the sum of squared components of the direction. -/
theorem angle_sq_le (k : Lattice) (v : Phase) :
    c.angle k v ^ 2 ≤ (∑ d, phaseCoord v d ^ 2) * ∑ d, c.angle k (dir 1 d) ^ 2 := by
  have he : c.angle k v = ∑ d, phaseCoord v d * c.angle k (dir 1 d) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (c.angle k) (sum_phaseCoord_smul_dir v).symm
  rw [he]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A constant depending only on the chosen chart compares the squared
lattice norm to the physical angular frequencies. -/
theorem exists_frequency_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Lattice, (lengthSq k : ℝ) ≤
      C * ∑ d : Direction, (c.angle k (dir 1 d)) ^ 2 := by
  let v : Direction → Phase := fun i => c.chart.symm (Pi.single i 1)
  let A := ∑ i, ∑ d, phaseCoord (v i) d ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨A + 1, by positivity, fun k => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  unfold A
  rw [lengthSq_real, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (c.angle_sq_le k (v i))
  unfold v
  rw [angle_oscillator, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [Real.two_le_pi]))

end Cube
end Landau.Galerkin
