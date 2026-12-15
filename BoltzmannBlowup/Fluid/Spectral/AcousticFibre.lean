module

public import BoltzmannBlowup.Fluid.Spectral.StressFibre

/-!
# Local bounds for acoustic fluxes

For Remark 4 after `sec:conclude`, subtracting the fast acoustic
pressure and velocity terms leaves only bounded contributions.
The results `coord_error_le` and `energy_error_le` need no
regularity in the spatial variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy LerayEntropy.Dynamic Expansion
open LerayEntropy.Leading (Fiber)
open Energy (collisionVolume)
open Averaging (ST)

variable {ε : ℝ} {F : Gas} {z : ST} {W : Vel → ℝ} {J : Pair → ℝ}

/-- Budget coefficient for an acoustic flux after the singular part
has been removed. -/
def acousticConstant (W : Vel → ℝ) (J : Pair → ℝ) :=
  profileNorm W + 2 * size collisionVolume J

/-- The acoustic coefficient is nonnegative. -/
theorem acousticConstant_nonneg (W : Vel → ℝ) (J : Pair → ℝ) :
    0 ≤ acousticConstant W J := by
  unfold acousticConstant profileNorm size
  positivity

/-- The two collision observables have the same budget estimate
once the singular balance has been identified. -/
theorem acoustic_error_le (h : Fiber ε F z.1 z.2) (hw : Function.HasTemperateGrowth W)
    (hj : MemLp J 2 collisionVolume) {S : ℝ}
    (hs : linearMoment W ε (fluct ε F z.1 z.2) = collisionFlux J ε F z + S) :
    |momentFlux W ε F z - S| ≤ momentConstant W * localError W ε F z +
      acousticConstant W J * localBudget ε F z := by
  have he : momentFlux W ε F z - S = momentError W ε F z +
      (quadraticMoment W (fluct ε F z.1 z.2) + collisionFlux J ε F z) := by
    rw [momentError,hs]
    ring
  have hq := (quadratic_bound hw h.phase).2
  have hl : size volume (fluct ε F z.1 z.2) ^ 2 ≤ localBudget ε F z :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [he,acousticConstant,add_mul]
  exact (abs_add_le ..).trans (add_le_add (moment_error_le hw h)
    ((abs_add_le ..).trans (add_le_add
      (hq.trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))) (collisionFlux_le h hj))))

/-- The momentum acoustic error has bounded local mass. -/
theorem coord_error_le (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    let W := fun v : Vel => v i * coord j v
    |coordError ε F i j z| ≤ momentConstant W * localError W ε F z +
      acousticConstant W (jump (stressMode i j)) * localBudget ε F z :=
  acoustic_error_le h (coord_growth i j) (jump_memLp (stress_mem i j)) (linear_coord h i j)

/-- The energy acoustic error has bounded local mass. -/
theorem energy_error_le (h : Fiber ε F z.1 z.2) (i : Fin 3) :
    let W := fun v : Vel => v i * energy v
    |energyError ε F i z| ≤ momentConstant W * localError W ε F z +
      acousticConstant W (jump (heatMode i)) * localBudget ε F z :=
  acoustic_error_le h (energy_growth i) (jump_memLp (heat_mem i)) (linear_energy h i)

end BoltzmannBlowup.Fluid.Spectral
