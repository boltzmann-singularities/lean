module

public import BoltzmannBlowup.Fluid.Spectral.LinearTerms

/-!
# Closure of the traceless momentum flux on a velocity fibre

In Remark 4 after `sec:conclude`, one half of the advective
tensor comes from the projected stress and the other half from
the quadratic correction to the linearised collision integral.
The theorem `stress_error_le` bounds what remains.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy LerayEntropy.Dynamic Expansion
open LerayEntropy.Leading (Fiber)
open Energy (collisionVolume)
open Averaging (ST)

variable {ε : ℝ} {F : Gas} {z : ST}

/-- A quadratic monomial has temperate growth. -/
theorem coord_growth (i j : Fin 3) :
    Function.HasTemperateGrowth (fun v : Vel => v i * coord j v) :=
  (temperate_coord i).mul (temperate_coord j)

/-- The energy flux polynomial has temperate growth. -/
theorem energy_growth (i : Fin 3) :
    Function.HasTemperateGrowth (fun v : Vel => v i * energy v) :=
  (temperate_coord i).mul CollisionMode.pressure.growth

/-- Removing the trace commutes with the renormalised velocity integral. -/
theorem momentumFlux_eq (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    momentumFlux ε F i j z = momentFlux (stress (axis i) (axis j)) ε F z := by
  let B := fun v => Renormalized.normalized beta F z.1 (z.2,v)
  let A (i j : Fin 3) (v : Vel) := B v * ((v i * coord j v) * cutoff ε v)
  have hi (i j) : Integrable (A i j) := moment_int (coord_growth i j) h
  have he : (∫ v, B v * (stress (axis i) (axis j) v * cutoff ε v)) =
      (∫ v, A i j v) - (delta i j / 3) * (∑ k, ∫ v, A k k v) := by
    have ha : Integrable (fun v => ∑ k, A k k v) :=
      integrable_finsetSum _ fun k _ => hi k k
    rw [← integral_finsetSum _ (f := fun k => A k k) (fun k _ => hi k k),
      ← integral_const_mul,← integral_sub (hi i j) (ha.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [A,stress,axes,inner_axis v,coord,← Finset.mul_sum,← Finset.sum_mul,← sq,
      ← EuclideanSpace.real_norm_sq_eq v]
    ring
  unfold momentumFlux transport momentFlux
  change (∫ v, A i j v) / ε ^ 2 - delta i j * (∑ k, (∫ v, A k k v) / ε ^ 2) / 3 =
    (∫ v, B v * (stress (axis i) (axis j) v * cutoff ε v)) / ε ^ 2
  rw [he,← Finset.sum_div]
  ring

/-- The macroscopic stress moment is half the advective tensor. -/
theorem quadratic_stress (h : Gas) (i j : Fin 3) (z : ST) :
    quadraticMoment (stress (axis i) (axis j)) (h z.1 z.2) = advective h i j z / 2 :=
  stress_P (h z.1 z.2) i j

/-- The projected quadratic jump has the opposite sign to the macroscopic
stress moment. -/
theorem nonlinear_eq (h : Gas) (i j : Fin 3) (z : ST) :
    nonlinear (jump (stressMode i j)) (P (h z.1 z.2)) = -(advective h i j z / 2) :=
  neg_eq_iff_eq_neg.mp (nonlinear_stress (h z.1 z.2) i j)

/-- The local budget controls the advective tensor. -/
theorem advective_le (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    |advective (fluct ε F) i j z| ≤
      2 * profileNorm (stress (axis i) (axis j)) * localBudget ε F z := by
  let A := stress (axis i) (axis j)
  have he := (quadratic_bound (temperate_stress (axis i) (axis j)) h.phase).2
  have hq : advective (fluct ε F) i j z =
      2 * quadraticMoment A (fluct ε F z.1 z.2) := by
    unfold A
    rw [quadratic_stress]
    ring
  rw [hq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.sqrt_nonneg _))) (by norm_num)

/-- Exact stress remainder, before estimating either term. -/
theorem stress_error_eq (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    let H := fluct ε F z.1 z.2
    let J := jump (stressMode i j)
    stressError ε F i j z = momentError (stress (axis i) (axis j)) ε F z -
      (nonlinear J H - nonlinear J (P H)) := by
  simp only [stressError,momentumFlux_eq h,momentError,linear_stress h,quadratic_stress,
    nonlinear_eq,collisionFlux,stressField,flux]
  ring

/-- Pointwise stress estimate with a locally vanishing majorant. -/
theorem stress_error_le (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    |stressError ε F i j z| ≤ (momentConstant (stress (axis i) (axis j)) +
      4 * size collisionVolume (jump (stressMode i j))) *
        localError (stress (axis i) (axis j)) ε F z := by
  rw [stress_error_eq h,add_mul]
  exact (abs_sub ..).trans (add_le_add (moment_error_le (temperate_stress _ _) h)
    (nonlinear_error _ h (jump_memLp (stress_mem i j))))

end BoltzmannBlowup.Fluid.Spectral
