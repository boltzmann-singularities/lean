module

public import Boltzmann.Angular.Area.Symmetry
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Coordinate moments of the uniform sphere law

Section 1, the spherical measure in `eq:boltz`. Differentiating the
reflection identity in a coordinate plane relates moments two orders
apart. The three coordinate squares sum to one, closing the recurrence.

Equation (1.1) (`eq:boltz`). See `Area.moment_step` and `Area.moment_eq`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter Topology

/-- The observable annihilated by reflection in a tilted plane. -/
def tilted (i j : Fin 3) (n : ℕ) (t : ℝ) (z : Vel) : ℝ :=
  (z i + t * z j) ^ (n + 1) * (z j - t * z i)

/-- Derivative in the tilt parameter. -/
def slope (i j : Fin 3) (n : ℕ) (t : ℝ) (z : Vel) : ℝ :=
  ((n : ℝ) + 1) * (z i + t * z j) ^ n * z j * (z j - t * z i) -
    (z i + t * z j) ^ (n + 1) * z i

/-- Pointwise differentiation at every tilt. -/
theorem tilted_hasDerivAt (i j : Fin 3) (n : ℕ) (t : ℝ) (z : Vel) :
    HasDerivAt (fun r => tilted i j n r z) (slope i j n t z) t := by
  have h₁ := ((hasDerivAt_id' t).mul_const (z j)).const_add (z i)
  have h₂ := ((hasDerivAt_id' t).mul_const (z i)).const_sub (z j)
  simpa [tilted, slope, sub_eq_add_neg] using (h₁.fun_pow (n + 1)).fun_mul h₂

/-- Integrable domination for differentiation under the sphere law. -/
theorem slope_bound (i j : Fin 3) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {z : Vel} (hz : ‖z‖ = 1) :
    ‖slope i j n t z‖ ≤ ((n : ℝ) + 1) * 2 ^ n * 1 * 2 + 2 ^ (n+1) * 1 := by
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hx := coordinate_le hz i
  have hy := coordinate_le hz j
  have h₁ : |z i + t * z j| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hx, mul_le_mul ht' hy (abs_nonneg _) zero_le_one]
  have h₂ : |z j - t * z i| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hy, mul_le_mul ht' hx (abs_nonneg _) zero_le_one]
  rw [Real.norm_eq_abs, slope]
  apply (abs_sub _ _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  gcongr

/-- The integral of the derivative vanishes by the reflection identity. -/
theorem integral_slope_zero {i j : Fin 3} (h : i ≠ j) (n : ℕ) :
    (∫ z, slope i j n 0 z ∂azimuth 0) = 0 := by
  have hd : HasDerivAt (fun t => ∫ z, tilted i j n t z ∂azimuth 0)
      (∫ z, slope i j n 0 z ∂azimuth 0) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := azimuth 0)
      (F := tilted i j n) (F' := slope i j n)
      (bound := fun _ => ((n : ℝ) + 1) * 2 ^ n * 1 * 2 + 2 ^ (n+1) * 1)
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun _ => (integrable_uniform (by unfold tilted; fun_prop)).aestronglyMeasurable)
      (integrable_uniform (by unfold tilted; fun_prop))
      (integrable_uniform (by unfold slope; fun_prop)).aestronglyMeasurable
      ?_ (integrable_const _) (Eventually.of_forall fun z t _ => tilted_hasDerivAt i j n t z)).2
    filter_upwards [ae_azimuth 0] with z hz t ht
    exact slope_bound i j n ht hz.1
  have he : (fun t => ∫ z, tilted i j n t z ∂azimuth 0) = fun _ => (0 : ℝ) :=
    funext (tilted_zero h (n + 1))
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Moment of the first sphere coordinate. -/
def moment (n : ℕ) : ℝ := ∫ z : Vel, (z 0) ^ n ∂azimuth 0

/-- The coordinate recurrence in dimension three. -/
theorem moment_step (n : ℕ) :
    ((n : ℝ) + 3) * moment (n + 2) = ((n : ℝ) + 1) * moment n := by
  have h (j : Fin 3) : Integrable (slope 0 j n 0) (azimuth 0) :=
    integrable_uniform (by unfold slope; fun_prop)
  have hm (n : ℕ) : Integrable (fun z : Vel => (z 0) ^ n) (azimuth 0) :=
    integrable_uniform (by fun_prop)
  have he : (fun z => slope 0 1 n 0 z + slope 0 2 n 0 z) =ᵐ[azimuth 0]
      (fun z : Vel => ((n : ℝ) + 1) * z 0 ^ n - ((n : ℝ) + 3) * z 0 ^ (n+2)) := by
    filter_upwards [ae_azimuth 0] with z hz
    have hs := EuclideanSpace.norm_sq_eq z
    rw [hz.1, Fin.sum_univ_three] at hs
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at hs
    simp only [slope, zero_mul, add_zero, sub_zero, pow_succ]
    linear_combination -((n : ℝ) + 1) * z 0 ^ n * hs
  have hi := integral_congr_ae he
  rw [integral_add (h 1) (h 2), integral_slope_zero (by decide : (0 : Fin 3) ≠ 1),
    integral_slope_zero (by decide : (0 : Fin 3) ≠ 2),
    integral_sub ((hm n).const_mul _) ((hm (n+2)).const_mul _),
    integral_const_mul, integral_const_mul, zero_add] at hi
  exact (sub_eq_zero.mp hi.symm).symm

/-- Explicit moments on the sphere. -/
theorem moment_eq (n : ℕ) :
    moment n = (1 - (-1 : ℝ) ^ (n+1)) / (2 * ((n : ℝ) + 1)) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [moment]
  | one =>
    have hz := odd_zero (u := 0) (y := axis 0) (by simp) 0
    simpa [moment, axis_coordinate] using hz
  | more n ih _ =>
    have he := moment_step n
    rw [ih] at he
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd' : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [show n + 2 + 1 = n + 1 + 2 by omega, pow_add]
    push_cast
    exact (mul_left_cancel₀ hd'.ne') (he.trans (by field_simp; ring))

end Boltzmann.Area
