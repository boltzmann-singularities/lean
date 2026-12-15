module

public import BoltzmannBlowup.Fluid.HeatPositive.Nonnegative

/-!
# Derivatives of a moving polynomial

The compact barrier for §2 (`sec:regular`, `eq:approx`) follows a
straight path in space. Its interior is an exponentially damped square
of the signed squared-radius deficit.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S t : ℝ} {U : Field} {p : ℝ → Vel → ℝ}

/-- Uniform squared speed in a frame moving at velocity `v`. -/
theorem relative_speed (hu : HydroSolution S U p) (v : Vel) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖U t x - v‖ ^ 2 ≤ C := by
  obtain ⟨B,hB,hb⟩ := speed_bound hu
  refine ⟨2 * B + 2 * ‖v‖ ^ 2,by positivity,?_⟩
  intro t ht x
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U t x) v) 2).trans ?_
  nlinarith only [hb t ht x,sq_nonneg (‖U t x‖ - ‖v‖)]

/-- Displacement from the moving center. -/
def offset (y v : Vel) (t : ℝ) (x : Vel) := x - (y + t • v)

/-- Positive precisely inside the moving ball. -/
def deficit (y v : Vel) (r t : ℝ) (x : Vel) := r^2 - ‖offset y v t x‖^2

/-- Smooth continuation of the interior formula. -/
def interiorBump (y v : Vel) (r a K t : ℝ) (x : Vel) :=
  a * Real.exp (-K * t) * deficit y v r t x ^ 2

/-- Time derivative of the signed deficit. -/
theorem deficit_time (y v : Vel) (r t : ℝ) (x : Vel) :
    HasDerivAt (fun s => deficit y v r s x) (2 * ⟪offset y v t x,v⟫) t := by
  have hd : HasDerivAt (fun s => offset y v s x) (-v) t := by
    simpa only [one_smul] using!
      ((((hasDerivAt_id' t).smul_const v).const_add y).const_sub x)
  simpa only [inner_neg_right,mul_neg,neg_neg] using! hd.norm_sq.const_sub (r^2)

/-- Time derivative of the interior formula. -/
theorem interior_time (y v : Vel) (r a K t : ℝ) (x : Vel) :
    HasDerivAt (fun s => interiorBump y v r a K s x)
      (a * Real.exp (-K*t) * (-K * deficit y v r t x ^ 2 +
        4 * deficit y v r t x * ⟪offset y v t x,v⟫)) t := by
  have hq := (deficit_time y v r t x).pow 2
  have hp := (((hasDerivAt_id' t).const_mul (-K)).exp.const_mul a).mul hq
  convert! hp using 1
  norm_num [Pi.pow_apply]
  ring

/-- First and second spatial derivatives of the interior formula. -/
theorem interior_space (y v : Vel) (r a K t : ℝ) (x : Vel) (i : Fin 3) :
    Row (fun s => interiorBump y v r a K t (ray x i s))
      (a * Real.exp (-K*t) * (-4 * deficit y v r t x * (offset y v t x) i))
      (a * Real.exp (-K*t) * (8 * (offset y v t x) i ^ 2 - 4 * deficit y v r t x)) := by
  have hq := (ray_sq x (y + t • v) i).const_sub (r^2)
  have hp := hq.square.scale (a * Real.exp (-K*t))
  convert! hp using 1 <;> rw [ray_zero] <;> unfold deficit offset <;> ring

end BoltzmannBlowup.Fluid.Thermal.Positive
