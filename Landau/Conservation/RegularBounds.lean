module

public import Landau.Conservation.RegularDeriv
public import Landau.Conservation.Decay

/-!
# Bounded coefficients for integration by parts

Section 4.1, test of (1.1) (`eq:Landau`). For a fixed positive
regularisation parameter δ all the matrix entries, drift components and
coordinate derivatives occurring in the divergence computation are
bounded continuous functions. Their bounds need not be uniform in δ.
-/

@[expose] public section
noncomputable section

namespace Landau.Conservation

variable {δ : ℝ}

/-- A reciprocal power of the regularised radius is uniformly bounded. -/
theorem bounded_recip (hδ : 0 < δ) (n : ℕ) :
    BoundedCoefficient (fun u => 1 / radius δ u ^ n) := by
  refine ⟨continuous_const.div ((continuous_radius δ).pow _) (fun u =>
    pow_ne_zero _ (radius_pos hδ u).ne'), 1 / δ ^ n, by positivity, fun u => ?_⟩
  have hr := radius_pos hδ u
  rw [abs_of_pos (by positivity : 0 < 1 / radius δ u ^ n)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ.le (le_radius _ _) n)

/-- A single velocity coordinate costs one power of the radius. -/
theorem bounded_coord_div (hδ : 0 < δ) (i : Fin 3) (n : ℕ) :
    BoundedCoefficient (fun u => u i / radius δ u ^ (n + 1)) := by
  refine ⟨(PiLp.continuous_apply _ _ i).div ((continuous_radius δ).pow _)
    (fun u => pow_ne_zero _ (radius_pos hδ u).ne'), 1 / δ ^ n, by positivity, fun u => ?_⟩
  have hr := radius_pos hδ u
  rw [abs_div, abs_of_pos (pow_pos hr _), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, pow_succ']
  have hi : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i
  exact mul_le_mul (hi.trans (norm_le_radius _ _))
    (pow_le_pow_left₀ hδ.le (le_radius δ u) _) (by positivity) hr.le

/-- The regularised matrix is uniformly bounded at fixed δ. -/
theorem bounded_reg (hδ : 0 < δ) (i j : Fin 3) : BoundedCoefficient (reg δ i j) := by
  refine ⟨?_, 1 / δ, by positivity, fun u => ?_⟩
  · unfold reg
    exact Continuous.div (by fun_prop) ((continuous_radius δ).pow _)
      (fun u => pow_ne_zero _ (radius_pos hδ u).ne')
  by_cases hu : u = 0
  · simpa [hu, reg] using one_div_nonneg.mpr hδ.le
  have hn := norm_pos_iff.mpr hu
  have hr := radius_pos hδ u
  have hq := div_pos hn hr
  have hq' := (div_le_one hr).mpr (norm_le_radius δ u)
  rw [reg_eq, abs_mul, abs_of_nonneg (pow_nonneg hq.le 3)]
  calc
    _ ≤ ‖u‖ / radius δ u * ‖u‖⁻¹ :=
      mul_le_mul (by rw [pow_succ _ 2]
                     exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq'))
        (abs_K_le_inv _ _ _) (abs_nonneg _) hq.le
    _ = 1 / radius δ u := by field_simp
    _ ≤ 1 / δ := one_div_le_one_div_of_le hδ (le_radius _ _)

/-- Control on the regularised drift. -/
theorem bounded_drift (hδ : 0 < δ) (i : Fin 3) : BoundedCoefficient (drift δ i) := by
  unfold drift
  simpa only [mul_div_assoc, show 2 + 1 = 3 by rfl] using
    (BoundedCoefficient.const (-2)).mul (bounded_coord_div hδ i 2)

/-- Control on the regularised negative double divergence. -/
theorem bounded_source (hδ : 0 < δ) : BoundedCoefficient (source δ) := by
  unfold source
  simpa only [mul_one_div] using
    (BoundedCoefficient.const (6 * δ ^ 2)).mul (bounded_recip hδ 5)

private theorem bounded_radial_derivative (hδ : 0 < δ) (i : Fin 3) :
    BoundedCoefficient (fun u => 3 * u i / radius δ u ^ 2) := by
  simpa only [mul_div_assoc, show 1 + 1 = 2 by rfl] using
    (BoundedCoefficient.const 3).mul (bounded_coord_div hδ i 1)

/-- Bounded coordinate derivative of each regularised entry. -/
theorem bounded_dReg (hδ : 0 < δ) (i j : Fin 3) : BoundedCoefficient (dReg δ i j) := by
  have h : BoundedCoefficient
      (fun u : Vel => ((if i = j then u i else 0) - u j) / radius δ u ^ 3) := by
    by_cases he : i = j
    · subst j
      simpa using BoundedCoefficient.const 0
    · simp only [ite_eq_right he, sub_div, zero_div]
      exact (BoundedCoefficient.const 0).sub (bounded_coord_div hδ j 2)
  exact h.sub ((bounded_radial_derivative hδ i).mul (bounded_reg hδ i j))

/-- Bounded coordinate derivative of the drift. -/
theorem bounded_dDrift (hδ : 0 < δ) (i : Fin 3) : BoundedCoefficient (dDrift δ i) := by
  have h : BoundedCoefficient (fun u => -2 / radius δ u ^ 3) := by
    simpa only [mul_one_div] using (BoundedCoefficient.const (-2)).mul (bounded_recip hδ 3)
  exact h.sub ((bounded_radial_derivative hδ i).mul (bounded_drift hδ i))

end Landau.Conservation
