module

public import Landau.Hydro.Fields
public import Landau.Hydro.Scale
public import Landau.Data.Shear
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The local Maxwellian example

Section 1.1, following (1.1) (`eq:Landau`). The Gaussian in the moving
position is constant along free trajectories. Its density blows up at
every fixed x even though the full distribution extends smoothly across
the focusing time. Its total mass is infinite at all times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

namespace Landau

/-- The freely transported local Maxwellian of §1.1. -/
def maxwellian : Gas := fun t x v => exp (-‖x + (1 - t) • v‖ ^ 2)

namespace Maxwellian

/-- The velocity slice written in terms of the remaining time s. -/
def slice (s : ℝ) (x v : Vel) : ℝ := exp (-‖x + s • v‖ ^ 2)

/-- Positivity holds through and beyond focusing. -/
theorem positive (t : ℝ) (x v : Vel) : 0 < maxwellian t x v := exp_pos _

/-- Joint smoothness on the whole time axis, including time one. -/
theorem smooth : ContDiff ℝ ∞ (fun z : ℝ × Phase => maxwellian z.1 z.2.1 z.2.2) := by
  unfold maxwellian
  have h : ContDiff ℝ ∞ (fun z : ℝ × Phase => z.2.1 + (1 - z.1) • z.2.2) := by fun_prop
  exact (h.norm_sq (𝕜 := ℝ)).neg.exp

/-- At the focus the distribution loses all velocity dependence. -/
theorem at_focus (x v : Vel) : maxwellian 1 x v = exp (-‖x‖ ^ 2) := by
  simp [maxwellian]

/-- The Gaussian is constant on every characteristic. -/
theorem along (x v : Vel) (t : ℝ) :
    maxwellian t (x + t • v) v = exp (-‖x + v‖ ^ 2) := by
  rw [maxwellian, add_assoc, ← add_smul, add_sub_cancel, one_smul]

/-- The trajectory from −v arrives at zero at time one and carries the
peak value throughout. -/
theorem focusing_line (v : Vel) :
    -v + (1 : ℝ) • v = 0 ∧ ∀ t : ℝ, maxwellian t (-v + t • v) v = 1 := by
  simp [along]

/-- The transport side of (1.1) vanishes identically. -/
theorem transport_zero (x v : Vel) (t : ℝ) :
    HasDerivAt (fun r => maxwellian r (x + r • v) v) 0 t := by
  simp only [along]
  exact hasDerivAt_const _ _

/-- Three-dimensional Gaussian mass. -/
theorem integral_gaussian : (∫ v : Vel, exp (-‖v‖ ^ 2)) = π ^ (3 / 2 : ℝ) := by
  simpa [Vel] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) zero_lt_one

/-- Absolute convergence of the spatial Gaussian integral. -/
theorem integrable_gaussian : Integrable (fun v : Vel => exp (-‖v‖ ^ 2)) := by
  by_contra hn
  have h := integral_undef hn
  rw [integral_gaussian] at h
  exact (by positivity : (0 : ℝ) < π ^ (3 / 2 : ℝ)).ne' h

/-- Every pre-focusing velocity integral converges absolutely. -/
theorem integrable_velocity {t : ℝ} (ht : t < 1) (x : Vel) :
    Integrable (maxwellian t x) :=
  (integrable_comp_smul_iff volume (fun y => exp (-‖x + y‖ ^ 2)) (sub_pos.mpr ht).ne').mpr
    (integrable_gaussian.comp_add_left x)

/-- The density is spatially constant with the exact inverse cubic growth. -/
theorem density {t : ℝ} (ht : t < 1) (x : Vel) :
    rho (maxwellian t x) = π ^ (3 / 2 : ℝ) / (1 - t) ^ 3 := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun v : Vel => exp (-‖x + v‖ ^ 2))
    (1 - t) (hR := (sub_pos.mpr ht).le)
  rw [show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
    integral_add_left_eq_self (fun v : Vel => exp (-‖v‖ ^ 2)), integral_gaussian] at h
  exact h.trans (by ring)

/-- Everywhere in space the density diverges as t approaches one from below. -/
theorem density_atTop (x : Vel) :
    Tendsto (fun t => rho (maxwellian t x)) (𝓝[<] 1) atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp
    (tendsto_inv_nhdsGT_zero.comp tendsto_remaining_time)
  refine (h.const_mul_atTop (by positivity : 0 < π ^ (3 / 2 : ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, density (show t < 1 from ht), div_eq_mul_inv, inv_pow]

/-- Infinite total mass as a nonnegative extended integral, at every time. -/
theorem infinite_mass (t : ℝ) :
    (∫⁻ z : Phase, ENNReal.ofReal (maxwellian t z.1 z.2) ∂volume.prod volume) = ⊤ := by
  let F := fun z : Phase => ENNReal.ofReal (exp (-‖z.1‖ ^ 2))
  have hF : Measurable F := by unfold F; fun_prop
  rw [show (fun z : Phase => ENNReal.ofReal (maxwellian t z.1 z.2)) =
      fun z => F (z.1 + (1 - t) • z.2, z.2) by rfl,
    lintegral_flight_shear, lintegral_prod_symm _ hF.aemeasurable]
  have he : (∫⁻ v : Vel, ENNReal.ofReal (exp (-‖v‖ ^ 2))) =
      ENNReal.ofReal (π ^ (3 / 2 : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_gaussian
      (.of_forall fun _ => (exp_pos _).le), integral_gaussian]
  simp only [F, he, lintegral_const]
  rw [measure_univ_of_isAddLeftInvariant]
  exact ENNReal.mul_top (by positivity)

end Maxwellian
end Landau
