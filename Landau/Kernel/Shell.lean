module

public import Landau.Kernel.Localisation

/-!
# Localisation on a single velocity shell

The bound `shell_estimate` proves `eq:shell` of §2 for every positive
radius, including all dyadic shells. The minimum comes from two estimates
with the same radial integrable majorant after rescaling, once centred at
v and once at y/s.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau

open Kernel

/-- The relative velocities giving rise to a prescribed shell in the partner velocity. -/
def velocityShell (m : ℝ) (v : Vel) : Set Vel :=
  {u : Vel | bracket (v - u) ∈ Ico m (2 * m)}

/-- Measurability of a shell permits restricting the Coulomb integral. -/
theorem measurableSet_velocityShell (m : ℝ) (v : Vel) : MeasurableSet (velocityShell m v) :=
  (continuous_bracket.comp (continuous_const.sub continuous_id')).measurable measurableSet_Ico

private theorem shell_bound_of_radius {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (s : ℝ) (y v b : Vel)
    (h : ∀ u ∈ velocityShell m v, ∀ d, 0 < d → d ≤ ‖u‖ → d ≤ ‖b - u‖ →
      coulomb s y v u ≤ B m * a ^ 3 * wide a d) :
    IntegrableOn (coulomb s y v) (velocityShell m v) ∧
      shellPotential s m y v ≤ 16 * π * B m * a ^ 2 := by
  have hp := B_pos hm
  have hset := measurableSet_velocityShell m v
  have hi : Bound ((velocityShell m v).indicator (coulomb s y v))
      (B m * a ^ 3 * (2 * (8 * π / a))) := by
    refine (((wide_bound ha).pair b).mul (by positivity : 0 ≤ B m * a ^ 3)).mono
      (fun u => indicator_nonneg (fun u _ => coulomb_nonneg s y v u) u)
      ((coulomb_measurable s y v).indicator hset).aestronglyMeasurable ?_
    filter_upwards [volume.ae_ne (0 : Vel), volume.ae_ne b] with u hu hub
    by_cases hm' : u ∈ velocityShell m v
    · rw [indicator_of_mem hm', mul_add]
      exact le_pair (f := fun d => B m * a ^ 3 * wide a d)
        (fun d _ => mul_nonneg (by positivity) (wide_nonneg a d)) hu hub (h u hm')
    · rw [indicator_of_notMem hm']
      exact mul_nonneg (by positivity) (add_nonneg (wide_nonneg _ _) (wide_nonneg _ _))
  refine ⟨(integrable_indicator_iff hset).mp hi.integrable, ?_⟩
  change (∫ u in velocityShell m v, coulomb s y v u) ≤ _
  rw [← integral_indicator hset]
  exact hi.le.trans_eq (by field_simp; ring)

/-- Velocity localisation gives a bound independent of the remaining time. -/
theorem shell_velocity {m : ℝ} (hm : 0 < m) (s : ℝ) (y v : Vel) :
    IntegrableOn (coulomb s y v) (velocityShell m v) ∧
      shellPotential s m y v ≤ 16 * π * B m * (2 * m) ^ 2 := by
  have ha : 0 < 2 * m := by positivity
  apply shell_bound_of_radius hm ha s y v v
  intro u hu d hd hdu hdv
  have hdm := hdv.trans ((norm_le_bracket _).trans hu.2.le)
  have hB := (P_le_B (y - s • u) (v - u)).trans
    (B_strictAntiOn.antitoneOn hm (bracket_pos _) hu.1)
  calc
    _ ≤ d⁻¹ * B m := mul_le_mul (inv_anti₀ hd hdu) hB (P_pos _ _).le (by positivity)
    _ = B m * d * (1 / d ^ 2) := by field_simp
    _ ≤ B m * (2 * m) * (1 / d ^ 2) := by
      have := B_pos hm
      gcongr
    _ = B m * (2 * m) ^ 3 * wide (2 * m) d := by
      rw [← wide_low ha hd hdm]
      ring

/-- Spatial localisation gives the extra inverse-square factor on large shells. -/
theorem shell_spatial {s m : ℝ} (hs : 0 < s) (hm : 0 < m) (y v : Vel) :
    shellPotential s m y v ≤ 16 * π * B m * (1 / (s * D m)) ^ 2 := by
  let a := 1 / (s * D m)
  have hp := B_pos hm
  have ha : 0 < a := one_div_pos.mpr (mul_pos hs (D_pos hm))
  refine (shell_bound_of_radius hm ha s y v (s⁻¹ • y) ?_).2
  intro u hu d hd hdu hdy
  have hz : d ≤ a * ‖arg s y v u‖ := shell_arg_dist hs hm hu.1 hdy
  have hw := wide_high ha hd ha.le hz (x := d⁻¹) (by
    rw [inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hd.ne']
    exact hz.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖arg s y v u‖ - 1)]) ha.le))
  have hB := (P_le_B_mul_Phi (y - s • u) (v - u)).trans
    (mul_le_mul_of_nonneg_right (B_strictAntiOn.antitoneOn hm (bracket_pos _) hu.1)
      (Phi_pos _).le)
  calc
    _ ≤ d⁻¹ * (B m * Phi (arg s y v u)) := mul_le_mul (inv_anti₀ hd hdu)
      hB (P_pos _ _).le (by positivity)
    _ = B m * (d⁻¹ * Phi (arg s y v u)) := by ring
    _ ≤ B m * (a * a ^ 2 * wide a d) := mul_le_mul_of_nonneg_left hw hp.le
    _ = _ := by ring

/-- The two-radius shell estimate of §2 (`eq:shell`), valid for all m > 0. -/
theorem shell_estimate {s m : ℝ} (hs : 0 < s) (hm : 0 < m) (y v : Vel) :
    shellPotential s m y v ≤
      64 * π / L m ^ (3 / 4 : ℝ) * min 1 (1 / (s * m * D m) ^ 2) := by
  have hL := L_pos hm.le
  have hD := D_pos hm
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 64 * π / L m ^ (3 / 4 : ℝ))]
  refine le_min ((shell_velocity hm s y v).2.trans_eq ?_)
    ((shell_spatial hs hm y v).trans ?_)
  · rw [B]
    field_simp
    ring
  · rw [B]
    field_simp
    norm_num

end Landau
