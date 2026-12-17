module

public import Landau.Kernel.Localisation
public import Landau.Data.Radial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A potential bound for the square root of the datum

The post-theorem streaming estimate in §4.4 can be obtained numerically
using the maximum principle on a square. The corresponding convolution
has input √P. Three radial majorants at scale s⁻¹ᐟ² suffice to control
this larger profile.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Real
namespace Landau.Numeric

/-- The profile times one power of the reciprocal width is bounded by
the square root of the profile. -/
theorem root_mul_D_le_one (y v : Vel) :
    √(P y v) * D (bracket v) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.sq_sqrt (P_pos y v).le, one_pow]
  exact P_mul_D_sq_le_one y v

/-- The same cancellation absorbs an extra power of the spatial argument. -/
theorem root_mul_arg_le_one (y v : Vel) :
    √(P y v) * D (bracket v) * ‖D (bracket v) • y‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, mul_pow, Real.sq_sqrt (P_pos y v).le, one_pow]
  let z := D (bracket v) • y
  have hz : Phi z * ‖z‖ ^ 2 ≤ 1 := by
    rw [Phi, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide))
  calc
    _ ≤ B (bracket v) * Phi z * D (bracket v) ^ 2 * ‖z‖ ^ 2 := by
      gcongr
      exact P_le_B_mul_Phi _ _
    _ = B (bracket v) * D (bracket v) ^ 2 * (Phi z * ‖z‖ ^ 2) := by ring
    _ ≤ 1 := (mul_le_of_le_one_left (mul_nonneg (Phi_pos _).le (sq_nonneg _))
      (B_mul_D_sq_le_one (bracket_pos v))).trans hz

open Kernel

private theorem root_pointwise {s m d : ℝ} (hs : 0 < s) (hm : m ^ 2 * s = 1)
    {y v u : Vel} (hd : 0 < d)
    (hu : d ≤ ‖u‖) (hv : d ≤ ‖v - u‖) (hy : d ≤ ‖s⁻¹ • y - u‖) :
    ‖u‖⁻¹ * √(P (y - s • u) (v - u)) ≤ m ^ 2 * wide m d := by
  let p := √(P (y - s • u) (v - u))
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hD := hv.trans ((norm_le_bracket _).trans (le_D (bracket_pos _).le))
  have h : p * d * max d m ^ 2 ≤ m ^ 2 := by
    rcases le_total d m with h | h
    · rw [max_eq_right h]
      exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_left hD hp).trans
        (root_mul_D_le_one _ _))
    · rw [max_eq_left h]
      have hz : s * d ^ 2 ≤ ‖arg s y v u‖ := by
        rw [norm_arg hs, show s * d ^ 2 = d * (s * d) by ring]
        exact mul_le_mul hD (mul_le_mul_of_nonneg_left hy hs.le) (by positivity)
          (D_pos (bracket_pos _)).le
      apply le_of_mul_le_mul_right _ hs
      rw [hm, mul_assoc, mul_comm (d ^ 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hD hp) hz (by positivity)
        (by have := D_pos (bracket_pos (v-u)); positivity)).trans (root_mul_arg_le_one _ _)
  refine (mul_le_mul_of_nonneg_right (inv_anti₀ hd hu) hp).trans ?_
  have hx := hd.trans_le (le_max_left d m)
  unfold wide
  field_simp
  linarith only [h]

/-- A common distance to all three centres can be used in a pointwise
majorant, at the price of three translates in the integral. -/
private theorem le_three {f : ℝ → ℝ} {a b c x : ℝ}
    (hn : ∀ r, 0 ≤ f r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ d, 0 < d → d ≤ a → d ≤ b → d ≤ c → x ≤ f d) :
    x ≤ f a + f b + f c := by
  rcases le_total (min a b) c with hab | hca
  · refine le_add_of_le_of_nonneg ?_ (hn _)
    rcases le_total a b with hab' | hba
    · rw [min_eq_left hab'] at hab
      exact le_add_of_le_of_nonneg (h _ ha le_rfl hab' hab) (hn _)
    · rw [min_eq_right hba] at hab
      exact le_add_of_nonneg_of_le (hn _) (h _ hb hba le_rfl hab)
  · exact le_add_of_nonneg_of_le (add_nonneg (hn _) (hn _))
      (h _ hc (hca.trans (min_le_left _ _)) (hca.trans (min_le_right _ _)) le_rfl)

/-- Uniform, time-integrable Coulomb potential of √P. -/
theorem root_potential {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Kernel.Bound (fun u => ‖u‖⁻¹ * √(P (y - s • u) (v - u)))
      (100 * s ^ (-(1 / 2 : ℝ))) := by
  let m := (√s)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hms : m ^ 2 * s = 1 := by
    unfold m
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have h := (wide_bound hm).mul (sq_nonneg m)
  refine (((h.add (h.shift v)).add (h.shift (s⁻¹ • y))).trans ?_).mono
    (fun _ => by positivity) ?_ ?_
  · rw [Real.rpow_neg hs.le, ← sqrt_eq_rpow]
    calc
      _ = 24 * π * m := by field_simp; ring
      _ ≤ 100 * m := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hm.le
  · have hP := continuous_P.comp
      (show Continuous (fun u : Vel => (y - s • u, v - u)) by fun_prop)
    exact ((show Measurable (fun u : Vel => ‖u‖⁻¹) by fun_prop).mul
      hP.sqrt.measurable).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0 : Vel), volume.ae_ne v,
      volume.ae_ne (s⁻¹ • y)] with u hu hv hy
    exact le_three (f := fun r => m ^ 2 * wide m r)
      (fun r => mul_nonneg (sq_nonneg _) (wide_nonneg _ _)) (norm_pos_iff.mpr hu)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hv.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm))
      (fun _ hd hdu hdv hdy => root_pointwise hs hms hd hdu hdv hdy)

end Landau.Numeric
