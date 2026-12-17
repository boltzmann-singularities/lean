module

public import Landau.Kernel.Radial
public import Landau.Kernel.Sizes

/-!
# Two centres of localisation

For `eq:shell` and `eq:Hj`, the two centres in the collision variable
are v and y/s. At velocities r at least M the distance from the second
centre times r is bounded by M² times the argument of Φ. This saves the
entire third-order weight at large velocities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace Landau

/-- Nonnegativity of the scalar comparison kernel, including the diagonal. -/
theorem coulomb_nonneg (s : ℝ) (y v u : Vel) : 0 ≤ coulomb s y v u :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (P_pos _ _).le

/-- Measurability of the scalar kernel even at its singular point. -/
theorem coulomb_measurable (s : ℝ) (y v : Vel) : Measurable (coulomb s y v) := by
  have h := continuous_P.comp (show Continuous (fun u : Vel => (y - s • u, v - u)) by fun_prop)
  simp only [Function.comp_def] at h
  have hn : Measurable (fun u : Vel => ‖u‖⁻¹) := by fun_prop
  unfold coulomb
  exact hn.mul h.measurable

/-- Dropping only the exponential leaves both algebraic localisations. -/
theorem P_le_B_mul_Phi (y v : Vel) :
    P y v ≤ B (bracket v) * Phi (D (bracket v) • y) :=
  mul_le_of_le_one_right (mul_pos (B_pos (bracket_pos v)) (Phi_pos _)).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket y)))

/-- The weight ζ is bounded by the inverse width. -/
theorem zeta_le_D (y v : Vel) : zeta y v ≤ D (bracket v) :=
  div_le_self (D_pos (bracket_pos v)).le (one_le_bracket _)

/-- At spatial distance at least s, the local derivative cost is at most two. -/
theorem lam_le_two_of_le_norm {s : ℝ} {y : Vel} (hy : s ≤ ‖y‖) (v : Vel) :
    lam s y v ≤ 2 := by
  have hD := D_pos (bracket_pos v)
  have h := norm_le_bracket (D (bracket v) • y)
  rw [norm_smul, Real.norm_of_nonneg hD.le] at h
  have h' : s * zeta y v ≤ 1 := by
    rw [zeta, ← mul_div_assoc, div_le_one (bracket_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_left hy hD.le).trans h
  unfold lam
  linarith

namespace Kernel

/-- The algebraic localisation argument in the convolution. -/
def arg (s : ℝ) (y v u : Vel) : Vel := D (bracket (v - u)) • (y - s • u)

/-- The spatial factor is centred at y/s in the collision variable. -/
theorem norm_arg {s : ℝ} (hs : 0 < s) (y v u : Vel) :
    ‖arg s y v u‖ = D (bracket (v - u)) * (s * ‖s⁻¹ • y - u‖) := by
  have hy : y - s • u = s • (s⁻¹ • y - u) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne']
  rw [arg, hy, norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (D_pos (bracket_pos _)).le]

/-- Above the focusing scale the argument controls the distance times the velocity. -/
theorem high_arg {s : ℝ} (hs : 0 < s) {y v u : Vel}
    (hr : M s ≤ bracket (v - u)) {d : ℝ} (hd : d ≤ ‖s⁻¹ • y - u‖) :
    bracket (v - u) * d ≤ M s ^ 2 * ‖arg s y v u‖ := by
  have hm := M_pos s
  have hp := bracket_pos (v - u)
  have hl := Real.rpow_le_rpow (L_pos hm.le).le
    (L_strictMonoOn.monotoneOn hm.le hp.le hr) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have e : M s ^ 2 * (s * L (M s) ^ (1 / 4 : ℝ)) = 1 := by
    convert M_spec hs using 1
    unfold D
    ring
  rw [norm_arg hs, D]
  calc
    _ ≤ bracket (v - u) * ‖s⁻¹ • y - u‖ := mul_le_mul_of_nonneg_left hd hp.le
    _ = M s ^ 2 * (bracket (v - u) * L (M s) ^ (1 / 4 : ℝ) * (s * ‖s⁻¹ • y - u‖)) := by
      linear_combination -bracket (v - u) * ‖s⁻¹ • y - u‖ * e
    _ ≤ _ := by gcongr

/-- In particular the second centre has width at most M. -/
theorem high_arg_dist {s : ℝ} (hs : 0 < s) {y v u : Vel}
    (hr : M s ≤ bracket (v - u)) {d : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ ‖s⁻¹ • y - u‖) :
    d ≤ M s * ‖arg s y v u‖ := by
  apply (mul_le_mul_iff_right₀ (M_pos s)).mp
  rw [← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right hr hd₀).trans (high_arg hs hr hd)

/-- On a shell starting at m the second centre has width at most 1/(sD(m)). -/
theorem shell_arg_dist {s m : ℝ} (hs : 0 < s) (hm : 0 < m) {y v u : Vel}
    (hr : m ≤ bracket (v - u)) {d : ℝ} (hd : d ≤ ‖s⁻¹ • y - u‖) :
    d ≤ 1 / (s * D m) * ‖arg s y v u‖ := by
  have hD := D_pos hm
  rw [one_div, le_inv_mul_iff₀ (by positivity), norm_arg hs]
  calc
    _ ≤ s * D m * ‖s⁻¹ • y - u‖ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = D m * (s * ‖s⁻¹ • y - u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (D_strictMonoOn.monotoneOn hm.le (bracket_pos _).le hr) (by positivity)

/-- The algebraic profile absorbs the two powers in the tail of `wide`.
The other factor is controlled by the hypothesis on x. -/
theorem wide_high {m d x c : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hc : 0 ≤ c) {z : Vel} (hz : d ≤ m * ‖z‖)
    (he : x * d ^ 2 ≤ c * (1 + ‖z‖ ^ 2)) :
    x * Phi z ≤ c * m ^ 2 * wide m d := by
  have h₁ : 1 ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have hmax : max d m ≤ m * (1 + ‖z‖ ^ 2) :=
    max_le (hz.trans (mul_le_mul_of_nonneg_left h₂ hm.le)) (le_mul_of_one_le_right hm.le h₁)
  have hpos : 0 < max d m := lt_max_of_lt_right hm
  rw [Phi, wide, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  calc
    _ ≤ c * (1 + ‖z‖ ^ 2) * (m * (1 + ‖z‖ ^ 2)) ^ 2 :=
      mul_le_mul he (pow_le_pow_left₀ hpos.le hmax 2) (sq_nonneg _) (by positivity)
    _ = c * m ^ 2 * (1 + ‖z‖ ^ 2) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by positivity)

/-- Below m the majorant `wide` reduces to the inverse square of distance. -/
theorem wide_low {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (h : d ≤ m) :
    m ^ 2 * wide m d = 1 / d ^ 2 := by
  rw [wide, max_eq_right h]
  field_simp

end Kernel
end Landau
