module

public import Landau.Kernel.Weighted

/-!
# The critical Coulomb potential

For `eq:kernel` of §2 we first estimate ℐ without the local weight.
`potential_le_quarter` is the sharp temporal logarithmic bound, while
`potential_mul_bracket_le` gives the additional velocity decay.
We split at the actual scale M and integrate the continuous envelopes of
`Landau.Kernel.Radial`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau

namespace Kernel

/-- On the low-velocity ball only the critical logarithmic tail remains. -/
theorem low_zero {s : ℝ} {y v u : Vel} (hr : bracket (v - u) ≤ M s)
    {d : ℝ} (hd : 0 < d) (hdu : d ≤ ‖u‖) (hdv : d ≤ ‖v - u‖) :
    coulomb s y v u ≤ (Real.exp 1 + 1) * critical (M s) d := by
  have hp := bracket_pos (v - u)
  have hb := one_le_bracket (v - u)
  have hdr := hdv.trans (norm_le_bracket _)
  have hL := L_pos hp.le
  have hl := L_pos hd.le
  have h₁ := Real.rpow_le_rpow hl.le (L_strictMonoOn.monotoneOn hd.le hp.le hdr)
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h₂ : Real.exp 1 + d ≤ (Real.exp 1 + 1) * bracket (v - u) := by
    linarith [le_mul_of_one_le_right (Real.exp_pos 1).le hb]
  refine (mul_le_mul (inv_anti₀ hd hdu) (P_le_B (y - s • u) (v - u))
    (P_pos _ _).le (by positivity)).trans ?_
  rw [critical, indicator_of_mem (show d ∈ Iic (M s) from hdr.trans hr), B, logDensity]
  field_simp
  have h := mul_le_mul (mul_le_mul h₂ hdr hd.le (by positivity)) h₁
    (by positivity) (by positivity)
  linarith

/-- H₀* is bounded above by the fourth root of the logarithm. -/
theorem Hstar_zero_le (s : ℝ) : Hstar 0 s ≤ L (M s) ^ (1 / 4 : ℝ) := by
  have h := one_le_L (M_pos s).le
  rw [Hstar, pow_zero]
  exact (div_le_self zero_le_one (Real.one_le_rpow h (by norm_num))).trans
    (Real.one_le_rpow h (by norm_num))

/-- Constant in the unweighted logarithmic potential estimate. -/
def logConstant : ℝ := 32 * π * (Real.exp 1 + 1) + 16 * π

/-- Positivity of the numerical logarithmic constant. -/
theorem logConstant_pos : 0 < logConstant := by unfold logConstant; positivity

/-- The undifferentiated Coulomb potential is controlled at scale M. -/
theorem potential_bound {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Bound (coulomb s y v) (logConstant * L (M s) ^ (1 / 4 : ℝ)) := by
  have hm := M_pos s
  have hp := Hstar_pos 0 s
  have h₁ := ((critical_bound hm).pair v).mul (by positivity : 0 ≤ Real.exp 1 + 1)
  have h₂ := ((wide_bound hm).pair (s⁻¹ • y)).mul (by positivity : 0 ≤ M s * Hstar 0 s)
  refine ((h₁.add h₂).trans ?_).mono (coulomb_nonneg _ _ _)
    (coulomb_measurable s y v).aestronglyMeasurable ?_
  · have he : M s * Hstar 0 s * (2 * (8 * π / M s)) = 16 * π * Hstar 0 s := by
      field_simp
      ring
    rw [he, logConstant, add_mul _ (16 * π)]
    exact add_le_add (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (Hstar_zero_le s) (by positivity))
  · filter_upwards [volume.ae_ne (0 : Vel), volume.ae_ne v,
      volume.ae_ne (s⁻¹ • y)] with u hu huv huy
    rcases le_total (bracket (v - u)) (M s) with hr | hr
    · refine le_add_of_le_of_nonneg ?_ (h₂.nonneg u)
      rw [mul_add]
      exact le_pair (f := fun d => (Real.exp 1 + 1) * critical (M s) d)
        (fun d hd => mul_nonneg (by positivity) (critical_nonneg _ hd)) hu huv
        (fun _ hd hdu hdv => low_zero hr hd hdu hdv)
    · refine le_add_of_nonneg_of_le (h₁.nonneg u) ?_
      rw [mul_add]
      refine le_pair (f := fun d => M s * Hstar 0 s * wide (M s) d)
        (fun d _ => mul_nonneg (by positivity) (wide_nonneg _ _)) hu huy ?_
      intro d hd hdu hdy
      simpa only [pow_zero, mul_one] using
        high_weighted hs hr hd hdu hdy (by decide : (0 : ℕ) ≤ 3)

end Kernel

/-- The scalar potential exists absolutely at every positive remaining time. -/
theorem coulomb_integrable {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Integrable (coulomb s y v) :=
  (Kernel.potential_bound hs y v).integrable

/-- Integrability for all incoming localisation factors through order three. -/
theorem coulomb_D_integrable {s : ℝ} (hs : 0 < s) (y v : Vel) {j : ℕ} (hj : j ≤ 3) :
    Integrable (fun u => coulomb s y v u * D (bracket (v - u)) ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simpa only [pow_zero, mul_one] using coulomb_integrable hs y v
  · exact (Kernel.weighted_bound hs y v ⟨hj', hj⟩).integrable

/-- The comparison potential is nonnegative. -/
theorem potential_nonneg (s : ℝ) (y v : Vel) : 0 ≤ potential s y v :=
  integral_nonneg (coulomb_nonneg _ _ _)

/-- Undifferentiated Coulomb bound with logarithmic exponent one quarter. -/
theorem potential_le_quarter {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    potential s y v ≤ 2 * Kernel.logConstant * Lambda s ^ (1 / 4 : ℝ) := by
  exact (Kernel.potential_bound hs.1 y v).le.trans
    ((mul_le_mul_of_nonneg_left (Kernel.L_M_quarter_le hs) Kernel.logConstant_pos.le).trans_eq
      (by ring))

namespace Kernel

/-- Upper bound for the high-velocity part of the mass with the spatial centre. -/
theorem high_mass {s : ℝ} (hs : 0 < s) {y v u : Vel} (hr : M s ≤ bracket (v - u))
    {d : ℝ} (hd : 0 < d) (hdy : d ≤ ‖s⁻¹ • y - u‖) :
    P (y - s • u) (v - u) ≤ M s ^ 2 * wide (M s) d := by
  have hm := M_pos s
  have hz := high_arg_dist hs hr hd.le hdy
  have hb := (B_le_inv_sq (bracket_pos (v - u))).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm.le hr 2))
  have hx : 1 / M s ^ 2 * d ^ 2 ≤ 1 * (1 + ‖arg s y v u‖ ^ 2) := by
    have h := pow_le_pow_left₀ hd.le hz 2
    rw [mul_pow] at h
    rw [one_div, inv_mul_le_iff₀ (by positivity), one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  refine (P_le_B_mul_Phi _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (Phi_pos _).le).trans
    ((wide_high hm hd zero_le_one hz hx).trans_eq (by rw [one_mul]))

/-- The unweighted density of free transport is at most 16π M. -/
theorem density_bound {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Bound (fun u => P (y - s • u) (v - u)) (16 * π * M s) := by
  have hm := M_pos s
  have h₁ := ((wide_bound hm).shift v).mul (sq_nonneg (M s))
  have h₂ := ((wide_bound hm).shift (s⁻¹ • y)).mul (sq_nonneg (M s))
  have hc := continuous_P.comp (show Continuous (fun u : Vel => (y - s • u, v - u)) by fun_prop)
  simp only [Function.comp_def] at hc
  refine ((h₁.add h₂).trans (le_of_eq ?_)).mono
    (fun _ => (P_pos _ _).le) hc.aestronglyMeasurable ?_
  · field_simp
    ring
  · filter_upwards [volume.ae_ne v, volume.ae_ne (s⁻¹ • y)] with u huv huy
    rcases le_total (bracket (v - u)) (M s) with hr | hr
    · have hd := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
      have hw := norm_le_bracket (v - u)
      refine le_add_of_le_of_nonneg ?_ (h₂.nonneg u)
      rw [wide_low hm hd (hw.trans hr)]
      exact (P_le_B _ _).trans ((B_le_inv_sq (bracket_pos _)).trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le hw 2)))
    · exact le_add_of_nonneg_of_le (h₁.nonneg u)
        (high_mass hs hr (norm_pos_iff.mpr (sub_ne_zero.mpr huy.symm)) le_rfl)

/-- One bracket can be paid for by the ordinary density and the first localisation weight. -/
theorem bracket_mul_coulomb_le (s : ℝ) (y v u : Vel) :
    bracket v * coulomb s y v u ≤
      P (y - s • u) (v - u) + 2 * (coulomb s y v u * D (bracket (v - u)) ^ 1) := by
  have h₁ : bracket v ≤ ‖u‖ + 2 * D (bracket (v - u)) := by
    have h := norm_add_le (v - u) u
    rw [sub_add_cancel] at h
    linarith [bracket_le_one_add_norm v, norm_le_bracket (v - u), one_le_bracket (v - u),
      le_D (bracket_pos (v - u)).le]
  have h₂ : ‖u‖ * coulomb s y v u ≤ P (y - s • u) (v - u) := by
    rw [coulomb, ← mul_assoc]
    by_cases hu : u = 0
    · simpa only [hu, norm_zero, zero_mul] using (P_pos (y - s • u) (v - u)).le
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]
  rw [pow_one]
  linarith [mul_le_mul_of_nonneg_right h₁ (coulomb_nonneg s y v u)]

end Kernel

/-- Velocity gain in the unweighted comparison estimate. -/
theorem potential_mul_bracket_le {s : ℝ} (hs : 0 < s) (y v : Vel) :
    bracket v * potential s y v ≤ 80 * π * M s := by
  have h₁ := Kernel.density_bound hs y v
  have h₂ := (Kernel.weighted_bound hs y v (by decide : (1 : ℕ) ∈ Icc 1 3)).mul
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [potential, ← integral_const_mul]
  refine (integral_mono ((coulomb_integrable hs y v).const_mul (bracket v))
    (h₁.add h₂).integrable (Kernel.bracket_mul_coulomb_le s y v)).trans
    ((h₁.add h₂).le.trans ?_)
  linarith [mul_le_mul_of_nonneg_left (Hstar_one_le_M s) Real.pi_pos.le]

end Landau
