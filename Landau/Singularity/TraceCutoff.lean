module

public import Landau.Singularity.RadialMeasure

/-!
# Bounded error at the velocity cutoff

Supplement to the logarithmic substitution in §4.3. Below the velocity
scale the two localising factors can be removed with a uniformly bounded
error. Above the scale a single inverse power of the scaled radius pays
for the tail. These are the estimates obtained by splitting the original
integral before any change of variables.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory

namespace Landau.Singularity

private theorem argument_at_scale {s : ℝ} (hs : 0 < s) (r : ℝ) :
    s * r * D (M s) = r / M s := by
  rw [eq_div_iff (M_pos s).ne']
  linear_combination r * M_spec hs

private theorem B_le_square {r : ℝ} (hr : 0 < r) : B (R r) ≤ 1 / r ^ 2 :=
  (Kernel.B_le_inv_sq (R_pos r)).trans
    (one_div_le_one_div_of_le (by positivity) (by rw [R_sq]; linarith))

private theorem incoming_high {s r : ℝ} (hs : 0 < s) (hr : M s < r) :
    r * incoming s r ≤ M s * r ^ (-2 : ℝ) := by
  have hm := M_pos s
  have hp := hm.trans hr
  have hd := D_strictMonoOn.monotoneOn hm.le (R_pos r).le (hr.le.trans (le_R r))
  have ha : r / M s ≤ s * r * D (R r) := by
    rw [← argument_at_scale hs r]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hb : phi (s * r * D (R r)) ≤ M s / r := by
    refine (tail_le 4 _).trans ?_
    rw [← inv_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact ha.trans (by nlinarith [sq_nonneg (s * r * D (R r) - 1)])
  refine le_trans (b := r * (1 / r ^ 2 * (M s / r))) ?_ ?_
  swap
  · rw [Real.rpow_neg hp.le, Real.rpow_ofNat]
    exact le_of_eq (by field_simp)
  · apply mul_le_mul_of_nonneg_left _ hp.le
    refine (mul_le_of_le_one_right (mul_pos (B_pos (R_pos r)) (phi_pos _)).le
      (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R _)))).trans ?_
    exact mul_le_mul (B_le_square hp) hb (phi_pos _).le (by positivity)

/-- The part of the radial trace above the critical velocity is bounded
independently of the remaining time. -/
theorem trace_cutoff_high {s : ℝ} (hs : 0 < s) :
    (∫ r in Ioi (M s), r * incoming s r) ∈ Icc (0 : ℝ) 1 := by
  have hm := M_pos s
  have hi := (integrableOn_incoming hs).mono_set (Ioi_subset_Ioi hm.le)
  have hj := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm).const_mul (M s)
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun r hr =>
    (mul_pos (hm.trans hr) (incoming_pos s r)).le), ?_⟩
  refine (setIntegral_mono_on hi hj measurableSet_Ioi (fun _ hr => incoming_high hs hr)).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  exact le_of_eq (by field_simp)

private theorem phi_error (u : ℝ) : 1 - phi u ≤ 5 * u ^ 2 := by
  have h : 1 - u ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u ^ 2)]
  have he := one_add_mul_le_pow
    (by linarith [show 0 < (1 + u ^ 2)⁻¹ by positivity] : -2 ≤ (1 + u ^ 2)⁻¹ - 1) 5
  rw [add_sub_cancel] at he
  norm_num at he
  norm_num [phi, tail]
  linarith

private theorem exp_error (u : ℝ) : 1 - exp (1 - R u) ≤ u ^ 2 := by
  have h : R u ≤ R u ^ 2 := by nlinarith [one_le_R u]
  linarith [R_sq u, add_one_le_exp (1 - R u)]

private theorem D_low {r m : ℝ} (hm : 1 ≤ m) (hr : r ∈ Ioc 0 m) :
    D (R r) ≤ 4 * D m := by
  have hp := zero_lt_one.trans_le hm
  have h : R r ≤ 2 * m := by
    nlinarith [hr.1, hr.2, R_sq r]
  have hl := (L_strictMonoOn.monotoneOn (R_pos r).le (by positivity : 0 ≤ 2 * m) h).trans
    (L_mul_upper hp.le (by norm_num))
  have he := Real.rpow_le_rpow (L_pos (R_pos r).le).le hl (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (L_pos hp.le).le] at he
  have hc : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hf := he.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (L_pos hp.le).le _))
  exact (mul_le_mul h hf (Real.rpow_nonneg (L_pos (R_pos r).le).le _) (by positivity)).trans_eq
    (by unfold D; ring)

/-- At low velocities the product of the two localisations differs from
one by at most a constant times the square of the rescaled radius. -/
theorem localisation_error {s r : ℝ} (hs : 0 < s) (hm : 1 ≤ M s) (hr : r ∈ Ioc 0 (M s)) :
    1 - phi (s * r * D (R r)) * exp (1 - R (s * r)) ≤ 81 * (r / M s) ^ 2 := by
  have hp := mul_pos hs hr.1
  have hx : s * r ≤ r / M s := by
    rw [← argument_at_scale hs]
    exact le_mul_of_one_le_right hp.le (one_le_D hm)
  have ha : s * r * D (R r) ≤ 4 * (r / M s) := by
    rw [← argument_at_scale hs, mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (D_low hm hr) hp.le
  have he := exp_error (s * r)
  have hb := mul_le_of_le_one_left
    (sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R (s * r)))))
    (phi_le_one (s * r * D (R r)))
  linarith [phi_error (s * r * D (R r)), pow_le_pow_left₀ hp.le hx 2,
    pow_le_pow_left₀ (mul_pos hp (D_pos (R_pos r))).le ha 2]

private theorem incoming_low {s r : ℝ} (hs : 0 < s) (hm : 1 ≤ M s) (hr : r ∈ Ioc 0 (M s)) :
    r * B (R r) - r * incoming s r ≤ 81 / M s := by
  have h := hr.1
  have hm' := M_pos s
  calc
    _ = r * B (R r) *
        (1 - phi (s * r * D (R r)) * exp (1 - R (s * r))) := by unfold incoming; ring
    _ ≤ r * B (R r) * (81 * (r / M s) ^ 2) :=
      mul_le_mul_of_nonneg_left (localisation_error hs hm hr) (mul_pos h (B_pos (R_pos r))).le
    _ ≤ r * (1 / r ^ 2) * (81 * (r / M s) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B_le_square h) h.le) (by positivity)
    _ ≤ 81 / M s := by field_simp; linarith [hr.2]

/-- Removing both localisations below the velocity scale has bounded cost. -/
theorem trace_cutoff_low {s : ℝ} (hs : 0 < s) (hm : 1 ≤ M s) :
    (∫ r in Ioc 0 (M s), r * B (R r)) - (∫ r in Ioc 0 (M s), r * incoming s r) ∈
      Icc (0 : ℝ) 81 := by
  have hp := M_pos s
  have hc := continuous_id.mul (B_continuousOn.comp_continuous continuous_R fun r => R_pos r)
  have hi : IntegrableOn (fun r => r * B (R r)) (Ioc 0 (M s)) :=
    (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun r => r * incoming s r) (Ioc 0 (M s)) :=
    (integrableOn_incoming hs).mono_set Ioc_subset_Ioi_self
  have hk : IntegrableOn (fun _ : ℝ => 81 / M s) (Ioc 0 (M s)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [← integral_sub hi hj]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun r hr =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (incoming_le_B s r) hr.1.le)), ?_⟩
  refine (setIntegral_mono_on (hi.sub hj) hk measurableSet_Ioc
    (fun _ hr => incoming_low hs hm hr)).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hp.le, sub_zero]
  exact le_of_eq (by field_simp)

/-- The sharp velocity truncation in §4.3 changes the radial integral by
a bounded amount, with an explicit numerical bound. -/
theorem trace_cutoff_error {s : ℝ} (hs : 0 < s) (hm : 1 ≤ M s) :
    |radialTrace s - ∫ r in Ioc 0 (M s), r * B (R r)| ≤ 81 := by
  have hp := M_pos s
  have hi := integrableOn_incoming hs
  have h := trace_cutoff_high hs
  have h' := trace_cutoff_low hs hm
  rw [radialTrace, ← Ioc_union_Ioi_eq_Ioi hp.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hp.le))]
  exact abs_le.mpr ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

end Landau.Singularity
