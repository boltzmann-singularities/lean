module

public import Landau.Numeric.Radial
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Radial tails of the incoming profile

The one-dimensional integrals following (1.2) (`eq:data`). The
logarithmic test gives the exact threshold for integrability on (2, ∞).
The free trace is stated as an extended integral so its divergence is
visible in the value of the integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace Landau.Numeric

private theorem log_log_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => log (L x)) (1 / ((exp 1 + r) * L r)) r := by
  have hl : HasDerivAt L (1 / (exp 1 + r)) r :=
    ((hasDerivAt_id' r).const_add (exp 1)).log (by positivity)
  simpa only [div_mul_eq_div_div] using hl.log (L_pos hr.le).ne'

private theorem radial_log_le {r p : ℝ} (hr : 2 < r) :
    1 / (r * L r ^ p) ≤ 5 / 2 * logDensity (p - 1) r := by
  have hr' : 0 < r := by linarith
  have hl := Real.rpow_pos_of_pos (L_pos hr'.le) p
  rw [logDensity, sub_add_cancel, Real.rpow_neg (L_pos hr'.le).le]
  field_simp
  linarith only [hr, exp_one_lt_three]

/-- The sharp logarithmic test on the radial half-line from (1.2). -/
theorem integrableOn_radial_log_iff (p : ℝ) :
    IntegrableOn (fun r => 1 / (r * L r ^ p)) (Ioi 2) ↔ 1 < p := by
  constructor
  · intro hi
    by_contra! hp
    have hd : ∀ᶠ r in atTop,
        HasDerivAt (fun x => log (L x)) (1 / ((exp 1 + r) * L r)) r :=
      (eventually_gt_atTop 0).mono fun _ hr => log_log_deriv hr
    refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter atTop
      (Ioi_mem_atTop 2) (hd.mono fun _ h => h.differentiableAt)
      (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_L)) ?_ hi
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hd, eventually_gt_atTop 0] with r hdr hr
    have hl := L_pos hr.le
    have hlp := Real.rpow_pos_of_pos hl p
    rw [hdr.deriv, one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul
      (le_add_of_nonneg_left (exp_pos _).le) ?_ hlp.le (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_L hr.le) hp).trans_eq (Real.rpow_one _)
  · intro hp
    have hi := (integrableOn_logDensity (sub_pos.mpr hp)).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
    refine (hi.const_mul (5 / 2)).mono' ?_ ?_
    · unfold L
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := lt_trans (by norm_num) hr
    have := L_pos hr'.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact radial_log_le hr

/-- The same criterion for nonnegative extended integrals. -/
theorem lintegral_radial_log_lt_top_iff (p : ℝ) :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (1 / (r * L r ^ p))) < ⊤ ↔ 1 < p := by
  rw [lt_top_iff_ne_top, ← integrableOn_radial_log_iff]
  refine lintegral_ofReal_ne_top_iff_integrable ?_ ?_
  · unfold L
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := lt_trans (by norm_num) hr
  have := L_pos hr'.le
  change 0 ≤ 1 / (r * L r ^ p)
  positivity

/-- Energy after the radial Jacobian and the spatial volume factor. -/
theorem radial_energy_eq {r : ℝ} (hr : 0 < r) :
    r ^ 4 * B r * D r ^ (-3 : ℤ) = 1 / (r * L r ^ (3 / 2 : ℝ)) := by
  rw [show r ^ 4 * B r * D r ^ (-3 : ℤ) =
      r ^ 2 * (r ^ 2 * B r * D r ^ (-3 : ℤ)) by ring, energy_weight_eq hr]
  have := Real.rpow_pos_of_pos (L_pos hr.le) (3 / 2)
  field_simp

/-- The radial Coulomb integrand at the free focus. -/
theorem radial_coulomb_eq {r : ℝ} (hr : 0 < r) :
    r * B r = 1 / (r * L r ^ (3 / 4 : ℝ)) := by
  have := Real.rpow_pos_of_pos (L_pos hr.le) (3 / 4)
  rw [B]
  field_simp

/-- The radial squared-derivative integrand. -/
theorem radial_sobolev_eq {r : ℝ} (hr : 0 < r) :
    r ^ 2 * B r ^ 2 * D r = 1 / (r * L r ^ (5 / 4 : ℝ)) := by
  rw [mul_assoc, sobolev_weight_eq hr]
  have := Real.rpow_pos_of_pos (L_pos hr.le) (5 / 4)
  field_simp

/-- Convergence of the radial energy integral following (1.2). -/
theorem integrableOn_energy_tail :
    IntegrableOn (fun r => r ^ 4 * B r * D r ^ (-3 : ℤ)) (Ioi 2) := by
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
    ((integrableOn_radial_log_iff (3 / 2)).mpr (by norm_num))
  exact fun _ hr => radial_energy_eq (lt_trans (by norm_num) hr)

/-- Convergence of the radial H² integral following (1.2). -/
theorem integrableOn_sobolev_tail :
    IntegrableOn (fun r => r ^ 2 * B r ^ 2 * D r) (Ioi 2) := by
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
    ((integrableOn_radial_log_iff (5 / 4)).mpr (by norm_num))
  exact fun _ hr => radial_sobolev_eq (lt_trans (by norm_num) hr)

/-- The radial trace integrand is not integrable at infinity. -/
theorem not_integrableOn_coulomb_tail :
    ¬ IntegrableOn (fun r => r * B r) (Ioi 2) := by
  intro hi
  have h := (integrableOn_radial_log_iff (3 / 4)).mp
    ((integrableOn_congr_fun ?_ measurableSet_Ioi).mp hi)
  · norm_num at h
  exact fun _ hr => radial_coulomb_eq (lt_trans (by norm_num) hr)

/-- Exact logarithmic form of the energy integral. -/
theorem lintegral_energy_tail_eq :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r ^ 4 * B r * D r ^ (-3 : ℤ))) =
      ∫⁻ r in Ioi 2, ENNReal.ofReal (1 / (r * L r ^ (3 / 2 : ℝ))) :=
  setLIntegral_congr_fun measurableSet_Ioi fun _ hr =>
    congrArg ENNReal.ofReal (radial_energy_eq (lt_trans (by norm_num) hr))

/-- Finiteness of the nonnegative radial energy integral. -/
theorem lintegral_energy_tail_lt_top :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r ^ 4 * B r * D r ^ (-3 : ℤ))) < ⊤ := by
  rw [lintegral_energy_tail_eq, lintegral_radial_log_lt_top_iff]
  norm_num

/-- Exact logarithmic form of the squared-derivative integral. -/
theorem lintegral_sobolev_tail_eq :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r ^ 2 * B r ^ 2 * D r)) =
      ∫⁻ r in Ioi 2, ENNReal.ofReal (1 / (r * L r ^ (5 / 4 : ℝ))) :=
  setLIntegral_congr_fun measurableSet_Ioi fun _ hr =>
    congrArg ENNReal.ofReal (radial_sobolev_eq (lt_trans (by norm_num) hr))

/-- Finiteness of the nonnegative radial H² integral. -/
theorem lintegral_sobolev_tail_lt_top :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r ^ 2 * B r ^ 2 * D r)) < ⊤ := by
  rw [lintegral_sobolev_tail_eq, lintegral_radial_log_lt_top_iff]
  norm_num

/-- Exact logarithmic form of the free Coulomb integral. -/
theorem lintegral_coulomb_tail_eq :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r * B r)) =
      ∫⁻ r in Ioi 2, ENNReal.ofReal (1 / (r * L r ^ (3 / 4 : ℝ))) :=
  setLIntegral_congr_fun measurableSet_Ioi fun _ hr =>
    congrArg ENNReal.ofReal (radial_coulomb_eq (lt_trans (by norm_num) hr))

/-- Divergence of the nonnegative radial free trace integral. -/
theorem lintegral_coulomb_tail_eq_top :
    (∫⁻ r in Ioi 2, ENNReal.ofReal (r * B r)) = ⊤ := by
  rw [lintegral_coulomb_tail_eq, ← not_lt_top_iff, lintegral_radial_log_lt_top_iff]
  norm_num

end Landau.Numeric
