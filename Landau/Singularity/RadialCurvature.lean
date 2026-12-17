module

public import Landau.Singularity.TraceSubstitution
public import Landau.Kernel.Sizes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rescaled radial integral for the curvature of the trace

Section 4.5, `eq:k`. Substitution of `r = M h` gives the normalised
density `curvatureDensity`. Concavity of the logarithm gives an
integrable majorant at zero. At large h we use that the argument
of Ψ is at least h². The limit in `tendsto_radialCurvature` includes
the angular factor, the substitution u = h² and the exact numerical
coefficient evaluated in `RadialConstant`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- The radial integrand for two spatial derivatives on Φ. -/
def curvatureIntegrand (s r : ℝ) : ℝ :=
  r * B (R r) * D (R r) ^ 2 * psy (s * r * D (R r)) * exp (1 - R (s * r))

/-- The spherical average in §4.5, with the normalisation for one diagonal entry. -/
def radialCurvature (s : ℝ) : ℝ :=
  8 * π / 3 * ∫ r in Ioi (0 : ℝ), curvatureIntegrand s r

/-- Argument of the scalar Laplacian after rescaling. -/
def curvatureArgument (m h : ℝ) : ℝ := h * (D (R (m * h)) / D m)

/-- Weight in the rescaled radial integral. -/
def curvatureWeight (m h : ℝ) : ℝ := h * (L m / L (R (m * h))) ^ (1 / 4 : ℝ)

/-- Density in the radial variable `h = r / M`, after division by H₂*. -/
def curvatureDensity (m h : ℝ) : ℝ :=
  curvatureWeight m h * psy (curvatureArgument m h) * exp (1 - R (h / D m))

/-- The radial weight is continuous as a function of the rescaled radius. -/
theorem continuous_curvatureWeight (m : ℝ) : Continuous (curvatureWeight m) := by
  have hr : Continuous (fun h => R (m * h)) :=
    continuous_R.comp (continuous_const.mul continuous_id)
  have hL := L_continuousOn.comp_continuous hr (fun _ => (R_pos _).le)
  exact continuous_id.mul
    ((continuous_const.div hL (fun _ => (L_pos (R_pos _).le).ne')).rpow_const
      (fun _ => .inr (by norm_num)))

/-- Continuity of the full rescaled density. -/
theorem continuous_curvatureDensity (m : ℝ) : Continuous (curvatureDensity m) := by
  have hr : Continuous (fun h => R (m * h)) :=
    continuous_R.comp (continuous_const.mul continuous_id)
  have hd := D_continuousOn.comp_continuous hr (fun _ => (R_pos _).le)
  have harg : Continuous (curvatureArgument m) := continuous_id.mul (hd.div_const _)
  exact ((continuous_curvatureWeight m).mul (continuous_psy.comp harg)).mul
    (continuous_exp.comp (continuous_const.sub (continuous_R.comp (continuous_id.div_const _))))

private theorem B_mul_D_sq {r : ℝ} (hr : 0 < r) :
    B r * D r ^ 2 = 1 / L r ^ (1 / 4 : ℝ) := by
  have := L_pos hr.le
  rw [B, D, ← Kernel.quarter_cube hr.le]
  field_simp

private theorem Hstar_two_eq (s : ℝ) :
    Hstar 2 s = M s ^ 2 / L (M s) ^ (1 / 4 : ℝ) := by
  have := L_pos (M_pos s).le
  rw [Hstar, D, ← Kernel.quarter_cube (M_pos s).le]
  field_simp

/-- Cancellation of all the powers of M and L in the change of variables. -/
theorem curvature_rescale {s : ℝ} (hs : 0 < s) (h : ℝ) :
    M s * curvatureIntegrand s (M s * h) / Hstar 2 s = curvatureDensity (M s) h := by
  have hm := M_pos s
  have hl := L_pos hm.le
  have hr := R_pos (M s * h)
  have ha := L_pos hr.le
  have hsm : s * (M s * h) = h / D (M s) := by
    rw [eq_div_iff (D_pos hm).ne']
    linear_combination h * M_spec hs
  have he : h / D (M s) * D (R (M s * h)) = curvatureArgument (M s) h := by
    rw [curvatureArgument]
    ring
  rw [curvatureIntegrand, hsm, he, mul_assoc (M s * h) (B _) _, B_mul_D_sq hr,
    Hstar_two_eq, curvatureDensity, curvatureWeight, Real.div_rpow hl.le ha.le]
  field_simp

/-- Exact substitution in the normalised integral. -/
theorem radialCurvature_rescale {s : ℝ} (hs : 0 < s) :
    radialCurvature s / Hstar 2 s =
      8 * π / 3 * ∫ h in Ioi (0 : ℝ), curvatureDensity (M s) h := by
  have he := integral_comp_mul_left_Ioi' (curvatureIntegrand s) 0 (M_pos s)
  rw [smul_eq_mul, mul_zero] at he
  rw [radialCurvature, ← he, mul_div_assoc, ← integral_const_mul, ← integral_div]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun h _ => curvature_rescale hs h

private theorem curvatureWeight_nonneg {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    0 ≤ curvatureWeight m h :=
  mul_nonneg hh (rpow_nonneg (div_nonneg (L_pos hm.le).le (L_pos (R_pos _).le).le) _)

/-- A bounded majorant for the weight below the velocity scale. -/
theorem curvatureWeight_small {m h : ℝ} (hm : 0 < m) (hh : 0 < h) (hh' : h ≤ 1) :
    curvatureWeight m h ≤ 1 := by
  have hl := L_pos (R_pos (m * h)).le
  have hd : h * L m ≤ L (R (m * h)) := by
    refine (L_mul_lower hm.le hh.le hh').trans ?_
    rw [mul_comm h m]
    exact L_strictMonoOn.monotoneOn (mul_nonneg hm.le hh.le) (R_pos _).le (le_R _)
  have hq : L m / L (R (m * h)) ≤ 1 / h := by
    rw [div_le_div_iff₀ hl hh, one_mul, mul_comm]
    exact hd
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg (L_pos hm.le).le hl.le)
    hq (by norm_num : (0 : ℝ) ≤ 1 / 4)) hh.le).trans ?_
  have hh₁ : 1 ≤ 1 / h := (one_le_div hh).mpr hh'
  have hk := rpow_le_rpow_of_exponent_le hh₁ (by norm_num : (1 / 4 : ℝ) ≤ 1)
  rw [rpow_one] at hk
  exact (mul_le_mul_of_nonneg_left hk hh.le).trans_eq (by field_simp)

/-- Above the scale the logarithmic correction is at most one. -/
theorem curvatureWeight_large {m h : ℝ} (hm : 0 < m) (hh : 1 ≤ h) :
    curvatureWeight m h ≤ h := by
  have hl := L_pos (R_pos (m * h)).le
  refine mul_le_of_le_one_right (zero_le_one.trans hh)
    (rpow_le_one (div_nonneg (L_pos hm.le).le hl.le) ((div_le_one hl).mpr ?_) (by norm_num))
  exact L_strictMonoOn.monotoneOn hm.le (R_pos _).le
    ((le_mul_of_one_le_right hm.le hh).trans (le_R _))

/-- Superlinear growth of the argument beyond the velocity scale. -/
theorem sq_le_curvatureArgument {m h : ℝ} (hm : 0 < m) (hh : 1 ≤ h) :
    h ^ 2 ≤ curvatureArgument m h := by
  have hp := zero_le_one.trans hh
  rw [sq, curvatureArgument]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [le_div_iff₀ (D_pos hm), D, D, ← mul_assoc, mul_comm h m]
  exact mul_le_mul (le_R _)
    (rpow_le_rpow (L_pos hm.le).le
      (L_strictMonoOn.monotoneOn hm.le (R_pos _).le
        ((le_mul_of_one_le_right hm.le hh).trans (le_R _))) (by norm_num))
    (rpow_nonneg (L_pos hm.le).le _) (R_pos _).le

/-- One integrable majorant works for both parts of the integral. -/
theorem curvatureDensity_bound {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    ‖curvatureDensity m h‖ ≤ 420 * (1 + h ^ 2)⁻¹ := by
  rw [curvatureDensity, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (curvatureWeight_nonneg hm hh.le), abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (mul_nonneg (curvatureWeight_nonneg hm hh.le) (abs_nonneg _))
    (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R _)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (abs_psy_le _) (curvatureWeight_nonneg hm hh.le)).trans ?_
  rcases le_total h 1 with hlow | hhigh
  · refine (mul_le_mul_of_nonneg_right (curvatureWeight_small hm hh hlow)
      (by positivity : 0 ≤ 210 * (1 + curvatureArgument m h ^ 2)⁻¹)).trans ?_
    field_simp
    nlinarith [sq_nonneg (curvatureArgument m h)]
  · refine (mul_le_mul_of_nonneg_right (curvatureWeight_large hm hhigh)
      (by positivity : 0 ≤ 210 * (1 + curvatureArgument m h ^ 2)⁻¹)).trans ?_
    have h₁ := sq_le_curvatureArgument hm hhigh
    have h₂ := pow_le_pow_left₀ (sq_nonneg h) h₁ 2
    have h₃ : h ^ 3 ≤ h ^ 4 := pow_le_pow_right₀ hhigh (by decide)
    have h₄ : h ≤ h ^ 4 := by simpa using pow_le_pow_right₀ hhigh (by decide : 1 ≤ 4)
    field_simp
    linarith

/-- Absolute integrability before taking the limit. -/
theorem integrableOn_curvatureDensity {m : ℝ} (hm : 0 < m) :
    IntegrableOn (curvatureDensity m) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.const_mul 420).integrableOn.mono'
    (continuous_curvatureDensity m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  exact curvatureDensity_bound hm hh

/-- The rescaled density at each positive radius. -/
theorem tendsto_curvatureDensity {h : ℝ} (hh : 0 < h) :
    Tendsto (fun m => curvatureDensity m h) atTop (𝓝 (h * psy (h ^ 2))) := by
  have hr : Tendsto (fun m => R (m * h) / m) atTop (𝓝 h) := by
    simpa only [abs_of_pos hh] using! tendsto_sqrt_one_add_sq_mul_div h
  have hd := tendsto_D_ratio (m := id) (r := fun m => R (m * h)) hh tendsto_id hr
  have hl := (tendsto_L_ratio (m := id) (r := fun m => R (m * h)) hh tendsto_id hr).inv₀ one_ne_zero
  simp only [inv_div, inv_one, id_eq] at hl
  have hw := (hl.rpow_const (p := 1 / 4) (.inl one_ne_zero)).const_mul h
  have hs := Real.continuous_exp.continuousAt.tendsto.comp
    ((continuous_R.continuousAt.tendsto.comp (tendsto_D.const_div_atTop h)).const_sub 1)
  have hg := (hw.mul (continuous_psy.continuousAt.tendsto.comp (hd.const_mul h))).mul hs
  simpa only [Function.comp_def, id_eq, one_rpow, mul_one, R_zero, sub_self, exp_zero, sq,
    curvatureDensity, curvatureArgument, curvatureWeight] using! hg

/-- Rescaled integral limit before substituting u = h². -/
theorem tendsto_integral_curvatureDensity :
    Tendsto (fun m => ∫ h in Ioi (0 : ℝ), curvatureDensity m h) atTop
      (𝓝 (∫ h in Ioi (0 : ℝ), h * psy (h ^ 2))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun h => 420 * (1 + h ^ 2)⁻¹)
    (.of_forall fun m => (continuous_curvatureDensity m).aestronglyMeasurable) ?_
    (integrable_inv_one_add_sq.const_mul _).integrableOn ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact curvatureDensity_bound hm hh
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact tendsto_curvatureDensity hh

/-- The limiting integral, including all numerical factors in `eq:k`. -/
theorem integral_curvature_limit :
    8 * π / 3 * (∫ h in Ioi (0 : ℝ), h * psy (h ^ 2)) = -k₀ := by
  have hp := integral_comp_rpow_Ioi_of_pos (g := psy) (by norm_num : (0 : ℝ) < 2)
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul, rpow_one, rpow_two,
    mul_assoc, integral_const_mul] at hp
  rw [← integral_psy_eq_neg_k₀, ← hp]
  ring

/-- The leading incoming curvature has the exact normalised limit of `eq:k`. -/
theorem tendsto_radialCurvature :
    Tendsto (fun s => radialCurvature s / Hstar 2 s) (𝓝[>] 0) (𝓝 (-k₀)) := by
  have h := (tendsto_integral_curvatureDensity.comp tendsto_M).const_mul (8 * π / 3)
  rw [integral_curvature_limit] at h
  exact h.congr' (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
    fun _ hs => (radialCurvature_rescale hs).symm)

end Landau.Singularity
