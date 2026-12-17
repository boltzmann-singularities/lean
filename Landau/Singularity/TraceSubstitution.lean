module

public import Landau.Singularity.RadialConstant
public import Landau.Hydro.Ratios
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A logarithmic change of variables for the diffusion trace

For the radial integral in §4.3, just before `eq:crude`, we use an
alternative to splitting off a bounded error at the velocity scale.
Put `b = log M` and set `⟨r⟩ = exp(b u⁴)` on the positive half-line.
This removes the singular power of the logarithm from the limiting
integrand. In `trace_substitution` only a bounded correction factor
remains and the integral is normalised by `b^(1/4)`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- The one-dimensional version of the Japanese bracket. -/
def R (r : ℝ) : ℝ := √(1 + r ^ 2)

/-- The scalar bracket at a speed is the bracket of the vector. -/
theorem R_norm (v : Vel) : R ‖v‖ = bracket v := rfl

/-- The scalar bracket is never smaller than one. -/
theorem one_le_R (r : ℝ) : 1 ≤ R r :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- Positivity of the scalar bracket. -/
theorem R_pos (r : ℝ) : 0 < R r := zero_lt_one.trans_le (one_le_R _)

/-- The bracket controls its input radius. -/
theorem le_R (r : ℝ) : r ≤ R r :=
  (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))

/-- The square of the scalar bracket. -/
theorem R_sq (r : ℝ) : R r ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)

/-- Value of the scalar bracket at zero. -/
@[simp] theorem R_zero : R 0 = 1 := by simp [R]

/-- Continuity of the scalar bracket. -/
@[fun_prop] theorem continuous_R : Continuous R := by
  unfold R
  fun_prop

/-- Radial amplitude of the incoming profile evaluated at the focus. -/
def incoming (s r : ℝ) : ℝ :=
  B (R r) * phi (s * r * D (R r)) * exp (1 - R (s * r))

/-- Restriction of the profile on the incoming ray in the diffusion integral. -/
theorem incoming_eq_P {s : ℝ} (hs : 0 ≤ s) (u : Vel) :
    incoming s ‖u‖ = P (s • u) u := by
  rw [incoming, P, Phi_eq_phi, norm_smul, Real.norm_of_nonneg (D_pos (bracket_pos u)).le,
    norm_smul, Real.norm_of_nonneg hs, ← R_norm (s • u), norm_smul, Real.norm_of_nonneg hs,
    R_norm u, mul_comm (D (bracket u))]

/-- The incoming profile is positive at every radius. -/
theorem incoming_pos (s r : ℝ) : 0 < incoming s r :=
  mul_pos (mul_pos (B_pos (R_pos _)) (phi_pos _)) (exp_pos _)

/-- The localisations in the incoming profile cost at most one. -/
theorem incoming_le_B (s r : ℝ) : incoming s r ≤ B (R r) := by
  have hp := B_pos (R_pos r)
  refine (mul_le_of_le_one_right (mul_pos hp (phi_pos _)).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R _)))).trans ?_
  exact mul_le_of_le_one_right hp.le (phi_le_one _)

/-- The incoming profile is continuous in radius. -/
theorem continuous_incoming (s : ℝ) : Continuous (incoming s) := by
  have h := D_continuousOn.comp_continuous continuous_R (fun r => (R_pos r).le)
  have g := B_continuousOn.comp_continuous continuous_R (fun r => R_pos r)
  exact (g.mul (continuous_phi.comp ((continuous_const.mul continuous_id).mul h))).mul
    (continuous_exp.comp (continuous_const.sub
      (continuous_R.comp (continuous_const.mul continuous_id))))

/-- The radial integral for the incoming part of the trace. The angular
integral and kernel trace multiply it by 8π. -/
def radialTrace (s : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), r * incoming s r

/-- Rescaled value of the bracket, with `b = log M`. -/
def logRadius (b u : ℝ) : ℝ := exp (b * u ^ 4)

/-- Rescaled physical radius as a function of the logarithmic coordinate. -/
def logRay (b u : ℝ) : ℝ := √(logRadius b u ^ 2 - 1)

/-- The normalised integrand in logarithmic coordinates. -/
def traceDensity (b u : ℝ) : ℝ :=
  let a := logRadius b u
  let x := scaleTime (exp b) * logRay b u
  4 * (log a / L a) ^ (3 / 4 : ℝ) * phi (x * D a) * exp (1 - R x)

/-- Nonnegativity of the transformed radius. -/
theorem logRay_nonneg (b u : ℝ) : 0 ≤ logRay b u := sqrt_nonneg _

/-- Positivity of the transformed bracket. -/
theorem logRadius_pos (b u : ℝ) : 0 < logRadius b u := exp_pos _

/-- The transformed bracket starts at one. -/
theorem one_le_logRadius {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : 1 ≤ logRadius b u :=
  one_le_exp_iff.mpr (by positivity)

/-- The transformed bracket exceeds one in the interior. -/
theorem one_lt_logRadius {b u : ℝ} (hb : 0 < b) (hu : 0 < u) : 1 < logRadius b u :=
  one_lt_exp_iff.mpr (by positivity)

/-- Squaring the transformed radius. -/
theorem logRay_sq {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    logRay b u ^ 2 = logRadius b u ^ 2 - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ (one_le_logRadius hb u)))

/-- Physically relevant expression for the bracket after the substitution. -/
theorem R_logRay {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : R (logRay b u) = logRadius b u := by
  rw [R, logRay_sq hb, add_sub_cancel, sqrt_sq (logRadius_pos b u).le]

/-- The transformed radius is positive in the interior. -/
theorem logRay_pos {b u : ℝ} (hb : 0 < b) (hu : 0 < u) : 0 < logRay b u :=
  sqrt_pos.mpr (sub_pos.mpr (one_lt_pow₀ (one_lt_logRadius hb hu) two_ne_zero))

/-- Continuity of the transformed bracket. -/
@[fun_prop] theorem continuous_logRadius (b : ℝ) : Continuous (logRadius b) := by
  unfold logRadius
  fun_prop

/-- Continuity of the transformed radius, including its endpoint. -/
@[fun_prop] theorem continuous_logRay (b : ℝ) : Continuous (logRay b) := by
  unfold logRay
  fun_prop

/-- The substitution increases strictly on the whole ray. -/
theorem logRay_strictMonoOn {b : ℝ} (hb : 0 < b) : StrictMonoOn (logRay b) (Ici 0) := by
  intro x hx y _ hy
  apply sqrt_lt_sqrt (sub_nonneg.mpr (one_le_pow₀ (one_le_logRadius hb.le x)))
  rw [sub_lt_sub_iff_right]
  exact pow_lt_pow_left₀ (exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hy hx (by decide : 4 ≠ 0)) hb)) (logRadius_pos b x).le two_ne_zero

/-- The substitution covers arbitrarily large radii. -/
theorem tendsto_logRay {b : ℝ} (hb : 0 < b) : Tendsto (logRay b) atTop atTop := by
  have ha : Tendsto (logRadius b) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_mul_atTop hb)
  unfold logRay
  simp only [sub_eq_add_neg]
  exact tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1)
    ((tendsto_pow_atTop two_ne_zero).comp ha))

/-- Image of the positive ray under the logarithmic substitution. -/
theorem logRay_image {b : ℝ} (hb : 0 < b) : logRay b '' Ioi 0 = Ioi 0 := by
  rw [(continuous_logRay b).continuousOn.image_Ioi_of_strictMonoOn
    (logRay_strictMonoOn hb) (tendsto_logRay hb)]
  simp [logRay, logRadius]

/-- Jacobian of the substitution. -/
def logJac (b u : ℝ) : ℝ := 4 * b * u ^ 3 * logRadius b u ^ 2 / logRay b u

/-- Ordinary derivative on the open ray. -/
theorem logRay_hasDerivAt {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    HasDerivAt (logRay b) (logJac b u) u := by
  have hd : HasDerivAt (logRadius b) (logRadius b u * (b * (4 * u ^ 3))) u := by
    simpa [logRadius] using! (((hasDerivAt_id' u).pow 4).const_mul b).exp
  have hp : logRadius b u ^ 2 - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (one_lt_logRadius hb hu) two_ne_zero)).ne'
  refine (((hd.pow 2).sub_const 1).sqrt hp).congr_deriv ?_
  norm_num [logJac, logRay]
  ring

private theorem rpow_three_fourths {u : ℝ} (hu : 0 ≤ u) :
    (u ^ 4) ^ (3 / 4 : ℝ) = u ^ 3 := by
  rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu]
  norm_num

/-- The fourth power in the substitution cancels the radial power of u. -/
theorem traceDensity_jacobian {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    logJac b u * (logRay b u * incoming (scaleTime (exp b)) (logRay b u)) =
      b ^ (1 / 4 : ℝ) * traceDensity b u := by
  have ha := logRadius_pos b u
  have hr := logRay_pos hb hu
  have hL := L_pos ha.le
  have hlog : log (logRadius b u) = b * u ^ 4 := log_exp _
  have hh : b ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) = b := by
    rw [← Real.rpow_add hb]
    norm_num
  simp only [logJac, incoming, R_logRay hb.le, B, traceDensity, hlog]
  rw [Real.div_rpow (show 0 ≤ b * u ^ 4 by positivity) hL.le,
    Real.mul_rpow hb.le (show 0 ≤ u ^ 4 by positivity), rpow_three_fourths hu.le]
  field_simp
  linear_combination -phi (logRay b u * scaleTime (exp b) * D (logRadius b u)) * hh

/-- Exact logarithmic substitution for the trace. -/
theorem trace_substitution {b : ℝ} (hb : 0 < b) :
    radialTrace (scaleTime (exp b)) / b ^ (1 / 4 : ℝ) =
      ∫ u in Ioi (0 : ℝ), traceDensity b u := by
  rw [div_eq_iff (by positivity : b ^ (1 / 4 : ℝ) ≠ 0), mul_comm, ← integral_const_mul]
  unfold radialTrace
  conv_lhs => rw [← logRay_image hb]
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun _ hu => (logRay_hasDerivAt hb hu).hasDerivWithinAt)
    ((logRay_strictMonoOn hb).monotoneOn.mono Ioi_subset_Ici_self)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hu => traceDensity_jacobian hb hu)

end Landau.Singularity
