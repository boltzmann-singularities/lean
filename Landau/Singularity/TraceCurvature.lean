module

public import Landau.Singularity.SpatialLaplacian
public import Landau.Singularity.RadialCurvature
public import Landau.Singularity.InitialCoefficient
public import Landau.Uniqueness.Rotation

/-!
# Spherical reduction for the Hessian of the trace

Section 4.5, `eq:k`. The incoming trace is radial at v=0. Each
diagonal second derivative at the centre thus contributes one third
of the spatial Laplacian. Two derivatives on Φ give the principal
one-dimensional integral. The remaining terms cost O(Λ).
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {s : ℝ}

/-- Radiality of the incoming trace as a function of position. -/
theorem radial_initial_trace (hs : 0 < s) :
    Function.IsRadial (fun y : Vel => (diffusion s initial (y, 0)).trace) := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro Q
  funext y
  simpa using trace_diffusion_initial_rotate Q hs y 0

/-- All three diagonal components of the spatial Hessian of the
incoming trace coincide at the centre. -/
theorem trWord_initial_diagonal (hs : s ∈ Ioc (0 : ℝ) 1) (i : Fin 3) :
    trWord s initial (xx i i) 0 = trWord s initial (xx 0 0) 0 := by
  have hF : ContDiff ℝ ∞ (fun p => (diffusion s initial p).trace) :=
    ContDiff.sum fun i _ => initial_matrix_smooth hs i i
  have h := radial_diagonal (radial_initial_trace hs.1) (space_smooth hF) (basisVec i)
  rw [space_hessian hF, space_hessian hF, norm_basisVec, one_pow, mul_one] at h
  rw [trWord_initial hs, trWord_initial hs, mixed_xx, mixed_xx]
  exact h

/-- Integrability of the spatial Laplacian against the Coulomb kernel. -/
theorem initialLaplacian_integrable (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase) :
    Integrable (fun u => ‖u‖⁻¹ * initialLaplacian (shift s q u)) := by
  simp only [initialLaplacian, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ =>
    hasPotential_mixed_at hs smooth_initial (initial_bounds hs) (xx i i) 1 q

/-- The factor 2/3 comes from the trace of K and the spatial average. -/
theorem angular_reduction (hs : s ∈ Ioc (0 : ℝ) 1) (i : Fin 3) :
    3 * trWord s initial (xx i i) 0 =
      2 * ∫ u, ‖u‖⁻¹ * initialLaplacian (shift s 0 u) := by
  calc
    _ = ∑ j, trWord s initial (xx j j) 0 := by
      rw [trWord_initial_diagonal hs i]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (trWord_initial_diagonal hs j).symm)
      simp
    _ = _ := by
      simp only [trWord_initial_integral hs, initialLaplacian, Finset.mul_sum]
      have hi (j : Fin 3) : Integrable
          (fun u => ‖u‖⁻¹ * mixed (xx j j) 1 initial (shift s 0 u)) :=
        hasPotential_mixed_at hs smooth_initial (initial_bounds hs) (xx j j) 1 0
      rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]

/-- The principal spatial Laplacian is continuous on phase space. -/
theorem continuous_leadingLaplacian : Continuous leadingLaplacian := by
  have hb := B_bracket_contDiff.continuous.comp (continuous_snd (X := Vel))
  have hd := D_bracket_contDiff.continuous.comp (continuous_snd (X := Vel))
  exact ((hb.mul (hd.pow 2)).mul (continuous_psy.comp (continuous_fst.norm.mul hd))).mul
    (continuous_const.sub (continuous_bracket.comp continuous_fst)).rexp

/-- The exponential error in the trace is absolutely integrable and
bounded on the logarithmic scale. -/
theorem laplacian_error_le (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase) :
    Integrable (fun u => ‖u‖⁻¹ * (initialLaplacian (shift s q u) -
      leadingLaplacian (shift s q u))) ∧
    |∫ u, ‖u‖⁻¹ * (initialLaplacian (shift s q u) - leadingLaplacian (shift s q u))| ≤
      25 * (baseCost * Lambda s) := by
  have hm : Continuous initialLaplacian :=
    continuous_finsetSum _ fun i _ => (mixed_smooth (xx i i) 1 smooth_initial).continuous
  have h (p : Phase) : |initialLaplacian p - leadingLaplacian p| ≤
      P p.1 p.2 * (0 * D (bracket p.2) ^ 1 + 25) :=
    (abs_initialLaplacian_error p).trans_eq (by ring)
  have h₁ := scalar_convolution hs q (by decide : (1 : ℕ) ∈ Icc 1 3) le_rfl (by norm_num)
    (hm.sub continuous_leadingLaplacian).measurable h
  exact ⟨h₁.1, by simpa only [Pi.sub_apply, zero_mul, zero_add] using h₁.2⟩

/-- The exact spherical integral of the principal part in `eq:k`. -/
theorem leading_integral (hs : 0 < s) :
    2 * (∫ u, ‖u‖⁻¹ * leadingLaplacian (shift s 0 u)) = 3 * radialCurvature s := by
  let F := fun r => B (R r) * D (R r) ^ 2 * psy (s * r * D (R r)) * exp (1 - R (s * r))
  have he (u : Vel) : leadingLaplacian (shift s 0 u) = F ‖u‖ := by
    simp only [leadingLaplacian, shift, Prod.fst_zero, Prod.snd_zero, zero_sub, bracket_neg,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, F, R_norm]
    rw [← R_norm (s • u), norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hF : (fun r => r * F r) = curvatureIntegrand s := by
    funext r
    unfold F curvatureIntegrand
    ring
  simp_rw [he]
  rw [integral_radial_coulomb, hF, radialCurvature]
  ring

/-- Uniform O(Λ) error in the radial formula at the origin. -/
theorem trWord_initial_error (hs : s ∈ Ioc (0 : ℝ) 1) (i : Fin 3) :
    |trWord s initial (xx i i) 0 - radialCurvature s| ≤ 25 * (baseCost * Lambda s) := by
  obtain ⟨hi, he⟩ := laplacian_error_le hs 0
  have h₁ := initialLaplacian_integrable hs 0
  have h₂ : Integrable (fun u => ‖u‖⁻¹ * leadingLaplacian (shift s 0 u)) := by
    refine (h₁.sub hi).congr (.of_forall fun u => ?_)
    simp only [Pi.sub_apply]
    ring
  simp only [mul_sub] at he
  rw [integral_sub h₁ h₂] at he
  have h₃ := angular_reduction hs i
  have h₄ := leading_integral hs.1
  rw [abs_le] at he ⊢
  have hl := mul_nonneg baseCost_pos.le (zero_le_one.trans (Kernel.one_le_Lambda hs))
  constructor <;> linarith

/-- Sharp limit for the incoming trace, including the smooth exponential. -/
theorem tendsto_trWord_initial_center (i : Fin 3) :
    Tendsto (fun s => trWord s initial (xx i i) 0 / Hstar 2 s)
      (𝓝[>] 0) (𝓝 (-k₀)) := by
  have h := (tendsto_Lambda_pow_div_Hstar 1).const_mul (25 * baseCost)
  rw [mul_zero] at h
  have h₁ : Tendsto (fun s => (trWord s initial (xx i i) 0 - radialCurvature s) / Hstar 2 s)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_abs_le h ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    have hp := Hstar_pos 2 s
    rw [abs_div, abs_of_pos hp, pow_one]
    exact (div_le_div_of_nonneg_right (trWord_initial_error hs i) hp.le).trans_eq (by ring)
  simpa only [sub_div, sub_add_cancel, zero_add] using h₁.add tendsto_radialCurvature

end Landau.Singularity
