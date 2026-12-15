module

public import BoltzmannBlowup.Fluid.Pulse.Kernels

/-!
# Spatial variation of the cutoff and signed components

Only first derivatives enter `eq:free` and the finite differences in
`eq:diff`. The axial variation costs the inverse length scale. The
transverse variation is uniformly bounded.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- Mean value estimate in all of position space. -/
theorem variation_le {f : Vel → ℝ} {C : ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x y : Vel) : |f x - f y| ≤ C * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hd z) (convex_univ : Convex ℝ _)
    (mem_univ _) (mem_univ _)

private theorem slope_of_variation {f : Vel → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, |f x - f y| ≤ C * ‖x-y‖) (y : Vel) : ‖fderiv ℝ f y‖ ≤ C := by
  have hl : LipschitzWith ⟨C,hC⟩ f := lipschitzWith_iff_norm_sub_le.mpr fun x z => by
    rw [Real.norm_eq_abs]; exact h x z
  exact norm_fderiv_le_of_lipschitz ℝ hl

private theorem bump_variation (b : ContDiffBump (0 : Vel)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |b x - b y| ≤ C * ‖x-y‖ := by
  have hb : ContDiff ℝ ∞ (b : Vel → ℝ) := b.contDiff
  obtain ⟨C,hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  exact ⟨1+C, by linarith [norm_nonneg (fderiv ℝ (b : Vel → ℝ) 0), hC 0],
    variation_le hb fun x => by linarith [hC x]⟩

/-- The length cutoff varies at the inverse length scale. -/
theorem longitudinal_slope :
    ∃ C : ℝ, 0 < C ∧ ∀ n y,
      ‖fderiv ℝ (longitudinal n) y‖ ≤ C * sc n (-β) := by
  obtain ⟨C,hC,hb⟩ := bump_variation axial
  refine ⟨C,hC,fun n y => slope_of_variation (mul_nonneg hC.le (sc_nonneg _ _)) (fun z x => ?_) y⟩
  refine (hb _ _).trans_eq ?_
  rw [← smul_sub, norm_smul_of_nonneg (sc_nonneg _ _), mul_assoc]

/-- Uniform bound for the transverse slope. -/
theorem lateral_slope : ∃ C : ℝ, 0 < C ∧ ∀ n w y,
    ‖fderiv ℝ (lateral n w) y‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := bump_variation radial
  refine ⟨C*16,by positivity,fun n w y => slope_of_variation (by positivity) (fun z x => ?_) y⟩
  unfold lateral
  rw [← mul_sub, abs_mul, abs_of_nonneg (annulus_mem w).1]
  by_cases hw : annulus w = 0
  · rw [hw, zero_mul]; positivity
  refine (mul_le_of_le_one_left (abs_nonneg _) (annulus_mem w).2).trans ((hb _ _).trans ?_)
  rw [← smul_sub, norm_smul_of_nonneg (sc_nonneg _ _), mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (sc_le_one n (by norm_num [γ]))).trans ?_) hC.le
  have he : wedge w z - wedge w x = wedge w (z-x) := by
    rw [wedge, wedge, wedge, inner_sub_left, smul_sub, sub_smul]
    abel
  rw [he, norm_wedge]
  exact mul_le_mul (by nlinarith only [(annulus_support hw).2, norm_nonneg w])
    (transverse_le _ _) (norm_nonneg _) (by norm_num)

/-- Product rule majorant for a scalar spatial derivative. -/
theorem slope_mul {f g : Vel → ℝ} {x : Vel}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤
      |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
  change ‖fderiv ℝ (f * g) x‖ ≤ _
  rw [fderiv_mul hf hg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])

/-- Uniform bound for the full cutoff slope. -/
theorem mask_slope : ∃ C : ℝ, 0 < C ∧ ∀ n L y w, ‖dy (mask n L) y w‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := gate_spatial_bound
  refine ⟨C,hC,fun n L y w => ?_⟩
  unfold dy mask flight
  rw [fderiv_comp_add_right (f := fun x => gate n (x, sc n κ • w))]
  exact h _ _ _

variable {S : Packets} {n : ℕ}

/-- The first jet of the lift on a flight retains the anisotropic decay. -/
theorem Ready.raw_slope (hn : Ready S n) (L : ℝ) (y w : Vel) :
    ‖dy (raw S n L) y w‖ ≤
      sc n (γ-κ) * jetWeight n (y + L • w) (sc n κ • w) := by
  let g : Vel → Phase := fun x => (x + L • w, sc n κ • w)
  have hg := ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (L • w)).prodMk
    (hasFDerivAt_const (sc n κ • w) y)
  have hs := (hn.signed_smooth.differentiable (by simp) (g y)).hasFDerivAt
  change ‖fderiv ℝ (signed S n ∘ g) y‖ ≤ _
  rw [(hs.comp y hg).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hn.signed_derivative (g y)))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖(x,(0:Vel))‖ ≤ _
  simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x), one_mul, le_refl]

/-- Uniform first derivative of the signed part after the cutoff. -/
theorem gated_slope : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n → ∀ L y w,
    ‖dy (gated S n L) y w‖ ≤ C * sc n (γ-κ) := by
  obtain ⟨C,hC,h⟩ := mask_slope
  refine ⟨1+C,by positivity,fun {S n} hn L y w => ?_⟩
  refine (slope_mul (((mask_sample n L).slice w).differentiable (by simp) y)
    (((hn.raw_sample L).slice w).differentiable (by simp) y)).trans ?_
  rw [abs_of_nonneg (mask_mem n L y w).1, add_mul, one_mul, mul_comm C]
  have hr := (hn.raw_slope L y w).trans
    (mul_le_of_le_one_right (sc_nonneg _ _) (jetWeight_le_one _ _ _))
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (mask_mem _ _ _ _).2).trans hr)
    (mul_le_mul (hn.signed_le (flight n L y w)) (h n L y w) (norm_nonneg _) (sc_nonneg _ _))

/-- Uniform estimate for the signed part, independent of position. -/
theorem Ready.gated_value (hn : Ready S n) (L : ℝ) (y w : Vel) :
    |gated S n L y w| ≤ sc n (γ-κ) := by
  rw [gated, abs_mul, abs_of_nonneg (mask_mem _ _ _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mask_mem _ _ _ _).2).trans
    (hn.signed_le (flight n L y w))

/-- The cone supporting a spatial kernel also supports its spatial derivative. -/
theorem cone_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → Vel → E} {w y : Vel}
    (h : ∀ x, f x w ≠ 0 → cone n x w) (hy : dy f y w ≠ 0) : cone n y w := by
  have hc : IsClosed {x | cone n x w} :=
    (isClosed_le (continuous_const (y := (1:ℝ)/2)) (continuous_const (y := ‖w‖))).inter
      ((isClosed_le (continuous_const (y := ‖w‖)) (continuous_const (y := (4:ℝ)))).inter
        (isClosed_le (wedge_smooth.continuous.comp
          ((continuous_const (y := w)).prodMk continuous_id)).norm
          (continuous_const (y := 2 * sc n γ))))
  by_contra h₀
  have he : (fun x => f x w) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hc.isOpen_compl.mem_nhds h₀] with x hx
    exact not_ne_iff.mp fun hn => hx (h x hn)
  exact hy (by rw [dy, he.fderiv_eq, fderiv_zero]; rfl)

end BoltzmannBlowup.Fluid.Pulse
