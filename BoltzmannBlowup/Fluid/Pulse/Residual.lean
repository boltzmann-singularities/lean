module

public import BoltzmannBlowup.Fluid.Pulse.Slope

/-!
# Discarded tails of the signed lift

The spatial cutoffs equal one on a growing neighbourhood of the lift
in its natural coordinates. Hence any nonzero residual or residual
derivative enjoys an extra power from `eq:liftdecay`. We retain an
integrable isotropic factor for averaging along the free flight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

open Lift

variable {S : Packets} {n : ℕ}

private theorem axial_plateau {x : Vel} (h : bracket (sc n (-κ) • x) < sc n (γ/2)) :
    longitudinal n x = 1 := by
  have hh := (norm_le_bracket _).trans h.le
  rw [norm_smul_of_nonneg (sc_nonneg _ _), ← sc_inv, ← div_eq_inv_mul,
    div_le_iff₀ (sc_pos _ _), sc_mul] at hh
  exact longitudinal_one (hh.trans ((sc_le n
    (by norm_num [κ,γ,β] : γ / 2 + κ ≤ β)).trans
      (le_mul_of_one_le_left (sc_nonneg _ _) (by norm_num))))

private theorem transverse_plateau
    (hr : 9 * sc n (γ/2) ≤ sc n γ) {w x : Vel} (hl : 1 ≤ ‖w‖) (hu : ‖w‖ ≤ 3)
    (h : bracket (transverse (sc n κ • w) x) < sc n (γ/2)) :
    lateral n w x = 1 := by
  rw [lateral,annulus_one hl hu,one_mul]
  apply radial.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul_of_nonneg (sc_nonneg _ _),
    ← sc_inv, ← div_eq_inv_mul, div_le_iff₀ (sc_pos _ _), norm_wedge]
  change _ ≤ 1 * sc n γ
  rw [one_mul]
  rw [transverse_smul (sc_pos _ _)] at h
  have hw : ‖w‖^2 ≤ 9 := by nlinarith only [hu,hl]
  exact (mul_le_mul hw ((norm_le_bracket _).trans h.le) (norm_nonneg _) (by norm_num)).trans hr

private theorem residual_local_zero (hn : Ready S n) (hr : 9 * sc n (γ/2) ≤ sc n γ)
    {L : ℝ} {w y : Vel}
    (h₁ : bracket (transverse (sc n κ • w) (y + L • w)) < sc n (γ/2))
    (h₂ : bracket (sc n (-κ) • (y + L • w)) < sc n (γ/2)) :
    (fun x => residual S n L x w) =ᶠ[𝓝 y] 0 := by
  have hc : Continuous (fun x => bracket (transverse (sc n κ • w) (x + L • w))) := by
    unfold transverse bracket
    fun_prop
  have hc' : Continuous (fun x => bracket (sc n (-κ) • (x + L • w))) := by
    unfold bracket
    fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₁),
    hc'.continuousAt.eventually (gt_mem_nhds h₂)] with x hx hx'
  change residual S n L x w = 0
  rw [residual,gated]
  by_cases he : raw S n L x w = 0
  · rw [he,mul_zero,sub_zero]
  obtain ⟨hl,hu⟩ := hn.raw_support he
  rw [mask,gate,flight,normal_smul,axial_plateau hx',transverse_plateau hr hl hu hx,
    one_mul,one_mul,sub_self]

private theorem isotropic_power (n : ℕ) (x : Vel) :
    bracket (sc n (-κ) • x) ^ (-(4:ℝ)) ≤ sc n (4*κ) * bracket x ^ (-(4:ℝ)) := by
  have hk : sc n (-κ) ≤ 1 := sc_le_one _ (by norm_num [κ])
  have h : sc n (-κ) * bracket x ≤ bracket (sc n (-κ) • x) := by
    rw [← sq_le_sq₀ (mul_nonneg (sc_nonneg _ _) (bracket_pos x).le) (bracket_pos _).le,
      mul_pow,bracket_sq,bracket_sq,norm_smul_of_nonneg (sc_nonneg _ _),mul_pow,mul_add,mul_one]
    exact add_le_add_left (by nlinarith [sc_nonneg n (-κ)]) _
  refine (Real.rpow_le_rpow_of_nonpos
    (mul_pos (sc_pos _ _) (bracket_pos x)) h (by norm_num : -(4:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (sc_nonneg _ _) (bracket_pos _).le,sc_rpow]
  congr 2
  ring

private theorem tail_factor {a : ℝ} (ha : sc n (γ/2) ≤ a) :
    a ^ (-(4092:ℝ)) ≤ sc n (-1-4*κ) := by
  have hc := Real.rpow_le_rpow_of_nonpos (sc_pos _ _) ha (by norm_num : -(4092:ℝ) ≤ 0)
  rw [sc_rpow] at hc
  exact hc.trans (sc_le _ (by norm_num [γ,κ]))

private theorem tail_power {x z : Vel}
    (ht : sc n (γ/2) ≤ bracket (transverse z x) ∨ sc n (γ/2) ≤ bracket (sc n (-κ) • x)) :
    jetWeight n x z ≤ sc n (-1) * bracket x ^ (-(4:ℝ)) := by
  have h (u : Vel) : bracket u ^ (-(4092:ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (one_le_bracket u)
      (by norm_num : -(4092:ℝ) ≤ 0)
  have h₁ : bracket (transverse z x) ^ (-(4092:ℝ)) *
      bracket (sc n (-κ) • x) ^ (-(4092:ℝ)) ≤ sc n (-1-4*κ) := by
    rcases ht with ht | ht
    · exact (mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _) (h _)).trans
        (tail_factor ht)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos _).le _) (h _)).trans
      (tail_factor ht)
  have hh := mul_le_mul h₁ (isotropic_power n x)
    (Real.rpow_nonneg (bracket_pos _).le _) (sc_nonneg _ _)
  rw [mul_assoc, ← Real.rpow_add (bracket_pos _), ← mul_assoc (sc n _), sc_mul, sub_add_cancel,
    show -(4092:ℝ) + -4 = -4096 by norm_num] at hh
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by norm_num : -(4096:ℝ) ≤ -4092))
      (Real.rpow_nonneg (bracket_pos _).le _)).trans hh

/-- A nonvanishing first jet of the residual entails isotropic decay
with an extra geometric factor. -/
theorem Ready.residual_decay (hn : Ready S n) (hr : 9 * sc n (γ/2) ≤ sc n γ)
    {L : ℝ} {y w : Vel} (h : residual S n L y w ≠ 0 ∨ dy (residual S n L) y w ≠ 0) :
    jetWeight n (y + L • w) (sc n κ • w) ≤ sc n (-1) * bracket (y + L • w) ^ (-(4:ℝ)) := by
  apply tail_power
  by_contra! h₀
  have he := residual_local_zero hn hr h₀.1 h₀.2
  rcases h with h | h
  · exact h he.eq_of_nhds
  exact h (by rw [dy,he.fderiv_eq,fderiv_zero]; rfl)

/-- Uniform estimates for the residual and its spatial derivative. -/
theorem residual_slope : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    9 * sc n (γ/2) ≤ sc n γ → ∀ L y w,
    |residual S n L y w| ≤ C * sc n (-1) * bracket (y + L • w) ^ (-(4:ℝ)) ∧
    ‖dy (residual S n L) y w‖ ≤ C * sc n (-1) * bracket (y + L • w) ^ (-(4:ℝ)) := by
  obtain ⟨C,hC,h⟩ := mask_slope
  refine ⟨2+C,by positivity,fun {S n} hn hr L y w => ?_⟩
  let D := sc n (-1) * bracket (y + L • w) ^ (-(4:ℝ))
  have hD : 0 ≤ D := mul_nonneg (sc_nonneg _ _) (Real.rpow_nonneg (bracket_pos _).le _)
  by_cases h₀ : residual S n L y w ≠ 0 ∨ dy (residual S n L) y w ≠ 0
  · have ht := hn.residual_decay hr h₀
    have hj := (mul_le_of_le_one_left (jetWeight_pos _ _ _).le
      (sc_le_one n (by norm_num [γ,κ] : γ-κ ≤ 0))).trans ht
    have hu : |raw S n L y w| ≤ D := (hn.signed_value (flight n L y w)).trans hj
    have hd : ‖dy (raw S n L) y w‖ ≤ D := (hn.raw_slope L y w).trans hj
    have hs : |mask n L y w| ≤ 1 := by
      rw [abs_of_nonneg (mask_mem _ _ _ _).1]
      exact (mask_mem _ _ _ _).2
    rw [mul_assoc]
    change _ ≤ (2+C) * D ∧ _ ≤ (2+C) * D
    constructor
    · rw [residual,gated]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hu) hu).trans
        (by nlinarith only [hC,hD])
    · let f := fun y => gated S n L y w
      let g := fun y => raw S n L y w
      have hf : DifferentiableAt ℝ f y := ((hn.gated_sample L).slice w).differentiable (by simp) y
      have hg : DifferentiableAt ℝ g y := ((hn.raw_sample L).slice w).differentiable (by simp) y
      have hm := ((mask_sample n L).slice w).differentiable (by simp) y
      have hs' := (slope_mul hm hg).trans
        (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hs).trans hd)
          (mul_le_mul hu (h n L y w) (norm_nonneg _) hD))
      change ‖fderiv ℝ (f - g) y‖ ≤ _
      rw [fderiv_sub hf hg]
      exact (norm_sub_le _ _).trans ((add_le_add hs' hd).trans_eq (by ring))
  push Not at h₀
  rw [h₀.1,h₀.2,norm_zero,abs_zero,mul_assoc]
  exact ⟨mul_nonneg (by positivity) hD,mul_nonneg (by positivity) hD⟩

end BoltzmannBlowup.Fluid.Pulse
