module

public import BoltzmannBlowup.Fluid.Pulse.Residual
public import BoltzmannBlowup.Fluid.Pulse.Decay
public import BoltzmannBlowup.Fluid.Pulse.SingleMoments

/-!
# Velocity averaging of the signed cutoff error

In `eq:free`, short flights leave the spatial weight essentially
unchanged. For long flights the velocity integral gains the inverse
cube of the length by a change of variables. This bound is uniform
up to the focusing time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- A finite constant for the long-flight integral. -/
def flightMass : ℝ := ∫ x : Vel, bracket x ^ (-(4:ℝ))

/-- Positivity estimate for the integrable majorant. -/
theorem flightMass_nonneg : 0 ≤ flightMass :=
  integral_nonneg fun _ => Real.rpow_nonneg (bracket_pos _).le _

/-- Cost of both the short and long flight regimes. -/
def flightCost : ℝ := 4^4 * (16 * Real.pi * 4 * 4^2) + 16^3 * flightMass

/-- Nonnegativity of the flight constant. -/
theorem flightCost_nonneg : 0 ≤ flightCost := by
  have h := flightMass_nonneg
  unfold flightCost
  positivity

private theorem short_flight {L : ℝ} {y w : Vel} (hL : 0 ≤ L)
    (hl : 16*L ≤ bracket y) (hw : ‖w‖ ≤ 4) :
    bracket (y + L • w) ^ (-(4:ℝ)) ≤ 4^4 * spatialDecay y := by
  have h₁ := norm_sub_le (y + L • w) (L • w)
  rw [add_sub_cancel_right,norm_smul_of_nonneg hL] at h₁
  have hb := bracket_pos y
  have h : bracket y / 4 ≤ bracket (y + L • w) := by
    linarith only [h₁,hl,bracket_le y,one_le_bracket (y + L • w),norm_le_bracket (y + L • w),
      mul_le_mul_of_nonneg_left hw hL]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num : -(4:ℝ) ≤ 0)).trans ?_
  rw [Real.div_rpow hb.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    Real.rpow_ofNat,div_inv_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by norm_num)) (by positivity)

private theorem long_flight {L : ℝ} {y : Vel} (hl : bracket y ≤ 16*L) :
    (L^3)⁻¹ ≤ 16^3 * spatialDecay y := by
  have hb := bracket_pos y
  have h : bracket y / 16 ≤ L := by linarith only [hl]
  have hh := inv_anti₀ (by positivity : 0 < (bracket y / 16)^3)
    (pow_le_pow_left₀ (by positivity) h 3)
  refine hh.trans ?_
  rw [div_pow,inv_div,div_eq_mul_inv,← Real.rpow_ofNat (bracket y),← Real.rpow_neg hb.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by norm_num)) (by positivity)

/-- Spatial decay after integrating a translated isotropic tail. -/
theorem average_flight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → Vel → E} {L C : ℝ} {y : Vel} (hL : 0 ≤ L) (hC : 0 ≤ C) (hf : Sample f)
    (h : ∀ w, ‖f y w‖ ≤ C * bracket (y + L • w) ^ (-(4:ℝ))) :
    ‖average f y‖ ≤ C * flightCost * spatialDecay y := by
  have hp : 0 ≤ spatialDecay y := Real.rpow_nonneg (bracket_pos y).le _
  have hm := flightMass_nonneg
  rcases le_total (16*L) (bracket y) with hl | hl
  · have h₁ (w : Vel) : ‖f y w‖ ≤ C * (4^4 * spatialDecay y) := by
      by_cases hw : f y w = 0
      · rw [hw,norm_zero]; positivity
      exact (h w).trans (mul_le_mul_of_nonneg_left (short_flight hL hl (hf.bound y w hw)) hC)
    have h₂ (w : Vel) (hw : f y w ≠ 0) : ‖w‖ ≤ 4 ∧ ‖Lift.transverse 0 w‖ ≤ 4 :=
      ⟨hf.bound y w hw,(transverse_le _ _).trans (hf.bound y w hw)⟩
    refine (integral_tube (by norm_num) (by norm_num) 0 h₁ h₂).trans ?_
    rw [flightCost,mul_add,add_mul]
    exact (le_add_of_nonneg_right (by positivity)).trans' (by ring_nf; exact le_rfl)
  · have hl' : 0 < L := by linarith only [bracket_pos y,hl]
    let g := fun x : Vel => bracket x ^ (-(4:ℝ))
    have hg : Integrable g := integrable_power (by norm_num)
    have hi := ((hg.comp_add_left y).comp_smul hl'.ne').const_mul C
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans ?_
    rw [integral_const_mul,integral_scale hl' (fun z => g (y+z)),integral_add_left_eq_self,
      smul_eq_mul]
    change C * ((L^3)⁻¹ * flightMass) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (long_flight hl) hm) hC).trans ?_
    rw [flightCost,mul_add,add_mul]
    exact (le_add_of_nonneg_left (by positivity)).trans' (by ring_nf; exact le_rfl)

/-- Uniform estimate of the averaged signed error before the velocity factor. -/
theorem residual_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Packets} {n}, Ready S n →
    9 * sc n (γ/2) ≤ sc n γ → ∀ L, 0 ≤ L →
    MemX (average (weighted (residual S n L))) ∧
    xNorm (average (weighted (residual S n L))) ≤ C * sc n (-1) := by
  obtain ⟨C,hC,h⟩ := residual_slope
  have hf := flightCost_nonneg
  have hs := spatialCost_nonneg
  refine ⟨C * 4 * flightCost * spatialCost,by positivity,fun {S n} hn hr L hL => ?_⟩
  have hs' := sc_pos n (-1)
  have hm := hn.residual_sample L
  have h₁ := hm.weighted_sample
  have he : C * 4 * flightCost * spatialCost * sc n (-1) =
      ((C * sc n (-1) * 4) * flightCost) * spatialCost := by ring
  rw [he]
  refine xNorm_decay (by positivity) h₁.average_smooth fun y => ?_
  rw [h₁.average_derivative]
  constructor
  · refine average_flight hL (by positivity) h₁ fun w => ?_
    by_cases hw : weighted (residual S n L) y w = 0
    · have hp := bracket_pos (y + L • w)
      rw [hw,norm_zero]
      positivity
    rw [weighted_norm]
    exact (mul_le_mul (h hn hr L y w).1 (h₁.bound y w hw) (norm_nonneg _)
      ((abs_nonneg _).trans (h hn hr L y w).1)).trans_eq (mul_right_comm _ _ _)
  · refine average_flight hL (by positivity) h₁.derivative fun w => ?_
    by_cases hw : dy (weighted (residual S n L)) y w = 0
    · have hp := bracket_pos (y + L • w)
      rw [hw,norm_zero]
      positivity
    refine (hm.weighted_derivative y w).trans ?_
    exact (mul_le_mul (h hn hr L y w).2 (h₁.derivative.bound y w hw) (norm_nonneg _)
      ((norm_nonneg _).trans (h hn hr L y w).2)).trans_eq (mul_right_comm _ _ _)

/-- A summable signed current error once the initial shell is large enough. -/
theorem cutoff_norm (S : Packets) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ L, 0 ≤ L →
    MemX (cutoffCurrent S n L) ∧ xNorm (cutoffCurrent S n L) ≤ C * sc n (κ-1) := by
  obtain ⟨C,hC,h⟩ := residual_norm
  refine ⟨C,hC,?_⟩
  filter_upwards [S.eventually_ready,eventually_mul_sc_le
    (by norm_num [γ] : γ/2 < γ) 9] with n hn hr L hL
  obtain ⟨hm,hu⟩ := h hn hr L hL
  rw [cutoffCurrent]
  refine ⟨hm.smul _,?_⟩
  rw [xNorm_smul _ hm,abs_of_pos (sc_pos _ _)]
  refine (mul_le_mul_of_nonneg_left hu (sc_nonneg n κ)).trans_eq ?_
  rw [mul_left_comm,sc_mul,sub_eq_add_neg]

end BoltzmannBlowup.Fluid.Pulse
