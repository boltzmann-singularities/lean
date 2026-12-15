module

public import BoltzmannBlowup.Fluid.Pulse.Frozen

/-!
# Small spatial differences of the two remainders

For `eq:diff`, freezing the axial factor has an error controlled by
the inverse packet length. The signed lift varies on the finer scale
but has smaller amplitude. In both cases interpolation with the uniform
bound gives a Hölder estimate of exponent 1/120.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {n : ℕ} {S : Packets}

/-- The small spatial modulus used for both error terms. -/
def modulus (r : ℝ) := r ^ ((1:ℝ)/120)

/-- Nonnegative modulus for a distance. -/
theorem modulus_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ modulus r := Real.rpow_nonneg hr _

/-- Rescaling the modulus by a shell power. -/
theorem modulus_scale (n : ℕ) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    modulus (sc n a * r) = sc n (a / 120) * modulus r := by
  rw [modulus,modulus,Real.mul_rpow (sc_nonneg _ _) hr,sc_rpow,mul_one_div]

private theorem axial_variation : ∃ C : ℝ, 0 < C ∧ ∀ n L y w,
    |mask n L y w - frozen n L y w| ≤ C * modulus (sc n (-β) * ‖y‖) := by
  obtain ⟨C,hC,h⟩ := longitudinal_slope
  refine ⟨1+C,by positivity,fun n L y w => ?_⟩
  rw [mask_eq,frozen,← sub_mul,abs_mul,abs_of_nonneg (lateral_mem _ _ _).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (lateral_mem _ _ _).2).trans ?_
  refine interpolate (by positivity) (mul_nonneg (sc_nonneg _ _) (norm_nonneg _))
    (by norm_num) (by norm_num) ?_ ?_
  · rw [abs_le]
    have h₀ (x : Vel) : 0 ≤ longitudinal n x := axial.nonneg
    have h₁ (x : Vel) : longitudinal n x ≤ 1 := axial.le_one
    constructor <;> linarith only [h₁ (y + L • w),h₀ (L • w),h₀ (y + L • w),h₁ (L • w),hC]
  have hu := variation_le (longitudinal_smooth n) (h n) (y + L • w) (L • w)
  rw [add_sub_cancel_right,mul_assoc] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sc_nonneg _ _) (norm_nonneg _)))

private theorem signed_variation : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ L y w, |gated S n L 0 w - gated S n L y w| ≤ C * sc n (γ-κ) * modulus ‖y‖ := by
  obtain ⟨C,hC,h⟩ := gated_slope
  refine ⟨2+C,by positivity,fun {S n} hn L y w => ?_⟩
  have hs := sc_pos n (γ-κ)
  refine interpolate (by positivity) (norm_nonneg _) (by norm_num) (by norm_num) ?_ ?_
  · refine (abs_sub _ _).trans
      ((add_le_add (hn.gated_value L 0 w) (hn.gated_value L y w)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hs.le
  have hu := variation_le ((hn.gated_sample L).slice w) (fun z => h hn L z w) 0 y
  rw [zero_sub,norm_neg] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hs.le) (norm_nonneg _))

private theorem average_difference {f g : Vel → Vel → ℝ} (hf : Sample f) (hg : Sample g)
    {x y : Vel} {C : ℝ} (h : ∀ w, |f x w - g y w| ≤ C) :
    |average f x - average g y| ≤ C * (1024 * Real.pi) := by
  let F := fun w => f x w - g y w
  have hf' (w : Vel) (hw : F w ≠ 0) : ‖w‖ ≤ 4 := by
    by_cases hx : f x w = 0
    · exact hg.bound y w (fun hy => hw (by unfold F; rw [hx,hy,sub_zero]))
    exact hf.bound x w hx
  have hu (w : Vel) : ‖F w‖ ≤ C := by rw [Real.norm_eq_abs]; exact h w
  have hs (w : Vel) (hw : F w ≠ 0) : ‖w‖ ≤ 4 ∧ ‖Lift.transverse 0 w‖ ≤ 4 :=
    ⟨hf' w hw,(transverse_le _ _).trans (hf' w hw)⟩
  rw [average,average,← integral_sub (hf.integrable _) (hg.integrable _),← Real.norm_eq_abs]
  exact (integral_tube (by norm_num) (by norm_num) 0 hu hs).trans_eq (by ring)

/-- A common geometric decay factor after interpolation. -/
def freezeRate (n : ℕ) := sc n (-(1:ℝ)/8192)

/-- The new rate remains summable. -/
theorem freezeRate_sum : Summable freezeRate := summable_sc (by norm_num)

/-- Positivity of the rate. -/
theorem freezeRate_pos (n : ℕ) : 0 < freezeRate n := sc_pos _ _

/-- Integrated cost of freezing the longitudinal factor of the positive mass. -/
theorem frozen_error : ∃ C : ℝ, 0 < C ∧ ∀ n L x,
    sc n (-(densityPower true)) *
      |average (mask n L) (sc n 1 • x) - average (frozen n L) (sc n 1 • x)| ≤
      C * modulus ‖x‖ * freezeRate n := by
  obtain ⟨C,hC,h⟩ := axial_variation
  refine ⟨C * (1024 * Real.pi),by positivity,fun n L x => ?_⟩
  have hu := average_difference (mask_sample n L) (frozen_sample n L)
    (h n L (sc n 1 • x))
  rw [norm_smul_of_nonneg (sc_nonneg _ _),← mul_assoc (sc n _),sc_mul,
    modulus_scale _ _ (norm_nonneg x)] at hu
  have hh : sc n (-(densityPower true)) * sc n ((-β+1)/120) ≤ freezeRate n := by
    rw [sc_mul,freezeRate]
    exact sc_le _ (by norm_num [densityPower,β])
  have hm := modulus_nonneg (norm_nonneg x)
  refine (mul_le_mul_of_nonneg_left hu (sc_nonneg _ _)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * (1024*Real.pi) * modulus ‖x‖))

/-- Integrated spatial increment of the signed term. -/
theorem signed_error : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n → ∀ L x,
    |average (gated S n L) 0 - average (gated S n L) (sc n 1 • x)| ≤
      C * modulus ‖x‖ * freezeRate n := by
  obtain ⟨C,hC,h⟩ := signed_variation
  refine ⟨C * (1024 * Real.pi),by positivity,fun {S n} hn L x => ?_⟩
  have hu := average_difference (hn.gated_sample L) (hn.gated_sample L)
    (h hn L (sc n 1 • x))
  rw [norm_smul_of_nonneg (sc_nonneg _ _),modulus_scale _ _ (norm_nonneg x)] at hu
  have hh : sc n (γ-κ) * sc n (1/120) ≤ freezeRate n := by
    rw [sc_mul,freezeRate]
    exact sc_le _ (by norm_num [γ,κ])
  have hm := modulus_nonneg (norm_nonneg x)
  refine hu.trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * (1024*Real.pi) * modulus ‖x‖))

end BoltzmannBlowup.Fluid.Pulse
