module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Main

/-!
# Decay of the Gaussian density outside its focusing window

§6.2, `eq:diff`. At the spatial centre the translated profile keeps the full axial
weight. Multiplying by the ratio of travel to axial length costs a bounded
factor, which gives a geometric high-shell bound for the concentrating
branch of `eq:pulse`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Paired

variable {S : Packets} {n : ℕ} {d L : ℝ}

private theorem center_unit (n : ℕ) (L : ℝ) (w : Vel) :
    kernel n L 0 w ≤ 1 := by
  rw [at_center]
  exact (mul_le_of_le_one_right (ζ_nonneg _) ((le_abs_self _).trans
    (factor_abs_le_one _ _))).trans (ζ_le_one _)

private theorem center_travel (n : ℕ) (hL : 0 ≤ L) (w : Vel) :
    L / axialScale n * kernel n L 0 w ≤ 2 := by
  by_cases hw : kernel n L 0 w = 0
  · rw [hw,mul_zero]
    norm_num
  have hw' := (kernel_range hw).1
  rw [at_center]
  let a := L * ‖w‖ / axialScale n
  let ρ := radius n * axialScale n
  have hB := axialScale_pos n
  have h : L / axialScale n ≤ 2 * a := by
    unfold a
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hw',hL]) hB.le
  have ha : 0 ≤ a := by unfold a; positivity
  have he : 0 ≤ factor ρ a := by unfold factor; positivity
  have hx : a * factor ρ a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (factor_bound ρ a)) ha).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul, Real.norm_eq_abs, sq_abs]
    exact le_trans (show a ≤ 1+a^2 from by nlinarith [sq_nonneg (a-1)])
      (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
  have hu := mul_le_mul h (mul_le_of_le_one_left he (ζ_le_one ‖w‖))
    (mul_nonneg (ζ_nonneg _) he) (by positivity)
  exact hu.trans (by linarith only [hx])

private theorem center_bound (hn : (S.P n).K₀ ≤ speed n)
    (hp : ∀ p : Phase, positivePart d n p / 2 ≤ profile S d n p ∧
      profile S d n p ≤ 2 * positivePart d n p)
    {a C s : ℝ} (ha : 0 ≤ a) (hc : ∀ w, a * kernel n (s * speed n) 0 w ≤ C) :
    a * |massAt (profile S d n) s 0| ≤ 2048 * Real.pi * C * sc n (-d) := by
  let f := fun w => a * scaled S d n s 0 w
  have he : a * |massAt (profile S d n) s 0| = ‖∫ w, f w‖ := by
    unfold f scaled
    rw [integral_const_mul, integral_const_mul, Density.mass_normalized, Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul a, abs_of_nonneg ha]
    rfl
  have hs (w : Vel) (hw : f w ≠ 0) : ‖w‖ ≤ 4 ∧ ‖transverse 0 w‖ ≤ 4 := by
    have h := (Density.sample_good hn d s).bound 0 w
      (right_ne_zero_of_mul (right_ne_zero_of_mul hw))
    exact ⟨h,(Pulse.transverse_le _ _).trans h⟩
  have hb (w : Vel) : ‖f w‖ ≤ 2 * sc n (-d) * C := by
    have hk := speed_pos n
    let p : Phase := (0 + s • (speed n • w),speed n • w)
    have hp₀ : 0 ≤ profile S d n p :=
      (div_nonneg (positivePart_nonneg _ _ _) (by norm_num)).trans (hp _).1
    change ‖a * (speed n ^ 3 * profile S d n p)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp p).2 (by positivity)) ha).trans ?_
    unfold p
    rw [kernel_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc w)
      (mul_nonneg (by norm_num) (sc_nonneg _ _)))
    exact le_of_eq (by field_simp)
  rw [he]
  exact (integral_tube (by norm_num) (by norm_num) 0 hb hs).trans_eq (by ring)

/-- Uniform and time-weighted upper estimates for the mass at zero.
The second estimate is useful on shells that have flown further than one
axial length. -/
theorem flight_bounds (hS : Slow S) (hd : d ≤ 1/128) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ T : ℝ, ∀ t < T,
      |massAt (profile S d n) (clock T t n) 0| ≤ C * sc n (-d) ∧
      (T-t) * |massAt (profile S d n) (clock T t n) 0| ≤
        C * sc n (-((371:ℝ)/192+d)) := by
  refine ⟨4096 * Real.pi,by positivity,?_⟩
  filter_upwards [profile_control hS hd,admissible S] with n hp hn T t ht
  let L := clock T t n * speed n
  have hl : 0 < L := mul_pos (clock_pos ht n) (speed_pos n)
  constructor
  · have hu := center_bound hn hp zero_le_one (C := 1) (s := clock T t n)
      (fun w => by rw [one_mul]; exact center_unit n L w)
    rw [one_mul,mul_one] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_pos]) (sc_nonneg _ _))
  have hu := center_bound hn hp (div_pos hl (axialScale_pos _)).le (center_travel n hl.le)
  have he : L / axialScale n = (T-t) * sc n (371/192) := by
    unfold L
    rw [clock,speed,axialScale,mul_comm (sc n _),mul_assoc,
      mul_div_assoc,sc_mul,sc_div]
    norm_num [speedPower,β]
  rw [he,mul_right_comm] at hu
  rw [← le_div_iff₀ (sc_pos _ _)] at hu
  refine hu.trans_eq ?_
  rw [mul_div_assoc,sc_div,show -d - (371:ℝ)/192 = -(371/192+d) by ring]
  ring

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
