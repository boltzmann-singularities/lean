module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Frozen
public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Error

/-!
# The signed density increments

§6.2, `eq:diff`. Transported signed packets consist of the original lift and its
Gaussian error. Multiplying their response bound by the velocity Jacobian
leaves one inverse power of the packet speed. This pays for the spatial
modulus and a summable tail.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Signed

private theorem weightSix_le_one (K : ℝ) (z y : Vel) : weightSix K z y ≤ 1 := by
  have h (x : Vel) : bracket x^(-(6:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos _).le _) (h _)).trans (h _)

private theorem small_change {f : Vel → ℝ} {D : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, |f y| ≤ D ∧ ‖fderiv ℝ f y‖ ≤ D) (x y : Vel) :
    |f x - f y| ≤ 2 * D * modulus ‖x-y‖ := by
  have hd := (abs_nonneg _).trans (h x).1
  refine interpolate (by positivity) (norm_nonneg _) (by norm_num) (by norm_num) ?_ ?_
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h x).1 (h y).1)
  exact (variation_le hf (fun z => (h z).2) x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable {P : Packet} {n : ℕ} {D : ℝ}

private theorem bare_change (h : Allowance P (speed n) D) (y u z : Vel) :
    |scaledLift P (speed n) u z - scaledLift P (speed n) (y + u) z| ≤
      2 * D * modulus ‖y‖ := by
  let f := fun x => scaledLift P (speed n) x z
  have hf : ContDiff ℝ ∞ f := (scaledLift_smooth h.threshold).comp
    (show ContDiff ℝ ∞ (fun x : Vel => (x,z)) by fun_prop)
  have hu (x : Vel) : |f x| ≤ D ∧ ‖fderiv ℝ f x‖ ≤ D := by
    have ht := h.scaled_bounds x z
    have hw := mul_le_of_le_one_right h.nonneg (weightSix_le_one (speed n) z x)
    exact ⟨ht.1.trans hw, ht.2.trans hw⟩
  have he := small_change hf hu u (y + u)
  rw [show u - (y + u) = -y by abel, norm_neg] at he
  exact he

private theorem remainder_change (h : Allowance P (speed n) D) (s : ℝ) (y w : Vel) :
    |remainder P n (speed n) s 0 w - remainder P n (speed n) s y w| ≤
      2 * (4 * D) * modulus ‖y‖ := by
  let f := fun x => remainder P n (speed n) s x w
  have hf : ContDiff ℝ ∞ f := (remainder_sample h.threshold n s).slice w
  have hu (x : Vel) : |f x| ≤ 4 * D ∧ ‖fderiv ℝ f x‖ ≤ 4 * D := by
    have ht := h.remainder_bounds n s x w
    have hh : radius n * speed n ≤ 1 :=
      (mul_le_mul_of_nonneg_left (speed_le_axialScale n) (radius_pos n).le).trans
        (radius_mul_axialScale n)
    have hk : radius n ^ 2 * speed n ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (radius_pos n).le (speed_pos n).le) hh
    have hd := h.nonneg
    have hw := mul_le_of_le_one_right (show 0 ≤ 4 * radius n ^ 2 * speed n ^ 2 * D
      by positivity) (weight_le_one (speed n) (speed n • w) (x + s • (speed n • w)))
    have hc := hw.trans (mul_le_mul_of_nonneg_right (by linarith only [hk] :
      4 * radius n ^ 2 * speed n ^ 2 ≤ 4) hd)
    exact ⟨ht.1.trans hc, ht.2.trans hc⟩
  have he := small_change hf hu 0 y
  rw [zero_sub, norm_neg] at he
  exact he

variable {S : Packets}

/-- The signed density with the normalising velocity Jacobian included. -/
def signedSample (S : Packets) (n : ℕ) (s : ℝ) (y w : Vel) : ℝ :=
  speed n ^ 3 * signedPart S n (y + s • (speed n • w), speed n • w)

private theorem split (S : Packets) (n : ℕ) (s : ℝ) (y w : Vel) :
    signedSample S n s y w =
      (speed n)⁻¹ * (scaledLift (S.P n) (speed n) (y + s • (speed n • w)) (speed n • w) +
        remainder (S.P n) n (speed n) s y w) := by
  have hk := speed_pos n
  unfold signedSample signedPart remainder difference increment scaledLift
  field_simp
  ring

/-- The contribution of every signed increment is bounded by a summable
geometric rate times the spatial modulus. -/
theorem signed_variation (h : Allowance (S.P n) (speed n) (sc n (1/256)))
    (s : ℝ) (x w : Vel) :
    |signedSample S n s 0 w - signedSample S n s (sc n 1 • x) w| ≤
      10 * modulus ‖x‖ * freezeRate n := by
  rw [split, split, ← mul_sub, zero_add, add_sub_add_comm, abs_mul,
    abs_of_pos (inv_pos.mpr (speed_pos n))]
  have hb := bare_change h (sc n 1 • x) (s • (speed n • w)) (speed n • w)
  have hr := remainder_change h s (sc n 1 • x) w
  have hh := (abs_add_le _ _).trans (add_le_add hb hr)
  rw [norm_smul_of_nonneg (sc_nonneg _ _), modulus_scale _ _ (norm_nonneg x)] at hh
  have hs : (speed n)⁻¹ * sc n (1/256) * sc n (1/120) ≤ freezeRate n := by
    rw [speed, sc_inv, sc_mul, sc_mul, freezeRate]
    exact sc_le _ (by norm_num [speedPower])
  have hm := modulus_nonneg (norm_nonneg x)
  refine (mul_le_mul_of_nonneg_left hh (inv_pos.mpr (speed_pos n)).le).trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10 * modulus ‖x‖))

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
