module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale

/-!
# Positivity of the Gaussian pulse

For (3.4), `eq:pulse`, the angular factor in the signed packet is
bounded by the one in the correction. Its extra inverse speed factor
absorbs the subpower constants uniformly for both choices of density.
The comparison is given by `dominates` and `lower`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

/-- The axial component has magnitude at most the Euclidean length. -/
theorem abs_axial (z y : Vel) : |axial z y| ≤ ‖y‖ := by
  by_cases hz : z = 0
  · simp [hz, axial]
  have hn := norm_pos_iff.mpr hz
  rw [axial, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact abs_real_inner_le_norm y z

/-- The axial weight of (3.4) decays no faster than the radial
weight of the lift at the prescribed speed. -/
theorem scaled_axial (n : ℕ) (z y : Vel) :
    |axial z y / axialScale n| ≤ ‖(speed n)⁻¹ • y‖ := by
  have hp := speed_pos n
  rw [abs_div, abs_of_pos (axialScale_pos n), norm_smul_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  exact div_le_div₀ (norm_nonneg _) (abs_axial z y) hp (speed_le_axialScale n)

/-- The transverse and radial weights of order 24 dominate the shape
in the direction required to absorb the signed lift. -/
theorem lift_shape (n : ℕ) (y z : Vel) :
    bracket (transverse z y) ^ (-(24:ℝ)) *
      bracket ((speed n)⁻¹ • y) ^ (-(24:ℝ)) ≤ shape n y z := by
  have he (x : Vel) : bracket x ^ (-(24:ℝ)) = ((1 + ‖x‖^2)^12)⁻¹ := by
    rw [Real.rpow_neg (bracket_pos x).le, Real.rpow_ofNat, bracket,
      show 24 = 2*12 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he, he, shape]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀
    (by positivity) (add_le_add_right (sq_le_sq.mpr (by simpa only [abs_norm] using scaled_axial n z y)) _) 12)

/-- The absolute size of each fixed derivative of a signed packet,
with any prescribed positive power loss. -/
theorem signed_bound {S : Packets} (hS : Slow S) {η : ℝ} (hη : 0 < η) (j L : ℕ) :
    ∀ᶠ n in atTop, ∀ y z : Vel,
      ‖iteratedFDeriv ℝ j ((S.P n).A (speed n)) (y,z)‖ ≤
        sc n (η-4*speedPower) * bracket (transverse z y)^(-(L:ℝ)) *
          bracket ((speed n)⁻¹ • y)^(-(L:ℝ)) := by
  filter_upwards [hS j L η hη, S.admissible] with n hn hK
  have hk := hK.trans (show sc n κ ≤ speed n from sc_le _ (by norm_num [κ,speedPower]))
  have hc : ((S.P n).bound j L).choose ≤ sc n η :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  intro y z
  have he : sc n (η-4*speedPower) = sc n η * speed n ^ (-4:ℝ) := by
    rw [speed, sc_rpow, sc_mul]
    congr 1
    ring
  rw [he]
  refine (((S.P n).bound j L).choose_spec.2 _ hk y z).trans ?_
  have hb := bracket_pos (transverse z y)
  have hb' := bracket_pos ((speed n)⁻¹ • y)
  have hp := speed_pos n
  gcongr


/-- Nonnegativity of the algebraic correction. -/
theorem correction_nonneg (d : ℝ) (n : ℕ) (p : Phase) : 0 ≤ correction d n p := by
  have hp := speed_pos n
  have hr := sc_nonneg n (-d)
  have hw := ζ_nonneg (‖p.2‖ / speed n)
  unfold correction shape
  positivity

/-- The full Gaussian correction has nonnegative values. -/
theorem positivePart_nonneg (d : ℝ) (n : ℕ) (p : Phase) : 0 ≤ positivePart d n p :=
  mul_nonneg (Real.exp_pos _).le (correction_nonneg d n p)

/-- The signed packet takes up at most half of the positive correction
at each point of all sufficiently late shells. -/
theorem dominates {S : Packets} (hS : Slow S) {d : ℝ} (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ y z : Vel, |(S.P n).A (speed n) (y,z)| ≤ correction d n (y,z) / 2 := by
  have hl : (1:ℝ)/256-4*speedPower < -d + -(speedPower*3) := by
    unfold speedPower
    linarith
  filter_upwards [signed_bound hS (by norm_num : (0:ℝ) < 1/256) 0 24,
    eventually_mul_sc_le hl 2, S.admissible] with n hu hn hk
  have hK := hk.trans (show sc n κ ≤ speed n from sc_le _ (by norm_num [κ,speedPower]))
  intro y z
  by_cases ha : (S.P n).A (speed n) (y,z) = 0
  · rw [ha, abs_zero]
    exact div_nonneg (correction_nonneg _ _ _) (by norm_num)
  obtain ⟨h₁, h₂⟩ := (S.P n).support _ hK _ _ ha
  have hp := speed_pos n
  have hz := ζ_one ((le_div_iff₀ hp).2 (by simpa using h₁)) ((div_le_iff₀ hp).2 h₂)
  have hx := hu y z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hx
  norm_num only [Nat.cast_ofNat] at hx
  rw [correction, hz, mul_one]
  rw [mul_assoc] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left (lift_shape n y z) (sc_nonneg _ _)).trans ?_)
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold shape; positivity)
  rw [speed, sc_pow, sc_inv, sc_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  norm_num only [Nat.cast_ofNat]
  rwa [mul_comm]

/-- Positive lower comparison after the common Gaussian multiplier. -/
theorem lower {S : Packets} (hS : Slow S) {d : ℝ} (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ p : Phase, positivePart d n p / 2 ≤ profile S d n p := by
  filter_upwards [dominates hS hd] with n h
  rintro ⟨y,z⟩
  have h₁ := (abs_le.mp (h y z)).1
  have hg : 0 < gaussian n y := Real.exp_pos _
  simp only [profile, positivePart, signedPart]
  linarith [mul_le_mul_of_nonneg_left h₁ hg.le]

end BoltzmannBlowup.Fluid.GaussianPulse
