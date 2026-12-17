module

public import Boltzmann.Geometry.RadialTail

/-!
# Interpolation in the exchanged radial variable

Section 3, `eq:large`. When the spatial quotient is bounded the radial
integral is split according to whether ur is smaller than X/8. On the
smaller region the spatial bracket controls X. On the larger region we
extract exactly the two powers of u for the planar Jacobian. Both
estimates retain the same factor X^(η−2) (uV)^(-η).

Equation (3.3) (`eq:large`). See `Geometry.radial_interpolation` and
`Geometry.radialGain_le_E`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Factor common to the radial and planar estimates. -/
def radialGain (η X u V : ℝ) : ℝ := X ^ (η - 2) * (u * V) ^ (-η)

/-- Constant from enlarging the large-radius region. -/
def outerCoeff (η d : ℝ) : ℝ := (2 : ℝ) ^ (η - d) * (8 : ℝ) ^ (2 - η)

private theorem ratio_power {η r V u : ℝ} (hr : 0 < r) (hv : 0 < V)
    (hu : η = 0 ∨ 0 < u) :
    (r / V) ^ η = (u * r) ^ η * (u * V) ^ (-η) := by
  rcases hu with hu|hu
  · simp [hu]
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by positivity)
    (by positivity), mul_div_mul_left _ _ hu.ne']

private theorem radial_small {r V u X K b d η : ℝ} (hb : 2 ≤ b) (hη : 0 ≤ η)
    (hr : 0 < r) (hv : 0 < V) (hu₀ : 0 ≤ u) (hu : η = 0 ∨ 0 < u)
    (hx : 1 ≤ X) (hk : 1 ≤ K) (hX : X ≤ K + 3 * (u * r))
    (hr' : 8 * (u * r) ≤ X) :
    (r / V) ^ d / r * K ^ (-b) ≤
      (2 : ℝ) ^ b * radialGain η X u V * ((r / V) ^ (d - η) / r) := by
  have hx' : 0 < X := by linarith
  have hk' : 0 < K := by linarith
  have hK : K ^ (-b) ≤ (2 : ℝ) ^ b * X ^ (-(2 : ℝ)) := by
    calc
      _ ≤ X ^ (-b) * (2 : ℝ) ^ b := by
        rw [Real.rpow_neg hx'.le, Real.rpow_neg hk'.le, mul_comm, ← div_eq_mul_inv,
          ← Real.div_rpow (by positivity) hx'.le, ← one_div, ← Real.one_rpow b,
          ← Real.div_rpow (by norm_num) hk'.le]
        exact Real.rpow_le_rpow (by positivity) ((div_le_div_iff₀ hk' hx').mpr
          (by linarith)) (by linarith)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)

  have h₁ : (r / V) ^ d ≤ (r / V) ^ (d - η) * (X ^ η * (u * V) ^ (-η)) := by
    have he : (r / V) ^ d = (r / V) ^ (d - η) * (r / V) ^ η := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel]
    rw [he, ratio_power hr hv hu]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by linarith) hη) (by positivity)
  apply (mul_le_mul (div_le_div_of_nonneg_right h₁ hr.le) hK (by positivity)
    (by positivity)).trans
  rw [radialGain, sub_eq_add_neg η 2, Real.rpow_add hx']
  exact le_of_eq (by ring)

private theorem radial_large {r V u X K d η : ℝ} (hd : d < η) (hη : η < 1)
    (hr : 0 < r) (hv : 0 < V) (hu₀ : 0 ≤ u)
    (hx : 1 ≤ X) (hk : 1 ≤ K) (hv' : V / 2 ≤ r)
    (hr' : X ≤ 8 * (u * r)) (b : ℝ) :
    (r / V) ^ d / r * K ^ (-b) ≤
      outerCoeff η d * radialGain η X u V * (r * (u ^ 2 * K ^ (-b))) := by
  have hx' : 0 < X := by linarith
  have hk' : 0 < K := by linarith
  have hu : 0 < u := lt_of_le_of_ne hu₀ (fun e => by rw [← e, zero_mul] at hr'; linarith)
  have h₀ : (r / V) ^ (d - η) ≤ (2 : ℝ) ^ (η - d) := by
    rw [← neg_sub η, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hr).mpr (by linarith)) (by linarith)
  have h₁ : (u * r) ^ (η - 2) ≤ (8 : ℝ) ^ (2 - η) * X ^ (η - 2) := by
    rw [← neg_sub 2, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hx'.le, ← one_div, ← Real.one_rpow (2 - η),
      ← Real.div_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      ((div_le_div_iff₀ (by positivity) hx').mpr (by linarith)) (by linarith)

  calc
    _ = ((r / V) ^ (d - η) * (u * r) ^ (η - 2)) *
        ((u * V) ^ (-η) * (r * (u ^ 2 * K ^ (-b)))) := by
      have he : (r / V) ^ d = (r / V) ^ (d - η) * (r / V) ^ η := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel]
      rw [he, ratio_power (η := η) hr hv (Or.inr hu), Real.rpow_sub (by positivity) η 2, Real.rpow_two]
      field_simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul h₀ h₁ (by positivity) (by positivity))
        (show 0 ≤ (u * V) ^ (-η) * (r * (u ^ 2 * K ^ (-b))) by positivity)).trans
      unfold outerCoeff radialGain
      exact le_of_eq (by ring)

/-- The radial integral is bounded by a decaying tail and a plane integral. -/
theorem radial_interpolation {r b d η t : ℝ} {v z : Vel} (hb : 2 ≤ b) (hd : d < η)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ht : η = 0 ∨ t ≠ 1)
    (hr : ‖z - v‖ = r) (hv : bracket v / 2 ≤ r) (x : Vel) :
    (r / bracket v) ^ d / r * H t x z ^ (-b) ≤
      (2 : ℝ) ^ b * radialGain η (bracket x) |1 - t| (bracket v) *
        ((r / bracket v) ^ (d - η) / r) +
      outerCoeff η d * radialGain η (bracket x) |1 - t| (bracket v) *
        (r * (|1 - t| ^ 2 * H t x z ^ (-b))) := by
  have hv' := bracket_pos v
  have hx' := bracket_pos x
  have hk' : 0 < H t x z := bracket_pos _
  have hr' : 0 < r := by linarith
  have hu := abs_nonneg (1 - t)
  have hG : 0 ≤ radialGain η (bracket x) |1 - t| (bracket v) := by
    unfold radialGain
    positivity
  have hK : 1 ≤ H t x z := one_le_bracket _
  have hC : 0 < outerCoeff η d := by unfold outerCoeff; positivity
  rcases le_total (8 * (|1 - t| * r)) (bracket x) with h|h
  · have hz : ‖z‖ ≤ 3 * r := by
      have h₀ := norm_add_le (z - v) v
      rw [sub_add_cancel, hr] at h₀
      linarith [norm_le_bracket v]
    have hX : bracket x ≤ H t x z + 3 * (|1 - t| * r) := by
      apply (bracket_sub x ((1 - t) • z)).trans
      rw [norm_smul, Real.norm_eq_abs, H, Y]
      linarith [mul_le_mul_of_nonneg_left hz hu]
    exact le_add_of_le_of_nonneg (radial_small hb hη₀ hr' hv' hu
      (ht.imp_right fun h => abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))
      (one_le_bracket _) hK hX h) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (radial_large hd hη hr' hv' hu (one_le_bracket _) hK hv h b)


/-- The residual singularity in uV is controlled by the line weight E. -/
theorem radialGain_le_E {γ η : ℝ} (hγ : γ ≤ 1) (hη : η < 1) (hη₀ : 0 ≤ η)
    (t : ℝ) (x v : Vel) :
    bracket v ^ γ * radialGain η (bracket x) |1 - t| (bracket v) ≤ 4 * E η t x v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  have hu : 0 ≤ |1 - t| * bracket v := by positivity
  have hγ' := (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hγ).trans_eq (Real.rpow_one _)
  unfold radialGain
  apply (mul_le_mul_of_nonneg_right hγ' (by positivity)).trans
  rcases le_total (|1 - t| * bracket v) 1 with h|h
  · have hX := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x)
      (show η - 2 ≤ 0 by linarith)
    have h₁ := (mul_le_of_le_one_left (show 0 ≤ (|1 - t| * bracket v) ^ (-η)
      by positivity) hX).trans (singular_power_le_P hη hu h)
    linarith [mul_le_mul_of_nonneg_left h₁ hv.le, velocity_le_E η t x v]
  · have h₁ := Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hη₀)
    rw [← mul_assoc]
    apply (mul_le_of_le_one_right (by positivity) h₁).trans
    linarith [one_le_E η t x v, spatial_le_E η t x v]

end Boltzmann.Geometry
