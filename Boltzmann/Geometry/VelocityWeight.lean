module

public import Boltzmann.Geometry.VelocityExchange

/-!
# Kinetic powers in the velocity-drop region

Section 3, `eq:large` (3.3). The common estimate `kinetic_velocity_drop` applies
to both angular laws. For the non-cutoff law, the Jacobian r/|q|² and
the density together add exactly 3 + 2σ to the degree of the radial tail.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- Constant in the comparison of the kinetic powers on V' < V/2. -/
def kineticDropCoeff (p : ℝ) (l : ℕ) : ℝ := (3 : ℝ) ^ p * 3 ^ l

/-- The part of the velocity weight that is independent of the radial variable. -/
def velocityFactor (p γ : ℝ) (v q : Vel) : ℝ :=
  bracket v ^ γ * bracket (v + q) ^ (-p)

/-- The remaining velocity weight is positive. -/
theorem velocityFactor_pos (p γ : ℝ) (v q : Vel) : 0 < velocityFactor p γ v q :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

private theorem kinetic_drop_algebra {r V V' : ℝ} (hr : 0 < r) (hv : 0 < V) (hv' : 0 < V')
    (p γ : ℝ) (l : ℕ) :
    r ^ γ * ((3 : ℝ) ^ p * r ^ (-p)) * ((3 : ℝ) ^ l * (r / V) ^ l) * (V / V') ^ p =
      kineticDropCoeff p l * (V ^ γ * V' ^ (-p)) * (r / V) ^ (γ + (l : ℝ) - p) := by
  rw [kineticDropCoeff, Real.rpow_sub (by positivity), Real.rpow_add (by positivity),
    Real.rpow_natCast]
  rw [Real.div_rpow hr.le hv.le, Real.div_rpow hr.le hv.le, Real.div_rpow hv.le hv'.le,
    Real.rpow_neg hr.le, Real.rpow_neg hv'.le]
  field_simp

/-- When V' is small, U dominates r and V ≤ 2r. Extract all radial
dependence as a pure power of r/V. -/
theorem kinetic_velocity_drop {p : ℝ} (hp : 0 ≤ p) (γ : ℝ) (l : ℕ) {v z q : Vel}
    (ho : ⟪z - v, q⟫ = 0) (hd : bracket (v + q) < bracket v / 2)
    (hq : ‖q‖ ≤ ‖z - v‖) :
    kinetic p γ l v z * (bracket v / bracket (v + q)) ^ p ≤
      kineticDropCoeff p l * velocityFactor p γ v q *
        (‖z - v‖ / bracket v) ^ (γ + (l : ℝ) - p) := by
  obtain ⟨h₁, _, h₃⟩ := velocity_drop ho hd
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hu := bracket_pos z
  have hr : 0 < ‖z - v‖ := by linarith
  have hU : bracket z ^ (-p) ≤ (3 : ℝ) ^ p * ‖z - v‖ ^ (-p) := by
    rw [Real.rpow_neg hu.le, Real.rpow_neg hr.le, ← div_eq_mul_inv, ← one_div,
      ← Real.div_rpow (by norm_num) hr.le]
    rw [← Real.one_rpow p, ← Real.div_rpow (by norm_num) hu.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_div_iff₀ hu hr).mpr (by linarith)) hp

  have hL : (1 + ‖z - v‖ / bracket v) ^ l ≤ (3 : ℝ) ^ l * (‖z - v‖ / bracket v) ^ l := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h : (1 : ℝ) / 2 ≤ ‖z - v‖ / bracket v :=
      (div_le_div_iff₀ (by norm_num) hv).mpr (by linarith)
    linarith
  rw [velocityFactor, ← kinetic_drop_algebra hr hv hv', kinetic]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hL (by positivity)
      (by positivity)) (by positivity)

/-- Degree appearing after the perpendicular exchange. -/
def degree (p γ σ : ℝ) (l : ℕ) : ℝ := 3 + γ + 2 * σ + (l : ℝ) - p

/-- Constant in the kinetic weight after the perpendicular exchange. -/
def exchangedCoeff (D σ p : ℝ) (l : ℕ) : ℝ :=
  D * (2 : ℝ) ^ (3 + 2 * σ) * kineticDropCoeff p l

/-- Nonnegativity of the coefficient. -/
theorem exchangedCoeff_nonneg {D : ℝ} (hD : 0 ≤ D) (σ p : ℝ) (l : ℕ) :
    0 ≤ exchangedCoeff D σ p l := by
  unfold exchangedCoeff kineticDropCoeff
  positivity


private theorem jacobian_density_eq {r Q V : ℝ} (hr : 0 < r) (hq : 0 < Q) (hv : 0 < V)
    (D σ : ℝ) :
    r / Q ^ 2 * (D * (Q / r) ^ (-1 - 2 * σ)) =
      D * (V / Q) ^ (3 + 2 * σ) * ((r / V) ^ (3 + 2 * σ) / r) := by
  have he : (r / Q) ^ (3 + 2 * σ) = (r / Q) ^ 2 * (Q / r) ^ (-1 - 2 * σ) := by
    rw [show 3 + 2 * σ = 2 + -(-1 - 2 * σ) by ring, Real.rpow_add (by positivity),
      Real.rpow_two, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [← mul_div_assoc, mul_assoc D, ← Real.mul_rpow (by positivity) (by positivity),
    show V / Q * (r / V) = r / Q by field_simp, he]
  field_simp

private theorem jacobian_density_le {r Q V σ D : ℝ} (hr : 0 < r) (hq : V / 2 ≤ Q)
    (hv : 0 < V) (hσ : 0 ≤ σ) (hD : 0 ≤ D) :
    r / Q ^ 2 * (D * (Q / r) ^ (-1 - 2 * σ)) ≤
      D * (2 : ℝ) ^ (3 + 2 * σ) * ((r / V) ^ (3 + 2 * σ) / r) := by
  have hq' : 0 < Q := by linarith
  rw [jacobian_density_eq hr hq' hv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hq').mpr (by linarith))
      (by positivity)) hD) (by positivity)


/-- Kinetic factor after changing the order of perpendicular integration. -/
theorem velocity_exchanged {p σ D : ℝ} (hp : 0 ≤ p) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (γ : ℝ) (l : ℕ) {v z q : Vel}
    (ho : ⟪z - v, q⟫ = 0) (hd : bracket (v + q) < bracket v / 2)
    (hq : ‖q‖ ≤ ‖z - v‖) :
    ‖z - v‖ / ‖q‖ ^ 2 * (D * (‖q‖ / ‖z - v‖) ^ (-1 - 2 * σ)) *
      (kinetic p γ l v z * (bracket v / bracket (v + q)) ^ p) ≤
      exchangedCoeff D σ p l * velocityFactor p γ v q *
        ((‖z - v‖ / bracket v) ^ degree p γ σ l / ‖z - v‖) := by
  have h₁ := (velocity_drop ho hd).1
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hr : 0 < ‖z - v‖ := by linarith
  have hk := kinetic_nonneg p γ l v z
  apply (mul_le_mul (jacobian_density_le hr h₁ hv hσ hD)
    (kinetic_velocity_drop hp γ l ho hd hq) (by positivity) (by positivity)).trans
  rw [exchangedCoeff, show degree p γ σ l = (3 + 2 * σ) + (γ + (l : ℝ) - p) by
    unfold degree; ring, Real.rpow_add (by positivity) (3 + 2 * σ) (γ + (l : ℝ) - p)]
  exact le_of_eq (by ring)


/-- Spatial terms in the plane integral after paying the kinetic powers. -/
def velocityRemainder (b d r t : ℝ) (x v z q : Vel) : ℝ :=
  (2 : ℝ) ^ b * ((r / bracket v) ^ d / r * H t x z ^ (-b)) +
    (12 : ℝ) ^ b * H t x (v + q) ^ (-b) * ((r / bracket v) ^ (d - b) / r)

/-- A second spatial drop buys a factor (V/r)ᵐ after the exchange. -/
theorem velocity_remainder_le {b : ℝ} (hb : 0 ≤ b) (d t : ℝ) (x : Vel) {v z q : Vel}
    (ho : ⟪z - v, q⟫ = 0) (hd : bracket (v + q) < bracket v / 2)
    (hq : ‖q‖ ≤ ‖z - v‖) :
    (‖z - v‖ / bracket v) ^ d / ‖z - v‖ *
      (H t x z ^ (-b) * (H t x v / H t x (v + q)) ^ b) ≤
      velocityRemainder b d ‖z - v‖ t x v z q := by
  obtain ⟨h₁, h₂, _⟩ := velocity_drop ho hd
  have hv := bracket_pos v
  have hr : 0 < ‖z - v‖ := by linarith
  have hh : 0 < H t x (v + q) := bracket_pos _
  have hw := spatial_quotient hb (show 0 ≤ ‖q‖ / ‖z - v‖ by positivity) ho
    (div_mul_cancel₀ _ hr.ne').symm t x
  have hs : (‖q‖ / ‖z - v‖) ^ b ≤ ((2 : ℝ) * (‖z - v‖ / bracket v)⁻¹) ^ b := by
    apply Real.rpow_le_rpow (by positivity) _ hb
    rw [inv_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₂ hr.le
  have hw' := hw.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)) _)
  apply (mul_le_mul_of_nonneg_left hw' (show 0 ≤
    (‖z - v‖ / bracket v) ^ d / ‖z - v‖ by positivity)).trans
  rw [velocityRemainder, show (12 : ℝ) = 6 * 2 by norm_num, Real.mul_rpow (by positivity)
    (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 2),
    Real.inv_rpow (by positivity), Real.rpow_sub (by positivity)]
  exact le_of_eq (by ring)


/-- Pointwise comparison for the polar integrand on its support. -/
theorem velocityPolar_le {D σ p r : ℝ} (hD : 0 ≤ D) (hσ : 0 ≤ σ) (hp : 0 ≤ p)
    (γ : ℝ) (l : ℕ) (t : ℝ) (x : Vel) {v q e : Vel} (hr : 0 < r) (he : ‖e‖ = 1)
    (ho : ⟪v + r • e - v, q⟫ = 0) (hd : bracket (v + q) < bracket v / 2)
    (hq : ‖q‖ ≤ ‖v + r • e - v‖) :
    velocityPolar D σ p γ l t x v q r e ≤ ENNReal.ofReal
      (exchangedCoeff D σ p l * velocityFactor p γ v q *
        velocityRemainder (m p) (degree p γ σ l) r t x v (v + r • e) q) := by
  have hr' : ‖v + r • e - v‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  have hk := velocity_exchanged hp hσ hD γ l ho hd hq
  have hw := velocity_remainder_le (by unfold m; linarith : 0 ≤ m p)
    (degree p γ σ l) t x ho hd hq
  rw [hr'] at hk hw
  have hh : 0 < H t x (v + r • e) := bracket_pos _
  have hh' : 0 < H t x (v + q) := bracket_pos _
  have hh₀ : 0 < H t x v := bracket_pos _
  have hc := exchangedCoeff_nonneg hD σ p l
  have hvf := velocityFactor_pos p γ v q

  rw [velocityPolar, velocityDensity, velocityTerm, ite_eq_left ⟨hd, hq, ho⟩,
    norm_smul, Real.norm_of_nonneg hr.le, he, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul
      (by positivity), ← ENNReal.ofReal_mul (by positivity), gainWeight, ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
  rw [mul_assoc (exchangedCoeff _ _ _ _ * _)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

end Boltzmann.Geometry
