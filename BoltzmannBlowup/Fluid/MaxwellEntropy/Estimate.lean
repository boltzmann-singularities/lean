module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Density

/-!
# Quadratic error in the initial entropy

In `sec:conclude`, the density and thermal contributions to the
entropy are quadratic in εaψ. The factor n in front of the kinetic
energy only contributes an error of order ε|a| after rescaling.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

private theorem log_lower {s : ℝ} (hs : 0 < s) :
    s - 1 ≤ s * Real.log s := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)) hs.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hs.ne'] at h
  linarith only [h]

private theorem number_error {s : ℝ} (hs : 0 < s) :
    0 ≤ s * Real.log s - s + 1 ∧ s * Real.log s - s + 1 ≤ (s-1)^2 := by
  constructor
  · linarith only [log_lower hs]
  · linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) hs.le]

private theorem thermal_error {s : ℝ} (hs : 1/2 ≤ s) :
    0 ≤ s - 1 - Real.log s ∧ s - 1 - Real.log s ≤ 2 * (s-1)^2 := by
  have hs' : 0 < s := by linarith
  have h := Real.log_le_sub_one_of_pos hs'
  refine ⟨sub_nonneg.mpr h,?_⟩
  linarith only [log_lower hs',
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]

/-- Density and temperature are coupled with opposite perturbations. -/
theorem entropyDensity_error {z : ℝ} (hz : |z| ≤ 1/2) (w : Vel) :
    |entropyDensity (1-z) w (1+z) - ‖w‖^2/2| ≤ 6*z^2 + |z| * ‖w‖^2/2 := by
  obtain ⟨hm,hp⟩ := abs_le.mp hz
  have hn : 0 < 1-z := by linarith
  have hb : 1-z ≤ 3/2 := by linarith
  obtain ⟨hn₀,hn₁⟩ := number_error hn
  obtain ⟨ht₀,ht₁⟩ := thermal_error (s := 1+z) (by linarith)
  have hs := mul_le_mul_of_nonneg_left ht₁ hn.le
  have hk := mul_le_mul_of_nonneg_right hb (sq_nonneg z)
  have hq := mul_nonneg hn.le ht₀
  have hu := mul_le_mul_of_nonneg_right (le_abs_self z) (sq_nonneg ‖w‖)
  have hd := mul_le_mul_of_nonneg_right (neg_le_abs z) (sq_nonneg ‖w‖)
  rw [entropyDensity,abs_le]
  constructor
  · linarith only [hn₀,hq,hu,sq_nonneg z]
  · linarith only [hn₁,hs,hk,hd,sq_nonneg z]

/-- The spatial coefficient in an integrable bound for the scaled error. -/
def entropyWeight (u : Vel) (q : ℝ) : ℝ := 6*q^2 + |q| * ‖u‖^2/2

/-- A common spatial majorant for the full scaled entropy error. -/
theorem entropyDensity_scaled {ε a q : ℝ} (he : 0 < ε) (hq : |ε * (a*q)| ≤ 1/2)
    (u : Vel) :
    |(ε^2)⁻¹ * entropyDensity (1-ε*(a*q)) (ε • u) (1+ε*(a*q)) - ‖u‖^2/2| ≤
      (a^2 + ε * |a|) * entropyWeight u q := by
  have h := entropyDensity_error hq (ε • u)
  rw [norm_smul,Real.norm_of_nonneg he.le,abs_mul ε,abs_of_pos he,abs_mul] at h
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  rw [← abs_of_pos (pow_pos he 2),← abs_mul,abs_of_pos (pow_pos he 2),
    mul_sub,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 he.ne'),one_mul]
  rw [show (ε * ‖u‖)^2/2 = ε^2 * (‖u‖^2/2) by ring] at h
  unfold entropyWeight
  linarith only [h,show 0 ≤ ε^2 * (a^2 * (|q| * ‖u‖^2)) by positivity,
    show 0 ≤ ε^3 * |a| * q^2 by positivity]

end BoltzmannBlowup.Fluid.Thermal
