module

public import Boltzmann.Geometry.LargeDefs

/-!
# Integration of kinetic majorants

This common estimate serves the cutoff proof of `lem:geometry` and
the spatial-drop term in `eq:large` for non-cutoff kernels. We use a
positive number B with B ≥ 1. In the middle region, the angular or time
integral supplies a factor bounded by (16 B + 2 U) / V. We will take
B to be E, V or 1, according to the estimate.

Lemma 2 (`lem:geometry`). See `Geometry.kinetic_pointwise` and `Geometry.kinetic_estimate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Set Filter Metric
open scoped ENNReal

/-- The kinetic integrand on the unit ball. -/
theorem kinetic_near {p γ : ℝ} (hp : 0 ≤ p) (l : ℕ) (v z : Vel) (hr : ‖z - v‖ < 1) :
    kinetic p γ l v z ≤ (2 : ℝ) ^ l * localKernel γ (z - v) := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  have hU : bracket z ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  have hA : (1 + ‖z - v‖ / bracket v) ^ l ≤ (2 : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by
      linarith only [(div_le_one hv).mpr (hr.le.trans (one_le_bracket v))]) l
  rw [kinetic, localKernel, indicator_of_mem (mem_ball_zero_iff.mpr hr), mul_comm ((2 : ℝ) ^ l)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) hU) hA
    (by positivity) (by positivity)

/-- In the middle region the factor (16 B + 2 U) / V compensates for the
growth of the relative speed. -/
theorem kinetic_middle {p γ B : ℝ} (hγ : γ ≤ 1) (hB : 1 ≤ B) (l : ℕ) (v z : Vel)
    (hr : 1 ≤ ‖z - v‖) (hr' : ‖z - v‖ ≤ 4 * bracket v) :
    kinetic p γ l v z * ((16 * B + 2 * bracket z) / bracket v) ≤
      64 * (5 : ℝ) ^ l * (B * bracket z ^ (-p) + bracket z ^ (-(p - 1))) := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  have hγ' := ((Real.rpow_le_rpow_of_exponent_le hr hγ).trans_eq (Real.rpow_one _)).trans hr'
  have hA : (1 + ‖z - v‖ / bracket v) ^ l ≤ (5 : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by linarith only [(div_le_iff₀ hv).mpr hr']) l
  have he : bracket z ^ (-(p - 1)) = bracket z ^ (-p) * bracket z := by
    rw [show -(p - 1) = -p + 1 by ring, Real.rpow_add hu, Real.rpow_one]
  rw [kinetic, he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hγ' (Real.rpow_nonneg hu.le (-p))) hA
    (by positivity) (by positivity)) (by positivity)).trans ?_
  field_simp
  nlinarith only [hu]

/-- The far kinetic integrand reduces to an integrable bracket tail. -/
theorem kinetic_far {p γ : ℝ} (hp : 0 ≤ p) (l : ℕ) (v z : Vel)
    (ha : 3 < p - γ - (l : ℝ)) (hr : 4 * bracket v ≤ ‖z - v‖) :
    kinetic p γ l v z ≤
      farCoeff p l * (2 : ℝ) ^ (p - γ - (l : ℝ)) * bracket (z - v) ^ (-(p - γ - (l : ℝ))) := by
  have hf := ordinary_far_power (γ := γ) l hp le_rfl 1 0 v z hr
  have hK : H 1 0 z = 1 := by simp [H, Y, bracket]
  rw [ordinary, ← lossWeight_eq, lossWeight, hK, Real.one_rpow, mul_one, mul_zero,
    Real.rpow_zero, add_zero, mul_one, show γ + (l : ℝ) - p = -(p - γ - (l : ℝ)) by ring] at hf
  have h₀ := kinetic_nonneg p γ l v z
  have h₁ : 1 ≤ ‖z - v‖ := by linarith [one_le_bracket v]
  refine le_trans (b := farCoeff p l * ‖z - v‖ ^ (-(p - γ - (l : ℝ)))) (by linarith) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inverse_power_le_bracket (by linarith) h₁)
    (by unfold farCoeff; positivity)

/-- Sum of explicit near, middle and far majorants. -/
def kineticMajorant (p γ B : ℝ) (l : ℕ) (v z : Vel) : ℝ :=
  (2 : ℝ) ^ l * localKernel γ (z - v) +
  64 * (5 : ℝ) ^ l * (B * bracket z ^ (-p) + bracket z ^ (-(p - 1))) +
  farCoeff p l * (2 : ℝ) ^ (p - γ - (l : ℝ)) * bracket (z - v) ^ (-(p - γ - (l : ℝ)))

/-- Integral coefficient for the kinetic majorant. -/
def kineticCoeff (p γ : ℝ) (l : ℕ) : ℝ :=
  (2 : ℝ) ^ l * (∫ h, localKernel γ h) +
  64 * (5 : ℝ) ^ l * (tailMass p + tailMass (p - 1)) +
  farCoeff p l * (2 : ℝ) ^ (p - γ - (l : ℝ)) * tailMass (p - γ - (l : ℝ))

/-- The kinetic coefficient is nonnegative. -/
theorem kineticCoeff_nonneg (p γ : ℝ) (l : ℕ) : 0 ≤ kineticCoeff p γ l := by
  have h₁ : 0 ≤ ∫ h, localKernel γ h := integral_nonneg (localKernel_nonneg γ)
  have h₂ := tailMass_nonneg p
  have h₃ := tailMass_nonneg (p - 1)
  have h₄ := tailMass_nonneg (p - γ - (l : ℝ))
  unfold kineticCoeff farCoeff
  positivity

/-- The kinetic majorant is integrable with a uniform bound. -/
theorem kinetic_majorant_bound {p γ B : ℝ} {l : ℕ} (hp : 5 < p) (hγ : -3 < γ)
    (ha : 3 < p - γ - (l : ℝ)) (hB : 1 ≤ B) (v : Vel) :
    IntegralBound (kineticMajorant p γ B l v) (kineticCoeff p γ l * B) volume := by
  have h₀ := (local_bound hγ v).const_mul (show 0 ≤ (2 : ℝ) ^ l by positivity)
  have h₁ := h₀.trans (le_mul_of_one_le_right
    (h₀.nonneg fun z => mul_nonneg (by positivity) (localKernel_nonneg _ _)) hB)
  have hT (a : ℝ) (h : 3 < a) :
      IntegralBound (fun z : Vel => bracket z ^ (-a)) (tailMass a) volume :=
    ⟨integrable_bracket_rpow_neg h, le_rfl⟩
  have h₂ := (((hT p (by linarith)).const_mul (zero_le_one.trans hB)).add
    (hT (p - 1) (by linarith))).trans (show B * tailMass p + tailMass (p - 1) ≤
      (tailMass p + tailMass (p - 1)) * B by
        linarith only [le_mul_of_one_le_right (tailMass_nonneg (p - 1)) hB])
  have h₂' := (h₂.const_mul (show 0 ≤ 64 * (5 : ℝ) ^ l by positivity)).trans
    (le_of_eq (mul_assoc _ _ _).symm)
  have h₃ := (bracket_tail_bound ha v).const_mul (show 0 ≤
    farCoeff p l * (2 : ℝ) ^ (p - γ - (l : ℝ)) by unfold farCoeff; positivity)
  have h₃' := h₃.trans (le_mul_of_one_le_right (h₃.nonneg fun z => by
    have := bracket_pos (z - v)
    unfold farCoeff
    positivity) hB)
  rw [kineticCoeff, add_mul, add_mul]
  exact (h₁.add h₂').add h₃'

/-- A pointwise reduction allowing either the elementary kinetic bound
or the improved one on the middle region. -/
theorem kinetic_pointwise {p γ B C : ℝ} {l : ℕ} {v z : Vel} {W₀ : ℝ≥0∞}
    (hp : 5 < p) (hγ : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ)) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h₀ : W₀ ≤ ENNReal.ofReal (C * kinetic p γ l v z))
    (h₁ : W₀ ≤ ENNReal.ofReal
      (C * (kinetic p γ l v z * ((16 * B + 2 * bracket z) / bracket v)))) :
    W₀ ≤ ENNReal.ofReal (C * kineticMajorant p γ B l v z) := by
  have hU := bracket_pos z
  have hR := bracket_pos (z - v)
  have hk := localKernel_nonneg γ (z - v)
  have hf : 0 ≤ farCoeff p l := by unfold farCoeff; positivity
  have hp₀ : 0 ≤ p := by linarith
  unfold kineticMajorant
  rcases le_or_gt (4 * bracket v) ‖z - v‖ with hr|hr
  · exact h₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_of_le (by positivity) (kinetic_far hp₀ l v z ha hr)) hC))
  rcases lt_or_ge ‖z - v‖ 1 with hr'|hr'
  · exact h₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (kinetic_near hp₀ l v z hr')
        (by positivity)) (by positivity)) hC))
  exact h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
      (kinetic_middle hγ hB l v z hr' hr.le)) (by positivity)) hC))

/-- Uniform kinetic integral. This form is useful when an angular or a
time integration has already been carried out at each partner velocity. -/
theorem kinetic_estimate {p γ B C : ℝ} {l : ℕ} {v : Vel} {F : Vel → ℝ≥0∞}
    (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ))
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h₀ : ∀ z, F z ≤ ENNReal.ofReal (C * kinetic p γ l v z))
    (h₁ : ∀ z, F z ≤ ENNReal.ofReal
      (C * (kinetic p γ l v z * ((16 * B + 2 * bracket z) / bracket v)))) :
    (∫⁻ z, F z) ≤ ENNReal.ofReal (C * (kineticCoeff p γ l * B)) := by
  have h := (kinetic_majorant_bound hp hγ ha hB v).const_mul hC
  refine (lintegral_mono fun z => kinetic_pointwise hp hγ' ha hB hC (h₀ z) (h₁ z)).trans ?_
  exact h.lintegral fun z => by
    have hU := bracket_pos z
    have hR := bracket_pos (z - v)
    have hk := localKernel_nonneg γ (z - v)
    unfold kineticMajorant farCoeff
    positivity

end Boltzmann.Geometry
