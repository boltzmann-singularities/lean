module

public import Boltzmann.Geometry.Basic
public import Boltzmann.Geometry.Time
public import Boltzmann.Data.Analytic

/-!
# Coercive primitive on free lines

Section 3 (Lemma 2 (`lem:geometry`), `eq:phi`). We use the paper's weight `E`
and primitive `phi`. Instead of choosing radial and tangential bases, the
proof splits the derivative into a nonnegative Cauchy–Schwarz remainder
and a radial contribution. We obtain an explicit constant (1 - η) / 2
in the lower bound `phi_transport`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff

/-- The characteristic weight in the non-cutoff case. -/
def E (η : ℝ) : Gas := fun t x v =>
  1 + bracket v * bracket x ^ (η - 2) + P η |1 - t| +
    bracket v * P η (|1 - t| * bracket v)

/-- The position-dependent part of the primitive in `eq:phi`. -/
def phiSpace (η : ℝ) (x v : Vel) : ℝ :=
  ⟪x, v⟫ / (bracket x * bracket v) * (1 - bracket x ^ (η - 1) / 2)

/-- The bounded primitive from `eq:phi`. -/
def phi (η : ℝ) : Gas := fun t x v =>
  4 + t + phiSpace η x v + F η (t - 1) + F η ((t - 1) * bracket v)

/-- Lower bound for the weight. -/
theorem one_le_E (η t : ℝ) (x v : Vel) : 1 ≤ E η t x v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  unfold E
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (P_nonneg _ (abs_nonneg _)))).trans
      (le_add_of_nonneg_right (mul_nonneg hv.le (P_nonneg _ (by positivity))))

/-- When k ≥ 1 we take η = 0 and E is bounded by a multiple of V. -/
theorem E_zero_le (t : ℝ) (x v : Vel) : E 0 t x v ≤ 4 * bracket v := by
  have hv := bracket_pos v
  have hx : bracket x ^ ((0 : ℝ) - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)
  unfold E
  linarith only [one_le_bracket v, mul_le_mul_of_nonneg_left hx hv.le,
    P_zero_le_one (abs_nonneg (1 - t)),
    mul_le_mul_of_nonneg_left (P_zero_le_one (show 0 ≤ |1 - t| * bracket v by positivity)) hv.le]

/-- Spatial factor of the bounded primitive. -/
theorem abs_phiSpace_le {η : ℝ} (hη : η < 1) (x v : Vel) :
    |phiSpace η x v| ≤ 1 := by
  have hx := bracket_pos x
  have hv := bracket_pos v
  have hc : |⟪x, v⟫| ≤ bracket x * bracket v :=
    (abs_real_inner_le_norm x v).trans (mul_le_mul (norm_le_bracket _) (norm_le_bracket _)
      (norm_nonneg _) hx.le)
  have hr : bracket x ^ (η - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  rw [phiSpace, abs_mul, abs_div, abs_of_pos (mul_pos hx hv)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ hc (by positivity))).trans ?_
  exact abs_le.mpr ⟨by linarith, by linarith [Real.rpow_nonneg hx.le (η - 1)]⟩

/-- Explicit uniform bounds on the primitive including both endpoints. -/
theorem phi_bounds {η t : ℝ} (hη : η < 1) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    1 ≤ phi η t x v ∧ phi η t x v ≤ 9 := by
  have h₁ := abs_le.mp (abs_phiSpace_le hη x v)
  have h₂ := abs_le.mp (abs_F_le_one η (t - 1))
  have h₃ := abs_le.mp (abs_F_le_one η ((t - 1) * bracket v))
  unfold phi
  constructor <;> linarith only [ht.1, ht.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- Derivative of a bracket along any differentiable curve. -/
theorem hasDerivAt_bracket {f : ℝ → Vel} {v : Vel} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => bracket (f r)) (⟪f t, v⟫ / bracket (f t)) t := by
  have h := (hf.norm_sq.const_add 1).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold bracket
  ring

/-- Derivative of the spatial factor along a free characteristic. -/
def phiSpaceSlope (η : ℝ) (x v : Vel) : ℝ :=
  ((‖v‖ ^ 2 - (⟪x, v⟫ / bracket x) ^ 2) * (1 - bracket x ^ (η - 1) / 2) +
    (⟪x, v⟫ / bracket x) ^ 2 * ((1 - η) * bracket x ^ (η - 1) / 2)) /
      (bracket x * bracket v)

/-- Formula for the transport derivative of the spatial factor. -/
theorem hasDerivAt_phiSpace (η t : ℝ) (y v : Vel) :
    HasDerivAt (fun r : ℝ => phiSpace η (y + r • v) v) (phiSpaceSlope η (y + t • v) v) t := by
  have hp : HasDerivAt (fun r : ℝ => y + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  have hi : HasDerivAt (fun r : ℝ => ⟪y + r • v, v⟫) (‖v‖ ^ 2) t := by
    simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using
      hp.inner ℝ (hasDerivAt_const t v)
  have hx := bracket_pos (y + t • v)
  have hv := bracket_pos v
  have hX := hasDerivAt_bracket hp
  have hf := hi.div (hX.mul_const (bracket v)) (by dsimp; positivity)
  have hg := ((hX.rpow_const (p := η - 1) (Or.inl hx.ne')).div_const 2).const_sub 1
  convert hf.mul hg using 1
  · rfl
  unfold phiSpaceSlope
  simp only [Pi.div_apply]
  rw [Real.rpow_sub_one hx.ne' (η - 1)]
  field_simp
  ring

/-- Lower bound on the spatial derivative by its radial coefficient. -/
theorem phiSpaceSlope_lower {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (x v : Vel) :
    (1 - η) / 2 * (‖v‖ ^ 2 / bracket v) * bracket x ^ (η - 2) ≤
      phiSpaceSlope η x v := by
  have hx := bracket_pos x
  have hv := bracket_pos v
  have hr : bracket x ^ (η - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  have hB : (1 - η) * bracket x ^ (η - 1) / 2 ≤ 1 - bracket x ^ (η - 1) / 2 := by
    linarith only [hr, mul_nonneg hη₀ (Real.rpow_nonneg hx.le (η - 1))]
  have hC : |⟪x, v⟫ / bracket x| ≤ ‖v‖ := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx, mul_comm]
    exact (abs_real_inner_le_norm x v).trans
      (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
  have hD : 0 ≤ ‖v‖ ^ 2 - (⟪x, v⟫ / bracket x) ^ 2 := by
    simpa using sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hC 2)
  calc
    _ = (‖v‖ ^ 2 * ((1 - η) * bracket x ^ (η - 1) / 2)) / (bracket x * bracket v) := by
      rw [show η - 2 = η - 1 - 1 by ring, Real.rpow_sub_one hx.ne' (η - 1)]
      field_simp
    _ ≤ _ := by
      unfold phiSpaceSlope
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hB hD]

/-- The linear term t supplies the part not controlled by the speed squared. -/
theorem one_add_phiSpaceSlope_lower {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (x v : Vel) :
    (1 - η) / 2 * (1 + bracket v * bracket x ^ (η - 2)) ≤ 1 + phiSpaceSlope η x v := by
  have hv := bracket_pos v
  have hX : bracket x ^ (η - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  have hM : (1 - η) / 2 * (1 + bracket x ^ (η - 2) / bracket v) ≤ 1 := by
    have hS : bracket x ^ (η - 2) / bracket v ≤ 1 :=
      (div_le_one hv).mpr (hX.trans (one_le_bracket _))
    linarith only [hη₀, mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hη.le)]
  have hV : bracket v = 1 / bracket v + ‖v‖ ^ 2 / bracket v := by
    rw [← add_div, ← bracket_sq]
    field_simp
  rw [hV, add_mul, one_div, inv_mul_eq_div]
  linarith only [hM, phiSpaceSlope_lower hη₀ hη x v]

/-- Exact derivative of the primitive along the characteristic issuing from y. -/
theorem hasDerivAt_phi {t : ℝ} (ht : t ≠ 1) (η : ℝ) (y v : Vel) :
    HasDerivAt (fun r : ℝ => phi η r (y + r • v) v)
      (1 + phiSpaceSlope η (y + t • v) v + (1 - η) * P η |1 - t| +
        (1 - η) * P η (|1 - t| * bracket v) * bracket v) t := by
  have h := hasDerivAt_F_scaled η (show (0 : ℝ) < 1 by norm_num) ht
  simp only [mul_one] at h
  exact ((((hasDerivAt_id' t).const_add 4).add (hasDerivAt_phiSpace η t y v)).add h).add
    (hasDerivAt_F_scaled η (bracket_pos v) ht)

/-- Lower bound for the transport derivative, including in the singular case. -/
theorem phi_transport {η t : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (ht : t ≠ 1) (y v : Vel) :
    (1 - η) / 2 * E η t (y + t • v) v ≤
      deriv (fun r : ℝ => phi η r (y + r • v) v) t := by
  rw [(hasDerivAt_phi ht η y v).deriv, E]
  have hv := bracket_pos v
  have hpos := sub_nonneg.mpr hη.le
  have h₁ := mul_nonneg hpos (P_nonneg η (abs_nonneg (1 - t)))
  have h₂ := mul_nonneg (mul_nonneg hpos
    (P_nonneg η (show 0 ≤ |1 - t| * bracket v by positivity))) hv.le
  linarith only [one_add_phiSpaceSlope_lower hη₀ hη (y + t • v) v, h₁, h₂]

/-- Analyticity of the smooth part of the primitive along characteristics. -/
theorem phiSpace_line_contDiff (η : ℝ) (y v : Vel) :
    ContDiff ℝ ω (fun t : ℝ => 4 + t + phiSpace η (y + t • v) v) := by
  have hx : ContDiff ℝ ω (fun t : ℝ => y + t • v) := by fun_prop
  have hg := (hx.inner ℝ (contDiff_const (c := v))).div
    ((bracket_contDiff.comp hx).mul (contDiff_const (c := bracket v)))
    (fun t => (mul_pos (bracket_pos _) (bracket_pos _)).ne')
  have hr : ContDiff ℝ ω (fun t : ℝ => 1 - bracket (y + t • v) ^ (η - 1) / 2) :=
    contDiff_const.sub (((bracket_rpow_contDiff (η - 1)).comp hx).div_const 2)
  exact (contDiff_const.add contDiff_id).add (hg.mul hr)

/-- Absolute continuity on every free line, also through the focus. -/
theorem phi_ac {η : ℝ} (hη : η < 1) (y v : Vel) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => phi η t (y + t • v) v) 0 2 := by
  have hg := ((phiSpace_line_contDiff η y v).of_le (by simp : (1 : WithTop ℕ∞) ≤ ω))
    |>.contDiffOn (s := uIcc 0 2) |>.absolutelyContinuousOnInterval
  exact (hg.add (ac_F_shift hη)).add (ac_F_scaled hη (bracket_pos v))

/-- Measurability of E along free lines. -/
theorem measurable_E_line (η : ℝ) (y v : Vel) :
    Measurable (fun t : ℝ => E η t (y + t • v) v) := by
  unfold E P bracket
  fun_prop

/-- Comparison by an integrable derivative, away from a null singleton. -/
theorem E_line_ae_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (y v : Vel) :
    (fun t : ℝ => E η t (y + t • v) v) ≤ᵐ[volume]
      (fun t => (2 / (1 - η)) * deriv (fun r : ℝ => phi η r (y + r • v) v) t) := by
  have h : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [h] with t ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith only [phi_transport hη₀ hη ht y v]

/-- E is integrable along every free characteristic, at the focus included. -/
theorem E_line_integrable {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (y v : Vel) :
    IntervalIntegrable (fun t : ℝ => E η t (y + t • v) v) volume 0 2 := by
  have h := (phi_ac hη y v).intervalIntegrable_deriv.const_mul (2 / (1 - η))
  refine h.mono_fun' (measurable_E_line η y v).aestronglyMeasurable ?_
  apply ae_restrict_of_ae
  filter_upwards [E_line_ae_le hη₀ hη y v] with t ht
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_E η t _ _))]
  exact ht

/-- The uniform characteristic integral in `lem:geometry`, with explicit constant. -/
theorem E_line_integral_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (y v : Vel) :
    (∫ t in (0 : ℝ)..2, E η t (y + t • v) v) ≤ 16 / (1 - η) := by
  have hac := phi_ac hη y v
  have h := intervalIntegral.integral_mono_ae (by norm_num : (0 : ℝ) ≤ 2)
    (E_line_integrable hη₀ hη y v) (hac.intervalIntegrable_deriv.const_mul (2 / (1 - η)))
    (E_line_ae_le hη₀ hη y v)
  rw [intervalIntegral.integral_const_mul, hac.integral_deriv_eq_sub] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
  have h₁ := (phi_bounds hη (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 2) (y + (0 : ℝ) • v) v).1
  have h₂ := (phi_bounds hη (by norm_num : (2 : ℝ) ∈ Icc (0 : ℝ) 2) (y + (2 : ℝ) • v) v).2
  linarith only [h₁, h₂]

end Boltzmann.Geometry
