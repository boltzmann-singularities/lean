module

public import Boltzmann.Geometry.Ordinary

/-!
# Spatial decay along a free line

Section 3, Lemma 2 (`lem:geometry`), cutoff case of `eq:large`.
The estimate `lineKernel_integral` follows by projection onto the direction of
the line. The condition `LineControl` records the bound needed both for
pointwise estimates and for integration along the characteristic.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

/-- One-dimensional Japanese bracket raised to a negative power. -/
def lineTail (b t : ℝ) : ℝ := Real.sqrt (1 + ‖t‖ ^ 2) ^ (-b)

/-- Integral of the tail in one dimension. -/
def lineMass (b : ℝ) : ℝ := ∫ t, lineTail b t

/-- Convergence for b > 1. -/
theorem integrable_lineTail {b : ℝ} (hb : 1 < b) : Integrable (lineTail b) := by
  have hdim : (Module.finrank ℝ ℝ : ℝ) < b := by simpa using hb
  refine (integrable_rpow_neg_one_add_norm_sq hdim).congr (Eventually.of_forall fun t => ?_)
  exact Real.rpow_div_two_eq_sqrt _ (by positivity)

/-- Nonnegativity of the one-dimensional mass. -/
theorem lineMass_nonneg (b : ℝ) : 0 ≤ lineMass b :=
  integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- Change of variables on the projected free line. -/
theorem lineTail_integral {b r : ℝ} (hb : 1 < b) (hr : 0 < r) (a : ℝ) :
    (∫⁻ t : ℝ, ENNReal.ofReal (lineTail b (a - r * t))) = ENNReal.ofReal (lineMass b / r) := by
  have hi : Integrable (fun t : ℝ => lineTail b (a - r • t)) :=
    (integrable_comp_smul_iff volume (fun t => lineTail b (a - t)) hr.ne').mpr
      ((integrable_lineTail hb).comp_sub_left a)
  change (∫⁻ t : ℝ, ENNReal.ofReal (lineTail b (a - r • t))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
    Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    Measure.integral_comp_smul volume (fun t => lineTail b (a - t)) r,
    integral_sub_left_eq_self (lineTail b), Module.finrank_self, pow_one, abs_inv,
    abs_of_pos hr, smul_eq_mul, lineMass, div_eq_inv_mul]

/-- The spatial weight along a free line with relative velocity h. -/
def lineKernel (b : ℝ) (y h : Vel) (t : ℝ) : ℝ := bracket (y + (1 - t) • h) ^ (-b)

/-- Measurability in the time variable. -/
theorem measurable_lineKernel (b : ℝ) (y h : Vel) : Measurable (lineKernel b y h) := by
  unfold lineKernel bracket
  fun_prop

/-- The spatial weight never exceeds one for b nonnegative. -/
theorem lineKernel_le_one {b : ℝ} (hb : 0 ≤ b) (y h : Vel) (t : ℝ) :
    lineKernel b y h t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hb)


/-- Projection onto the direction of motion, with its scalar translation. -/
theorem lineKernel_projection {b : ℝ} (hb : 0 ≤ b) (y : Vel) {h : Vel} (hh : h ≠ 0) (t : ℝ) :
    lineKernel b y h t ≤ lineTail b (⟪‖h‖⁻¹ • h, y⟫ + ‖h‖ - ‖h‖ * t) := by
  have hr := norm_pos_iff.mpr hh
  have hu : ‖‖h‖⁻¹ • h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hr.ne']
  have hp : ⟪‖h‖⁻¹ • h, y⟫ + ‖h‖ - ‖h‖ * t =
      ⟪‖h‖⁻¹ • h, y + (1 - t) • h⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_left h h,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  unfold lineTail lineKernel bracket
  rw [hp]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])

/-- A nonconstant free line gains the inverse of its relative speed. -/
theorem lineKernel_integral {b : ℝ} (hb : 1 < b) (y : Vel) {h : Vel} (hh : h ≠ 0) :
    (∫⁻ t, ENNReal.ofReal (lineKernel b y h t)) ≤ ENNReal.ofReal (lineMass b / ‖h‖) := by
  rw [← lineTail_integral hb (norm_pos_iff.mpr hh) (⟪‖h‖⁻¹ • h, y⟫ + ‖h‖)]
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (lineKernel_projection (by linarith) y hh t)


/-- Time integral with the factor ρᵇ that occurs in the gain estimate. -/
def lineIntegral (ν : Measure ℝ) (b ρ : ℝ) (y h : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ ^ b) * ∫⁻ t, ENNReal.ofReal (lineKernel b y h t) ∂ν

/-- Time estimates for relative velocities ρr. The time measure is Lebesgue on
the slab for the line estimate and a point mass for the pointwise estimate. -/
structure LineControl (ν : Measure ℝ) (b V B M : ℝ) : Prop where
  /-- Uniform bound. -/
  uniform : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ y h, lineIntegral ν b ρ y h ≤ ENNReal.ofReal M
  /-- Additional decay if the relative speed is at least V/2 before scaling by ρ. -/
  decay : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ y h, ρ * (V / 2) ≤ ‖h‖ →
    lineIntegral ν b ρ y h ≤ ENNReal.ofReal (M * (2 * B / V))

/-- The bound at one point of a characteristic. -/
theorem lineControl_dirac {b V : ℝ} (hb : 0 ≤ b) (hV : 0 < V) (t : ℝ) :
    LineControl (Measure.dirac t) b V V 1 := by
  have hu (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (y h : Vel) :
      lineIntegral (Measure.dirac t) b ρ y h ≤ ENNReal.ofReal 1 := by
    rw [lineIntegral, lintegral_dirac' t (measurable_lineKernel _ _ _).ennreal_ofReal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.1.le _)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (Real.rpow_nonneg hρ.1.le _)
      (lineKernel_le_one hb _ _ _)).trans (Real.rpow_le_one hρ.1.le hρ.2 hb))
  refine ⟨hu, fun ρ hρ y h _ => (hu ρ hρ y h).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [one_mul, mul_div_cancel_right₀ _ hV.ne']
  norm_num


/-- Integration on the entire slab. The constant is independent of both speeds. -/
theorem lineControl_slab {b V : ℝ} (hb : 1 < b) (hV : 0 < V) :
    LineControl (volume.restrict (Icc (0 : ℝ) 2)) b V 1 (2 + lineMass b) := by
  have hm := lineMass_nonneg b
  constructor
  · intro ρ hρ y h
    have hr := hρ.1
    have h₁ : (∫⁻ t in Icc (0 : ℝ) 2, ENNReal.ofReal (lineKernel b y h t)) ≤
        ENNReal.ofReal 2 := by
      apply le_trans (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) 2))
        (fun t => ENNReal.ofReal_le_one.mpr (lineKernel_le_one (by linarith : 0 ≤ b) y h t)))
      simp [Real.volume_Icc]
    apply (mul_le_mul_right h₁ (ENNReal.ofReal (ρ ^ b))).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.rpow_le_one hρ.1.le hρ.2 (by linarith : 0 ≤ b)]
  · intro ρ hρ y h hh
    have hr := hρ.1
    have hh' : 0 < ‖h‖ := lt_of_lt_of_le (by positivity) hh
    have h₁ : (∫⁻ t in Icc (0 : ℝ) 2, ENNReal.ofReal (lineKernel b y h t)) ≤
        ENNReal.ofReal (lineMass b / ‖h‖) :=
      (setLIntegral_le_lintegral _ _).trans (lineKernel_integral hb y (norm_pos_iff.mp hh'))
    apply (mul_le_mul_right h₁ (ENNReal.ofReal (ρ ^ b))).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hρ' := (Real.rpow_le_rpow_of_exponent_ge hr hρ.2 hb.le).trans_eq (Real.rpow_one _)
    calc
      _ ≤ ρ * (lineMass b / ‖h‖) := mul_le_mul_of_nonneg_right hρ' (by positivity)
      _ = lineMass b * (ρ / ‖h‖) := by ring
      _ ≤ _ := mul_le_mul (by linarith)
        ((div_le_div_iff₀ hh' hV).mpr (by linarith)) (by positivity) (by positivity)

end Boltzmann.Geometry
