module

public import Boltzmann.Geometry.Phi

/-!
# Velocity regularity of the characteristic barrier

Section 3, `eq:phi` (3.4) and `lem:geometry`. We differentiate along arbitrary
velocity lines, including mixed second derivatives, then use the operator
norm of the Fréchet derivatives. The constants in `phi_velocity_gradient`
and `phi_velocity_hessian` are independent of position and time.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open scoped RealInnerProductSpace ContDiff

/-- Directional derivative of a bracket at v in direction a. -/
def component (v a : Vel) : ℝ := ⟪v, a⟫ / bracket v

/-- The spatial factor before multiplication by the tilt in `eq:phi`. -/
def ratio (x v : Vel) : ℝ := component x v / bracket v

/-- Mixed second derivative of a bracket at v in directions a and b. -/
def componentSlope (v a b : Vel) : ℝ :=
  (⟪b, a⟫ - component v a * component v b) / bracket v

/-- Directional velocity derivative of the ratio. -/
def ratioSlope (x v a : Vel) : ℝ :=
  (component x a - ratio x v * component v a) / bracket v

/-- Mixed second velocity derivative of the ratio. -/
def ratioMixed (x v a b : Vel) : ℝ :=
  (-(ratioSlope x v b * component v a + ratio x v * componentSlope v a b) -
    ratioSlope x v a * component v b) / bracket v

/-- Components are controlled uniformly by the direction. -/
theorem abs_component_le (v a : Vel) : |component v a| ≤ ‖a‖ := by
  rw [component, abs_div, abs_of_pos (bracket_pos _), div_le_iff₀ (bracket_pos _), mul_comm]
  exact (abs_real_inner_le_norm v a).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))

/-- The ratio has modulus at most one. -/
theorem abs_ratio_le (x v : Vel) : |ratio x v| ≤ 1 := by
  rw [ratio, abs_div, abs_of_pos (bracket_pos _)]
  exact (div_le_one (bracket_pos _)).mpr ((abs_component_le x v).trans (norm_le_bracket _))

/-- Bound for a mixed derivative of a bracket. -/
theorem abs_componentSlope_le (v a b : Vel) :
    |componentSlope v a b| ≤ 2 * ‖a‖ * ‖b‖ / bracket v := by
  rw [componentSlope, abs_div, abs_of_pos (bracket_pos _)]
  apply div_le_div_of_nonneg_right _ (bracket_pos _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [abs_real_inner_le_norm b a,
    mul_le_mul (abs_component_le v a) (abs_component_le v b) (abs_nonneg _) (norm_nonneg _)]

/-- Bound for the first velocity derivative of the ratio. -/
theorem abs_ratioSlope_le (x v a : Vel) :
    |ratioSlope x v a| ≤ 2 * ‖a‖ / bracket v := by
  rw [ratioSlope, abs_div, abs_of_pos (bracket_pos _)]
  apply div_le_div_of_nonneg_right _ (bracket_pos _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [abs_component_le x a, mul_le_mul (abs_ratio_le x v) (abs_component_le v a)
    (abs_nonneg _) zero_le_one]

/-- Bound for the mixed velocity derivative of the ratio. -/
theorem abs_ratioMixed_le (x v a b : Vel) :
    |ratioMixed x v a b| ≤ 6 * ‖a‖ * ‖b‖ / bracket v ^ 2 := by
  have hv := bracket_pos v
  rw [ratioMixed, abs_div, abs_of_pos hv, sq, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hv.le
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  have h₁ := mul_le_mul (abs_ratioSlope_le x v b) (abs_component_le v a)
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (abs_ratio_le x v) (abs_componentSlope_le v a b)
    (abs_nonneg _) zero_le_one
  have h₃ := mul_le_mul (abs_ratioSlope_le x v a) (abs_component_le v b)
    (abs_nonneg _) (by positivity)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- Differentiating a bracket component along a curve. -/
theorem hasDerivAt_component {g : ℝ → Vel} {b : Vel} {r : ℝ} (hg : HasDerivAt g b r)
    (a : Vel) :
    HasDerivAt (fun s => component (g s) a) (componentSlope (g r) a b) r := by
  have h := (hg.inner ℝ (hasDerivAt_const r a)).div (hasDerivAt_bracket hg)
    (bracket_pos _).ne'
  convert h using 1
  · rfl
  have hv := bracket_pos (g r)
  unfold componentSlope component
  rw [inner_zero_right, zero_add]
  field_simp

/-- Differentiating the ratio along a velocity curve. -/
theorem hasDerivAt_ratio {g : ℝ → Vel} {b : Vel} {r : ℝ} (hg : HasDerivAt g b r)
    (x : Vel) :
    HasDerivAt (fun s => ratio x (g s)) (ratioSlope x (g r) b) r := by
  have h : HasDerivAt (fun s => component x (g s)) (component x b) r := by
    simpa only [component, inner_zero_left, add_zero] using!
      (((hasDerivAt_const r x).inner ℝ hg).div_const (bracket x))
  convert h.div (hasDerivAt_bracket hg) (bracket_pos _).ne' using 1
  · rfl
  have hv := bracket_pos (g r)
  unfold ratioSlope ratio component
  field_simp

/-- Differentiating a first derivative of the ratio in an independent direction. -/
theorem hasDerivAt_ratioSlope {g : ℝ → Vel} {b : Vel} {r : ℝ} (hg : HasDerivAt g b r)
    (x a : Vel) :
    HasDerivAt (fun s => ratioSlope x (g s) a) (ratioMixed x (g r) a b) r := by
  have h := ((hasDerivAt_ratio hg x).mul (hasDerivAt_component hg a)).const_sub
    (component x a)
  convert h.div (hasDerivAt_bracket hg) (bracket_pos _).ne' using 1
  · rfl
  have hv := bracket_pos (g r)
  simp only [ratioMixed, Pi.mul_apply]
  change _ = (_ * _ - _ * component (g r) b) / _
  unfold ratioSlope
  field_simp

/-- Derivative of the last primitive term with respect to the bracket variable. -/
def scaledSlope (η c V : ℝ) : ℝ := deriv (F η) (c * V) * c

/-- Second derivative with respect to the bracket variable. -/
def scaledSecond (η c V : ℝ) : ℝ := deriv (deriv (F η)) (c * V) * c ^ 2

/-- The first scalar derivative costs one inverse bracket, even as c tends to zero. -/
theorem abs_scaledSlope_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (c : ℝ)
    {V : ℝ} (hV : 0 < V) : |scaledSlope η c V| ≤ 1 / V := by
  rw [le_div_iff₀ hV, ← abs_of_pos hV, ← abs_mul]
  simp only [abs_of_pos hV]
  unfold scaledSlope
  rw [mul_assoc, mul_comm]
  exact abs_mul_deriv_F_le_one hη₀ hη

/-- The second scalar derivative costs two inverse brackets. -/
theorem abs_scaledSecond_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (c : ℝ)
    {V : ℝ} (hV : 0 < V) : |scaledSecond η c V| ≤ 2 / V ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos hV 2), ← abs_mul]
  unfold scaledSecond
  rw [mul_assoc, ← mul_pow, mul_comm]
  exact abs_sq_mul_deriv_deriv_F_le hη₀ hη

/-- Composition of the scalar primitive with a velocity bracket on any curve. -/
theorem hasDerivAt_F_bracket {g : ℝ → Vel} {b : Vel} {r : ℝ} (hg : HasDerivAt g b r)
    (η c : ℝ) :
    HasDerivAt (fun s => F η (c * bracket (g s)))
      (scaledSlope η c (bracket (g r)) * component (g r) b) r := by
  by_cases hc : c = 0
  · subst c
    simp [scaledSlope]
    exact hasDerivAt_const _ _
  have hd := (hasDerivAt_F η (mul_ne_zero hc (bracket_pos (g r)).ne')).differentiableAt
  simpa only [scaledSlope, component, Function.comp_def, mul_assoc] using
    hd.hasDerivAt.comp r ((hasDerivAt_bracket hg).const_mul c)

/-- Composition of the differentiated primitive with a bracket. -/
theorem hasDerivAt_scaledSlope {g : ℝ → Vel} {b : Vel} {r : ℝ} (hg : HasDerivAt g b r)
    (η c : ℝ) :
    HasDerivAt (fun s => scaledSlope η c (bracket (g s)))
      (scaledSecond η c (bracket (g r)) * component (g r) b) r := by
  by_cases hc : c = 0
  · subst c
    simp [scaledSlope, scaledSecond]
    exact hasDerivAt_const _ _
  have hd := differentiableAt_deriv_F η (mul_ne_zero hc (bracket_pos (g r)).ne')
  convert (hd.hasDerivAt.comp r ((hasDerivAt_bracket hg).const_mul c)).mul_const c using 1
  · rfl
  unfold scaledSecond component
  ring

/-- Analyticity in velocity of each scaled primitive, including c = 0. -/
theorem F_bracket_contDiff (η c : ℝ) :
    ContDiff ℝ ω (fun v => F η (c * bracket v)) := by
  have aux (b : ℝ) (hb : 0 < b) :
      ContDiff ℝ ω (fun v => (b * bracket v) ^ (1 - η) / (1 + (b * bracket v) ^ (1 - η))) := by
    have h := ((contDiff_const (c := b)).mul bracket_contDiff).rpow_const_of_ne
      (p := 1 - η) (fun v => (mul_pos hb (bracket_pos v)).ne')
    exact h.div (contDiff_const.add h) (fun v => by
      have := bracket_pos v
      positivity)
  rcases lt_trichotomy c 0 with h|h|h
  · have he (v : Vel) : c * bracket v < 0 := mul_neg_of_neg_of_pos h (bracket_pos v)
    simpa only [F, ite_eq_right (not_le.mpr (he _)), neg_mul] using (aux (-c) (by linarith)).neg
  · subst c
    simpa using (contDiff_const (𝕜 := ℝ) (E := Vel) (n := ω) (c := F η 0))
  have he (v : Vel) : 0 ≤ c * bracket v := mul_nonneg h.le (bracket_pos v).le
  simpa only [F, ite_eq_left (he _)] using aux c h

/-- Analyticity of the barrier as a function of velocity at any fixed time. -/
theorem phi_velocity_contDiff (η t : ℝ) (x : Vel) : ContDiff ℝ ω (phi η t x) := by
  have hy : ContDiff ℝ ω (fun v : Vel => phiSpace η x v) := by
    have hd := ((contDiff_const (c := x)).inner ℝ (contDiff_id (E := Vel) (n := ω))).div
      ((contDiff_const (c := bracket x)).mul bracket_contDiff)
      (fun v => (mul_pos (bracket_pos x) (bracket_pos v)).ne')
    exact hd.mul contDiff_const
  exact ((contDiff_const.add hy).add contDiff_const).add (F_bracket_contDiff η (t - 1))

/-- Position-dependent coefficient in the primitive. -/
def phiCoeff (η : ℝ) (x : Vel) : ℝ := 1 - bracket x ^ (η - 1) / 2

/-- The coefficient lies in the unit interval. -/
theorem abs_phiCoeff_le {η : ℝ} (hη : η < 1) (x : Vel) : |phiCoeff η x| ≤ 1 := by
  have h := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x)
    (show η - 1 ≤ 0 by linarith)
  unfold phiCoeff
  exact abs_le.mpr ⟨by linarith, by linarith [Real.rpow_nonneg (bracket_pos x).le (η - 1)]⟩

/-- The first directional derivative of the barrier. -/
def phiSlope (η t : ℝ) (x v a : Vel) : ℝ :=
  ratioSlope x v a * phiCoeff η x + scaledSlope η (t - 1) (bracket v) * component v a

/-- The mixed directional derivative of the barrier. -/
def phiMixed (η t : ℝ) (x v a b : Vel) : ℝ :=
  ratioMixed x v a b * phiCoeff η x +
    (scaledSecond η (t - 1) (bracket v) * component v b * component v a +
      scaledSlope η (t - 1) (bracket v) * componentSlope v a b)

/-- Directional derivative bound. -/
theorem abs_phiSlope_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (t : ℝ) (x v a : Vel) :
    |phiSlope η t x v a| ≤ 3 / bracket v * ‖a‖ := by
  have hv := bracket_pos v
  unfold phiSlope
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (abs_ratioSlope_le x v a) (abs_phiCoeff_le hη x)
    (abs_nonneg _) (by positivity)) (mul_le_mul (abs_scaledSlope_le hη₀ hη (t - 1) hv)
      (abs_component_le v a) (abs_nonneg _) (by positivity))).trans_eq (by ring)

/-- Mixed directional derivative bound. -/
theorem abs_phiMixed_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (t : ℝ) (x v a b : Vel) :
    |phiMixed η t x v a b| ≤ 10 / bracket v ^ 2 * ‖b‖ * ‖a‖ := by
  have hv := bracket_pos v
  unfold phiMixed
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  have h₁ := mul_le_mul (abs_ratioMixed_le x v a b) (abs_phiCoeff_le hη x)
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul (abs_scaledSecond_le hη₀ hη (t - 1) hv)
    (abs_component_le v b) (abs_nonneg _) (by positivity)) (abs_component_le v a) (abs_nonneg _)
    (by positivity)
  have h₃ := mul_le_mul (abs_scaledSlope_le hη₀ hη (t - 1) hv)
    (abs_componentSlope_le v a b) (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)

private theorem hasDerivAt_vline (v a : Vel) :
    HasDerivAt (fun r : ℝ => v + r • a) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v

/-- Formula for the velocity derivative on a vector. -/
theorem fderiv_phi_apply (η t : ℝ) (x v a : Vel) :
    fderiv ℝ (phi η t x) v a = phiSlope η t x v a := by
  have hd := (phi_velocity_contDiff η t x).differentiable (by simp) v
  have hl := hasDerivAt_vline v a
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h₂ := ((((hasDerivAt_ratio hl x).mul_const (phiCoeff η x)).const_add
    (4 + t)).add_const (F η (t - 1))).add (hasDerivAt_F_bracket hl η (t - 1))
  have he (w : Vel) : phiSpace η x w = ratio x w * phiCoeff η x := by
    rw [phiSpace, ratio, component, phiCoeff, div_div]
  simp only [zero_smul, add_zero] at h₂
  simp only [Function.comp_def, phi, he] at h₁
  exact h₁.unique h₂

/-- Formula for the velocity Hessian on two independent vectors. -/
theorem fderiv_fderiv_phi_apply (η t : ℝ) (x v a b : Vel) :
    fderiv ℝ (fderiv ℝ (phi η t x)) v b a = phiMixed η t x v a b := by
  have hd := ((phi_velocity_contDiff η t x).fderiv_right
    (m := 1) (by simp)).differentiable (by simp) v
  have hl := hasDerivAt_vline v b
  have h₁ := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).clm_apply
    (hasDerivAt_const 0 a)
  have h₂ := ((hasDerivAt_ratioSlope hl x a).mul_const (phiCoeff η x)).add
    ((hasDerivAt_scaledSlope hl η (t - 1)).mul (hasDerivAt_component hl a))
  simp only [Function.comp_def, map_zero, add_zero, fderiv_phi_apply] at h₁
  simp only [zero_smul, add_zero] at h₂
  exact h₁.unique h₂

/-- Section 3 gradient estimate in the norm of the Fréchet derivative. -/
theorem phi_velocity_gradient {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (t : ℝ) (x v : Vel) :
    ‖iteratedFDeriv ℝ 1 (phi η t x) v‖ ≤ 3 / bracket v := by
  have hv := bracket_pos v
  rw [norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [fderiv_phi_apply, Real.norm_eq_abs]
  exact abs_phiSlope_le hη₀ hη t x v a

/-- Section 3 Hessian estimate in the norm of the second Fréchet derivative. -/
theorem phi_velocity_hessian {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (t : ℝ) (x v : Vel) :
    ‖iteratedFDeriv ℝ 2 (phi η t x) v‖ ≤ 10 / bracket v ^ 2 := by
  have hv := bracket_pos v
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [fderiv_fderiv_phi_apply, Real.norm_eq_abs]
  exact abs_phiMixed_le hη₀ hη t x v a b

end Boltzmann.Geometry
