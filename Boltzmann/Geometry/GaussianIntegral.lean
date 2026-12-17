module

public import Boltzmann.Geometry.GaussianWeight
public import Boltzmann.Geometry.CutoffAngle

/-!
# Gaussian integral for the cutoff comparison

Section 4, Proposition 3 (`prop:uniform`). The time integral of the
Gaussian-weighted gain and loss has the same kinetic majorant as that
of the polynomial weight. We use the energy equality in
`gaussian_quotient` before applying the one-dimensional line estimate.

See `Geometry.gaussian_cutoff_line` and `Geometry.gaussian_cutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- Loss and gain in `eq:large` with the Gaussian alternative. -/
def gaussianTerm (p γ : ℝ) (l : ℕ) (t : ℝ) (x v z : Vel) (ρ : ℝ) (ω : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z - v‖ ^ γ * gaussianWeight p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
    (1 + gaussianWeight p t x (v + jump v z ρ ω) / gaussianWeight p t x v))

/-- Joint measurability along any characteristic. -/
theorem measurable_gaussianTerm (p γ : ℝ) (l : ℕ) (y v : Vel) :
    Measurable (fun a : ℝ × Vel × ℝ × Vel =>
      gaussianTerm p γ l a.1 (y + a.1 • v) v a.2.1 a.2.2.1 a.2.2.2) := by
  unfold gaussianTerm gaussianWeight jump Y bracket
  fun_prop

/-- Factoring the two time-dependent Gaussians away from the kinetic weights. -/
theorem gaussianTerm_eq (p γ : ℝ) (l : ℕ) (t : ℝ) (x : Vel) {v z ω : Vel} {ρ : ℝ}
    (ho : ⟪z - v, jump v z ρ ω⟫ = 0) :
    gaussianTerm p γ l t x v z ρ ω =
      ENNReal.ofReal (kinetic p γ l v z) *
        ENNReal.ofReal (Real.exp (-(‖Y t x z‖ ^ 2) / 2)) +
      ENNReal.ofReal (kinetic p γ l v z * (bracket v / bracket (v + jump v z ρ ω)) ^ p) *
        ENNReal.ofReal (Real.exp (-(‖Y t x (z + jump v z ρ ω)‖ ^ 2) / 2)) := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + jump v z ρ ω)
  have hk := kinetic_nonneg p γ l v z
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold gaussianTerm kinetic
  congr 1
  rw [mul_right_comm (‖_‖ ^ γ * _) _ _, mul_assoc (‖_‖ ^ γ), gaussian_quotient p t x ho]
  ring


/-- Coefficient after reducing the Gaussian to a tail of exponent two. -/
def gaussianTimeCoeff (M : ℝ) : ℝ := Real.exp ((1 + (2 : ℝ) ^ 2) / 2) * M

/-- Time estimate for a loss-gain pair at fixed jump. -/
theorem gaussianTerm_time {ν : Measure ℝ} {B M ρ : ℝ} {v z ω : Vel}
    (h : LineControl ν 2 (bracket v) B M) (hB : 0 < B) (hM : 0 ≤ M)
    (p γ : ℝ) (l : ℕ) (y : Vel) (ho : ⟪z - v, jump v z ρ ω⟫ = 0) :
    (∫⁻ t, gaussianTerm p γ l t (y + t • v) v z ρ ω ∂ν) ≤
      ENNReal.ofReal (gaussianTimeCoeff M *
        (cutoffKinetic p γ l v z (jump v z ρ ω) * cutoffRate (bracket v) B ‖z - v‖)) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (kinetic p γ l v z) *
      ENNReal.ofReal (Real.exp (-(‖Y t (y + t • v) z‖ ^ 2) / 2))) := by
    unfold Y
    fun_prop
  simp_rw [gaussianTerm_eq p γ l _ _ ho]
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (add_le_add (mul_le_mul_right (gaussian_line_bound h y v z le_rfl) _)
    (mul_le_mul_right (gaussian_line_bound h y v _ (incoming_speed ho)) _)).trans
  have hv := bracket_pos v
  have hv' := bracket_pos (v + jump v z ρ ω)
  have hk := kinetic_nonneg p γ l v z
  have hr := cutoffRate_pos hv hB ‖z - v‖
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianTimeCoeff cutoffKinetic
  exact le_of_eq (by ring)


/-- Coefficient before multiplication by the total angular mass. -/
def gaussianAngleCoeff (p γ M : ℝ) (l : ℕ) : ℝ :=
  gaussianTimeCoeff M *
    ((1 + (2 : ℝ) ^ p) * kineticCoeff p γ l + cutoffDropCoeff p γ l * 2 * tailMass p)

/-- Uniform bound in the angle for the Gaussian envelope. -/
theorem gaussian_angle {ν : Measure ℝ} {p γ M B ρ : ℝ} {l : ℕ} {v : Vel}
    (h : LineControl ν 2 (bracket v) B M) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hp : 5 < p) (hl : -3 < γ) (hu : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ))
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (y : Vel) :
    (∫⁻ z, ∫⁻ ω, ∫⁻ t, gaussianTerm p γ l t (y + t • v) v z ρ ω ∂ν ∂azimuth (z - v)) ≤
      ENNReal.ofReal (gaussianAngleCoeff p γ M l * B) := by
  have ht : 0 ≤ gaussianTimeCoeff M := by unfold gaussianTimeCoeff; positivity
  have hd := cutoffDropCoeff_pos p γ l
  have hk := kineticCoeff_nonneg p γ l
  have hB' := zero_lt_one.trans_le hB
  have ha' : 0 ≤ gaussianTimeCoeff M * (1 + (2 : ℝ) ^ p) := by positivity
  have hb' : 0 ≤ gaussianTimeCoeff M * (cutoffDropCoeff p γ l * (2 * B)) := by positivity
  have hm := cutoff_majorant_integral (by linarith : 3 < p) hρ.1 ha' hb' v
    (measurable_weightedKinetic _ _ _ _ _) (weightedKinetic_nonneg hB' _ _ _ _)
    (mul_nonneg hk hB'.le) (weightedKinetic_bound hp hl hu ha hB v)

  refine le_trans ?_ (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine lintegral_mono fun z => lintegral_mono_ae ?_
    filter_upwards [ae_jump v z hρ.1.le] with ω hj
    apply (gaussianTerm_time h hB' hM p γ l y hj.2).trans
    apply ENNReal.ofReal_le_ofReal
    have hx := bracket_pos (v + jump v z ρ ω)
    have hρ' := hρ.1
    have h₁ := cutoffKinetic_le (by linarith : 0 ≤ p) hB' ha hρ hj.2 hj.1
    have hg := cutoffGrowth_le hu hB' (one_le_bracket v)
    have h₂ := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg hd.le) (by positivity)) _)
    apply (mul_le_mul_of_nonneg_left h₂ ht).trans
    exact le_of_eq (by ring)
  · unfold gaussianAngleCoeff
    exact le_of_eq (by ring)

/-- Integrated estimate for the Gaussian weight against a finite angular law. -/
theorem gaussian_measure_bound {ν μ : Measure ℝ} [SFinite ν] [IsFiniteMeasure μ]
    {p γ M B : ℝ} {l : ℕ} {v : Vel} (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (h : LineControl ν 2 (bracket v) B M) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hp : 5 < p) (hl : -3 < γ) (hu : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ)) (y : Vel) :
    (∫⁻ t, jumpIntegral μ v (gaussianTerm p γ l t (y + t • v) v) ∂ν) ≤
      ENNReal.ofReal (gaussianAngleCoeff p γ M l * (μ univ).toReal * B) := by
  rw [jumpIntegral_time μ ν v (F := fun t => gaussianTerm p γ l t (y + t • v) v)
    (measurable_gaussianTerm p γ l y v)]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (gaussianAngleCoeff p γ M l * B) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hμ] with ρ hρ
      exact gaussian_angle h hB hM hp hl hu ha hρ y
    _ = _ := by
      rw [lintegral_const, mul_right_comm _ (μ univ).toReal,
        ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]


/-- The `eq:large` free-line estimate with the Gaussian alternative in (C). -/
theorem gaussian_cutoff_line {p γ s : ℝ} (hp : Parameters p γ s false) (A : AngularLaw s false)
    (y v : Vel) :
    (∫⁻ t in Icc (0 : ℝ) 2, jumpIntegral A.μ v
      (gaussianTerm p γ (ell p γ s) t (y + t • v) v)) ≤
      ENNReal.ofReal (gaussianAngleCoeff p γ (2 + lineMass 2) (ell p γ s) * (A.μ univ).toReal) := by
  have ha : 3 < p - γ - (ell p γ s : ℝ) := by linarith [hp.far_degree_neg]
  have h := gaussian_measure_bound A.ae_mem
    (lineControl_slab (by norm_num : (1 : ℝ) < 2) (bracket_pos v)) le_rfl
    (by linarith [lineMass_nonneg 2]) hp.p_gt hp.γ_gt hp.γ_le ha y
  simpa only [mul_one] using h

/-- The pointwise `eq:large` estimate with the Gaussian alternative in (C). -/
theorem gaussian_cutoff {p γ s : ℝ} (hp : Parameters p γ s false) (A : AngularLaw s false)
    (t : ℝ) (x v : Vel) :
    jumpIntegral A.μ v (gaussianTerm p γ (ell p γ s) t x v) ≤
      ENNReal.ofReal (gaussianAngleCoeff p γ 1 (ell p γ s) * (A.μ univ).toReal * bracket v) := by
  have ha : 3 < p - γ - (ell p γ s : ℝ) := by linarith [hp.far_degree_neg]
  have h := gaussian_measure_bound A.ae_mem
    (lineControl_dirac (by norm_num : (0 : ℝ) ≤ 2) (bracket_pos v) t) (one_le_bracket v)
    zero_le_one hp.p_gt hp.γ_gt hp.γ_le ha (x - t • v)
  simpa only [lintegral_dirac, sub_add_cancel] using h

end Boltzmann.Geometry
