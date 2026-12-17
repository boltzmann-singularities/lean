module

public import Boltzmann.Geometry.CutoffAngle

/-!
# Large jumps for a finite angular law

Section 3, Lemma 2 (`lem:geometry`), equation `eq:large`. The pointwise
and line-integrated conclusions `large_cutoff` and `large_cutoff_line` are
specialisations of one estimate for an arbitrary finite angular measure
carried by (0,1]. The additional uniform version `large_soft` applies to
the regularised operators used in the construction.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Uniform constant after integration in the angle. -/
def cutoffCoeff (μ : Measure ℝ) (p γ M K : ℝ) (l : ℕ) : ℝ :=
  1 + cutoffAngleCoeff p γ M K l * (μ univ).toReal

/-- Positivity of the cutoff constant, even for the zero measure. -/
theorem cutoffCoeff_pos {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (μ : Measure ℝ) (p γ : ℝ) (l : ℕ) : 0 < cutoffCoeff μ p γ M K l := by
  have h := cutoffAngleCoeff_nonneg hM hK p γ l
  unfold cutoffCoeff
  positivity

/-- Integrate the uniform angular bound. The distinction between the pointwise
and line estimates enters only through the control of the time measure. -/
theorem cutoff_measure_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SFinite ν]
    {p γ M B K R : ℝ} {l : ℕ} {v : Vel} (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (h : LineControl ν (m p) (bracket v) B M) (hB : 0 < B) (hM : 0 ≤ M)
    (hp : 5 < p) (ha : 3 < p - γ - (l : ℝ)) (hR : 0 < R) (hK : 0 ≤ K)
    (hg : cutoffGrowth γ B (bracket v) ≤ 2 * R)
    (hi : (∫⁻ z, ENNReal.ofReal (weightedKinetic p γ B l v z)) ≤ ENNReal.ofReal (K * R))
    (δ : ℝ) (y : Vel) :
    (∫⁻ t, large μ δ p γ l t (y + t • v) v ∂ν) ≤
      ENNReal.ofReal (cutoffCoeff μ p γ M K l * R) := by
  rw [large_line_time]
  have h₁ : (∫⁻ _ : ℝ, ENNReal.ofReal (cutoffAngleCoeff p γ M K l * R) ∂μ) ≤
      ENNReal.ofReal (cutoffCoeff μ p γ M K l * R) := by
    have hc := cutoffAngleCoeff_nonneg hM hK p γ l
    rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
      ← ENNReal.ofReal_mul (by positivity)]
    unfold cutoffCoeff
    exact ENNReal.ofReal_le_ofReal (by linarith)
  apply le_trans _ h₁
  refine lintegral_mono_ae ?_
  filter_upwards [hμ] with ρ hρ
  exact cutoff_angle h hB hM hp ha hR hK hg hi hρ δ y


/-- Pointwise specialisation with arbitrary residual growth R. -/
theorem cutoff_pointwise_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p γ K R : ℝ} {l : ℕ} {v : Vel} (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hp : 5 < p) (ha : 3 < p - γ - (l : ℝ)) (hR : 0 < R) (hK : 0 ≤ K)
    (hg : cutoffGrowth γ (bracket v) (bracket v) ≤ 2 * R)
    (hi : (∫⁻ z, ENNReal.ofReal (weightedKinetic p γ (bracket v) l v z)) ≤ ENNReal.ofReal (K * R))
    (δ t : ℝ) (x : Vel) :
    large μ δ p γ l t x v ≤ ENNReal.ofReal (cutoffCoeff μ p γ 1 K l * R) := by
  have h := lineControl_dirac (show 0 ≤ m p by unfold m; linarith) (bracket_pos v) t
  have h₁ := cutoff_measure_bound hμ h (bracket_pos v) zero_le_one hp ha hR hK hg hi
    δ (x - t • v)
  rw [lintegral_dirac' t (measurable_large_line μ δ p γ l (x - t • v) v), sub_add_cancel] at h₁
  exact h₁

/-- Pointwise bound for general parameters and a finite angular measure.
This version holds even outside the time slab. -/
theorem large_finite {p γ : ℝ} {l : ℕ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (ha : 3 < p - γ - (l : ℝ)) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (δ t : ℝ) (x v : Vel) :
    large μ δ p γ l t x v ≤
      ENNReal.ofReal (cutoffCoeff μ p γ 1 (kineticCoeff p γ l) l * bracket v) :=
  cutoff_pointwise_bound hμ hp ha (bracket_pos _) (kineticCoeff_nonneg _ _ _)
    (cutoffGrowth_le hγ' (bracket_pos _) (one_le_bracket _))
    (weightedKinetic_bound hp hγ hγ' ha (one_le_bracket _) v) δ t x


/-- Free-line bound for general parameters and a finite angular measure. -/
theorem large_finite_line {p γ : ℝ} {l : ℕ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (ha : 3 < p - γ - (l : ℝ)) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (δ : ℝ) (y v : Vel) :
    (∫⁻ t in Icc (0 : ℝ) 2, large μ δ p γ l t (y + t • v) v) ≤
      ENNReal.ofReal (cutoffCoeff μ p γ (2 + lineMass (m p)) (kineticCoeff p γ l) l) := by
  have h := lineControl_slab (show 1 < m p by unfold m; linarith) (bracket_pos v)
  have h₁ := cutoff_measure_bound hμ h zero_lt_one
    (by linarith [lineMass_nonneg (m p)]) hp ha zero_lt_one
    (kineticCoeff_nonneg p γ l) (cutoffGrowth_le hγ' zero_lt_one (one_le_bracket _))
    (weightedKinetic_bound hp hγ hγ' ha le_rfl v) δ y
  simpa only [mul_one] using h₁

/-- Equation `eq:large` for (C), with δ = 0, pointwise estimate. -/
theorem large_cutoff {p γ s : ℝ} (hp : Parameters p γ s false) (A : AngularLaw s false) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      large A.μ 0 p γ (ell p γ s) t x v ≤ ENNReal.ofReal (C * bracket v) := by
  have ha : 3 < p - γ - (ell p γ s : ℝ) := by linarith [hp.far_degree_neg]
  refine ⟨_, cutoffCoeff_pos zero_le_one (kineticCoeff_nonneg p γ (ell p γ s))
    A.μ p γ (ell p γ s), fun t _ x v => ?_⟩
  exact large_finite hp.p_gt hp.γ_gt hp.γ_le ha A.ae_mem 0 t x v


/-- Equation `eq:large` for (C), with δ = 0, free-line estimate. -/
theorem large_cutoff_line {p γ s : ℝ} (hp : Parameters p γ s false) (A : AngularLaw s false) :
    ∃ C : ℝ, 0 < C ∧ ∀ y v,
      (∫⁻ t in Icc (0 : ℝ) 2, large A.μ 0 p γ (ell p γ s) t (y + t • v) v) ≤
        ENNReal.ofReal C := by
  have ha : 3 < p - γ - (ell p γ s : ℝ) := by linarith [hp.far_degree_neg]
  have hm : 0 ≤ 2 + lineMass (m p) := by linarith [lineMass_nonneg (m p)]
  refine ⟨_, cutoffCoeff_pos hm (kineticCoeff_nonneg p γ (ell p γ s))
    A.μ p γ (ell p γ s), fun y v => ?_⟩
  exact large_finite_line hp.p_gt hp.γ_gt hp.γ_le ha A.ae_mem 0 y v

/-- Uniform estimate for the soft kernels of the regularised equations. -/
theorem large_soft {p γ : ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 0)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x v, large μ 0 p γ 0 t x v ≤ ENNReal.ofReal C := by
  have ha : 3 < p - γ - ((0 : ℕ) : ℝ) := by push_cast; linarith
  have hK : 0 ≤ softCoeff p γ := add_nonneg
    (integral_nonneg (localKernel_nonneg _)) (tailMass_nonneg _)
  refine ⟨_, cutoffCoeff_pos zero_le_one hK μ p γ 0, fun t x v => ?_⟩
  have hi := weightedKinetic_soft hp hγ hγ' (bracket v) v
  have hg := cutoffGrowth_soft hγ' (one_le_bracket v)
  have h := cutoff_pointwise_bound hμ hp ha zero_lt_one hK (by simpa only [mul_one] using hg)
    (by simpa only [mul_one] using hi) 0 t x (v := v)
  simpa only [mul_one] using h

end Boltzmann.Geometry
