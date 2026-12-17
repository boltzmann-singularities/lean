module

public import Boltzmann.Construction.Dilation

/-!
# The commuted integrand at fixed angular mass

For (4.3) `eq:commute` differentiate the three factors in the fixed product
measure representation separately. The mixed terms all admit the same integrable
soft-potential majorant for a bounded interval of the flow.

Main declarations
* `Fixed.hasDerivAt_flowTerm`
* `Fixed.dominated_flowSlope`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Fixed

open MeasureTheory Set Filter Fast

variable {p γ n t b : ℝ} {f g : Gas} {μ : Measure ℝ}

/-- Complete sampled expression in the moving frame of one field. -/
def flowTerm (γ n : ℝ) (j : ℕ) (f g : Gas) (Z : TransportField)
    (t : ℝ) (x v : Vel) (b : ℝ) : Sample → ℝ :=
  term (dilation Z b (radialWord γ n j)) (pull Z b f t x) (pull Z b g t x) v

/-- Identity flow step. -/
theorem flowTerm_zero (γ n : ℝ) (j : ℕ) (f g : Gas) (Z : TransportField)
    (t : ℝ) (x v : Vel) :
    flowTerm γ n j f g Z t x v 0 = term (radialWord γ n j) (f t x) (g t x) v := by
  have he (f : Gas) : pull Z 0 f t x = f t x := by
    funext w
    rw [pull, flow_zero]
  rw [flowTerm, dilation_zero, he, he]

/-- Derivative on the fixed sample space. -/
def flowSlope (γ n : ℝ) (j : ℕ) (f g : Gas) (Z : TransportField)
    (t : ℝ) (x v : Vel) (b : ℝ) (u : Sample) : ℝ :=
  flowTerm γ n j (Z.act f) g Z t x v b u +
    flowTerm γ n j f (Z.act g) Z t x v b u +
    degree Z * flowTerm γ n (j+1) f g Z t x v b u

/-- Gain and loss coefficients have identical differentiation rules. -/
theorem hasDerivAt_gainFactor (Z : TransportField) (γ : ℝ) (hn : 0 < n)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (ρ b : ℝ) :
    HasDerivAt (fun c => gainFactor (dilation Z c (radialWord γ n j)) r ρ)
      (degree Z * gainFactor (dilation Z b (radialWord γ n (j+1))) r ρ) b := by
  unfold gainFactor
  rw [mul_left_comm (degree Z)]
  exact (hasDerivAt_dilation Z γ hn j (mul_nonneg hr (Real.sqrt_nonneg _)) b).const_mul _

/-- Pointwise commutation formula before any integration. -/
theorem hasDerivAt_flowTerm (γ : ℝ) (hn : 0 < n) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g)
    (Z : TransportField) (x v : Vel) (b : ℝ) (u : Sample) :
    HasDerivAt (fun c => flowTerm γ n j f g Z t x v c u)
      (flowSlope γ n j f g Z t x v b u) b := by
  have hF := hasDerivAt_pull Z b hf.smooth x (v + u.1)
  have hG := hasDerivAt_pull Z b hg.smooth x (v + offset u)
  have hH := hasDerivAt_pull Z b hg.smooth x v
  have ha := hasDerivAt_dilation Z γ hn j (norm_nonneg u.1) b
  have hA := hasDerivAt_gainFactor Z γ hn j (norm_nonneg u.1) u.2.1 b
  have h := hF.mul ((hA.mul hG).sub (ha.mul hH))
  convert h using 1
  · rfl
  · simp only [flowSlope, flowTerm, term, Pi.sub_apply, Pi.mul_apply]
    ring

/-- Measurability in all three sampled variables, at each flow step. -/
theorem measurable_flowTerm (γ n : ℝ) (j : ℕ)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g)
    (Z : TransportField) (x v : Vel) (b : ℝ) :
    Measurable (flowTerm γ n j f g Z t x v b) := by
  apply measurable_term _ (continuous_pull hf Z b x).measurable
    (continuous_pull hg Z b x).measurable
  have h := measurable_radialWord γ n j
  unfold dilation
  fun_prop

variable [IsFiniteMeasure μ]

/-- Uniform domination of a transformed term for every flow parameter in
the unit interval. The bound may depend on the radial order and on n. -/
theorem dominated_flowTerm (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g) (Z : TransportField) (x v : Vel) :
    ∃ B : Sample → ℝ, Integrable B (sampleLaw μ) ∧ ∀ᵐ u ∂sampleLaw μ,
      ∀ b : ℝ, |b| ≤ 1 → |flowTerm γ n j f g Z t x v b u| ≤ B u := by
  obtain ⟨C, hC, hb⟩ := hf.bound
  obtain ⟨D, hD, hd⟩ := hg.bound
  obtain ⟨K, _, ha⟩ := radialWord_control_fixed hl hu j hn
  have hm := integrable_majorant hp (lt_min hl (by norm_num)) (min_le_right γ 0) μ
  let B := 3 * (27 * K) * (C * 7 ^ p) * (D * 7 ^ p) * (1 + ‖v‖) ^ p
  refine ⟨_, hm.const_mul B, ?_⟩
  filter_upwards [ae_angle hμ] with u hρ
  intro b hb'
  have h₀ := dilation_control Z hb' (lt_min hl (by norm_num)) (min_le_right _ _) ha
  exact term_le (by linarith) h₀ (tail_pull (by linarith) hC hb Z hb' x)
    (tail_pull (by linarith) hD hd Z hb' x) (le_refl ‖v‖) hρ

/-- Integrability at each bounded flow step. -/
theorem integrable_flowTerm (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g) (Z : TransportField) (x v : Vel)
    (hb : |b| ≤ 1) : Integrable (flowTerm γ n j f g Z t x v b) (sampleLaw μ) := by
  obtain ⟨_, hi, he⟩ := dominated_flowTerm hp hl hu hn hμ j hf hg Z x v
  exact hi.mono' (measurable_flowTerm γ n j hf hg Z x v b).aestronglyMeasurable
    (he.mono fun _ h => h b hb)

/-- Domination for the full product derivative by the sum of the three
terms from `eq:commute`. -/
theorem dominated_flowSlope (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (Z : TransportField) (x v : Vel) :
    ∃ B : Sample → ℝ, Integrable B (sampleLaw μ) ∧ ∀ᵐ u ∂sampleLaw μ,
      ∀ b : ℝ, |b| ≤ 1 → |flowSlope γ n j f g Z t x v b u| ≤ B u := by
  have hf' : KernelSlice p t (Z.act f) := (hf.commute [Z]).slice
  have hg' : KernelSlice p t (Z.act g) := (hg.commute [Z]).slice
  obtain ⟨A, hA, ha⟩ := dominated_flowTerm hp hl hu hn hμ j hf' hg.slice Z x v
  obtain ⟨B, hB, hb⟩ := dominated_flowTerm hp hl hu hn hμ j hf.slice hg' Z x v
  obtain ⟨D, hD, hd⟩ := dominated_flowTerm hp hl hu hn hμ (j+1) hf.slice hg.slice Z x v
  refine ⟨_, (hA.add hB).add (hD.const_mul |degree Z|), ?_⟩
  filter_upwards [ha,hb,hd] with u h₁ h₂ h₃
  intro b hb'
  unfold flowSlope
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (h₁ b hb') (h₂ b hb')))
    (mul_le_mul_of_nonneg_left (h₃ b hb') (abs_nonneg _))

end Fixed
end Boltzmann
