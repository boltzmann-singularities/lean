module

public import Boltzmann.Construction.FlowTerm
public import Boltzmann.Construction.Gradient

/-!
# Commutation of a transport field with the regularised collision operator

Section 4, (4.3) `eq:commute`. Simultaneous translation, rotation or dilation of
the integration variables gives a differentiable integral on a fixed measure
space. Equating its derivative with the ordinary Fréchet derivative along the
field proves the identity including the scale term.

Main declarations
* `Fixed.regularQ_differentiable`
* `Fixed.regularQ_commutes`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Fixed

open MeasureTheory Set Filter Fast
open scoped Topology

variable {p γ n t b : ℝ} {f g : Gas} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- At the identity parameter the integrated product rule is precisely the
right hand side of `eq:commute`. -/
theorem integral_flowSlope (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (Z : TransportField) (x v : Vel) :
    Integrable (flowSlope γ n j f g Z t x v 0) (sampleLaw μ) ∧
    (∫ u, flowSlope γ n j f g Z t x v 0 u ∂sampleLaw μ) =
      regularQ γ μ n j (Z.act f) g t x v + regularQ γ μ n j f (Z.act g) t x v +
        degree Z * regularQ γ μ n (j+1) f g t x v := by
  have hf' : KernelSlice p t (Z.act f) := (hf.commute [Z]).slice
  have hg' : KernelSlice p t (Z.act g) := (hg.commute [Z]).slice
  obtain ⟨_, _, ha⟩ := radialWord_control_fixed hl hu j hn
  obtain ⟨_, _, hb⟩ := radialWord_control_fixed hl hu (j+1) hn
  have h₁ := integrable_slice hp (lt_min hl (by norm_num)) (min_le_right _ _) hμ ha hf' hg.slice x v
  have h₂ := integrable_slice hp (lt_min hl (by norm_num)) (min_le_right _ _) hμ ha hf.slice hg' x v
  have h₃ := integrable_slice hp (lt_min hl (by norm_num)) (min_le_right _ _) hμ hb hf.slice hg.slice x v
  unfold flowSlope
  simp only [flowTerm_zero, regularQ]
  have h₁₂ : Integrable (fun u => term (radialWord γ n j) (Z.act f t x) (g t x) v u +
      term (radialWord γ n j) (f t x) (Z.act g t x) v u) (sampleLaw μ) := h₁.add h₂
  refine ⟨h₁₂.add (h₃.const_mul (degree Z)), ?_⟩
  rw [integral_add h₁₂ (h₃.const_mul _), integral_add h₁ h₂, integral_const_mul,
    integral_term (hg.slice.velocity x) h₁, integral_term (hg'.velocity x) h₂,
    integral_term (hg.slice.velocity x) h₃]

/-- Differentiate the transformed collision integral at the identity.
All limits are in the full regularised kernel at fixed n. -/
theorem hasDerivAt_pull_regularQ (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (Z : TransportField) (x v : Vel) :
    HasDerivAt (fun b => pull Z b (regularQ γ μ n j f g) t x v)
      (regularQ γ μ n j (Z.act f) g t x v + regularQ γ μ n j f (Z.act g) t x v +
        degree Z * regularQ γ μ n (j+1) f g t x v) 0 := by
  have hi := integral_flowSlope hp hl hu hn hμ j hf hg Z x v
  obtain ⟨B, hB, hb⟩ := dominated_flowSlope hp hl hu hn hμ j hf hg Z x v
  have hs : {b : ℝ | |b| ≤ 1} ∈ 𝓝 (0 : ℝ) := by
    simpa only [Metric.closedBall, Real.dist_eq, sub_zero] using
      Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num)
  have h₀ := integrable_flowTerm hp hl hu hn hμ j hf.slice hg.slice Z x v
    (show |(0 : ℝ)| ≤ 1 by norm_num)
  have hm := Eventually.of_forall (f := 𝓝 (0 : ℝ)) (fun b =>
    (measurable_flowTerm γ n j hf.slice hg.slice Z x v b).aestronglyMeasurable
      (μ := sampleLaw μ))
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := flowTerm γ n j f g Z t x v) (F' := flowSlope γ n j f g Z t x v)
    hs hm h₀ hi.1.aestronglyMeasurable hb hB
    (Eventually.of_forall (fun u b _ => hasDerivAt_flowTerm γ hn j hf hg Z x v b u))
  rw [← hi.2]
  apply hF.2.congr_of_eventuallyEq
  filter_upwards [hs] with b hb'
  unfold pull regularQ
  rw [carleman_dilation]
  exact (integral_term (continuous_pull hg.slice Z b x)
    (integrable_flowTerm hp hl hu hn hμ j hf.slice hg.slice Z x v hb')).symm

/-- Ordinary differentiability for the j-th regularised coefficient. -/
theorem regularQ_differentiable (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) :
    Differentiable ℝ (fun z : Vel × Vel => regularQ γ μ n j f g t z.1 z.2) := by
  obtain ⟨_, _, ha⟩ := radialWord_control_fixed hl hu j hn
  exact differentiable hp (lt_min hl (by norm_num)) (min_le_right _ _) hμ ha hf hg

/-- Section 4, `eq:commute`. Only a dilation contributes a kernel derivative. -/
theorem regularQ_commutes (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 1)
    (hn : 0 < n) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (j : ℕ)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (Z : TransportField) :
    Z.act (regularQ γ μ n j f g) t = regularQ γ μ n j (Z.act f) g t +
      regularQ γ μ n j f (Z.act g) t + degree Z • regularQ γ μ n (j+1) f g t := by
  funext x v
  have hd := regularQ_differentiable hp hl hu hn hμ j hf hg
  have h₁ := (hd (flow Z t 0 (x,v))).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_flow Z t 0 (x,v))
  rw [flow_zero] at h₁
  exact h₁.unique (hasDerivAt_pull_regularQ hp hl hu hn hμ j hf hg Z x v)

end Fixed
end Boltzmann
