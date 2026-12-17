module

public import Boltzmann.Construction.CrossTail
public import Boltzmann.Geometry.Offset
public import Boltzmann.Geometry.PrincipalFrequency

/-!
# The coefficient error and complementary jumps in the cross estimate

Section 4, `eq:cross`. Split the fixed sample at the simultaneously small
angular and velocity jumps. The only term requiring dissipation is the
second velocity remainder in the gain. All other terms use the value
bounds of the two profiles.

Equation (4.8) (`eq:cross`). See `Cross.linear_integral` and `Cross.linear_integrable`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Cross
open MeasureTheory Geometry Fixed Principal Set

/-- The coefficient error at the base velocity. -/
def variation (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  g (v + u.1) * (gainFactor a ‖u.1‖ u.2.1 - a ‖u.1‖) * h v

/-- The linear contribution to the first variation of the second profile. -/
def linear (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  gainRate a g v u * fderiv ℝ h v (offset u)

/-- The remainder after subtracting the velocity-linear term. -/
def remainder (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  gainRate a g v u * (h (v + offset u) - h v - fderiv ℝ h v (offset u))

variable {p t γ J Cg Ch δ d : ℝ} {a : ℝ → ℝ} {g h : Vel → ℝ} {x v : Vel}
    {μ : Measure ℝ}

/-- Pointwise decomposition before azimuthal averaging. -/
theorem term_eq (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (u : Sample) :
    term a g h v u = variation a g h v u + linear a g h v u + remainder a g h v u := by
  unfold term variation linear remainder gainRate
  ring

/-- Uniform angular second moment bound on the coefficient error. -/
theorem variation_le (ha : RadialControl a γ J) (h₁ : 0 ≤ Cg)
    (hg : ∀ z, |g z| ≤ Cg * W p t x z) (hh : ∀ w, |h w| ≤ Ch * W p t x w)
    {u : Sample} (hu : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    |variation a g h v u| ≤ J * Cg * Ch * W p t x v *
      (‖u.1‖ ^ γ * W p t x (v + u.1) * u.2.1 ^ 2) := by
  have hJ := ha.nonneg
  have hw := W_pos p t x (v+u.1)
  rw [variation, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul (hg _) (ha.variation (norm_nonneg _) hu)
    (abs_nonneg _) (by positivity)) (hh _) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Absolute bound usable without exploiting cancellation on the
complementary jump set. -/
theorem term_le_envelope (ha : RadialControl a γ J) (h₁ : 0 ≤ Cg)
    (hg : ∀ z, |g z| ≤ Cg * W p t x z) (hh : ∀ w, |h w| ≤ Ch * W p t x w)
    {u : Sample} (hu : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    |term a g h v u| ≤ 2 * J * Cg * Ch * sampleEnvelope p γ t x v u := by
  have hJ := ha.nonneg
  have hw := W_pos p t x (v+u.1)
  have h₀ := Real.rpow_nonneg (norm_nonneg u.1) γ
  have hL : |a ‖u.1‖| ≤ 2 * J * ‖u.1‖ ^ γ :=
    (ha.loss (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (by linarith) h₀)
  rw [term, abs_mul]
  apply (mul_le_mul (hg _) (abs_sub _ _) (abs_nonneg _) (by positivity)).trans
  rw [abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (ha.gain (norm_nonneg _) hu) (hh _) (abs_nonneg _) (by positivity))
    (mul_le_mul hL (hh _) (abs_nonneg _) (by positivity))) (by positivity :
      0 ≤ Cg * W p t x (v+u.1))).trans_eq ?_
  unfold sampleEnvelope
  ring

/-- Odd cancellation still holds on the intersection used in the cross
estimate, since the mask does not depend on the auxiliary azimuth. -/
theorem linear_integral (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℝ) (g h : Vel → ℝ)
    (δ d : ℝ) (x v : Vel) :
    (∫ u in crossSamples δ d x v, linear a g h v u ∂sampleLaw μ) = 0 :=
  integral_offset_linear μ (fun z ρ => g (v + z) * gainFactor a ‖z‖ ρ) (fderiv ℝ h v)
    {b | (0 < b.2 ∧ ‖b.1‖ * b.2 ≤ δ * L x v) ∧ b.2 ∈ Ioc 0 d}

/-- On the small-jump set, integrability of the linear correction
follows from integrability of the gain frequency. -/
theorem linear_integrable [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hi : Integrable (gainRate a g v) (sampleLaw μ)) (h : Vel → ℝ) (δ d : ℝ) (x : Vel) :
    IntegrableOn (linear a g h v) (crossSamples δ d x v) (sampleLaw μ) := by
  let b := fderiv ℝ h v
  have hm : Measurable (fun u => b (offset u)) := b.continuous.measurable.comp measurable_offset
  refine (hi.integrableOn (s := crossSamples δ d x v)).mul_bdd
    hm.aestronglyMeasurable (c := ‖b‖ * (δ * L x v)) ?_
  filter_upwards [ae_restrict_of_ae (ae_offset hμ),
    ae_restrict_mem (measurableSet_crossSamples δ d x v)] with u hu hs
  exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.le.trans hs.1.2) (norm_nonneg _))

end Boltzmann.Cross
