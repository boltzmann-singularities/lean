module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-!
# One-dimensional elastic collisions

Last sentence of Remark 4 (Dimension two) after §2.6. The two
conservation laws already force the unordered pair of velocities to
be unchanged. We apply this to the one-dimensional form of (1.1),
`eq:be`, on ℝ × S⁰ with normalised angular measure. Cancellation
holds pointwise, so the combined collision integral converges and
vanishes without any additional regularity or decay assumptions.

Main declarations `elastic_permutation`, `collision_integrable` and `collision_eq_zero`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set

namespace BoltzmannSoft.OneDimensional

/-- Momentum and energy conservation in dimension one force either
preservation of both velocities or their exchange. -/
theorem elastic_permutation {v w v' w' : ℝ}
    (hP : v' + w' = v + w) (hE : v' ^ 2 + w' ^ 2 = v ^ 2 + w ^ 2) :
    (v' = v ∧ w' = w) ∨ (v' = w ∧ w' = v) := by
  rw [show w' = v + w - v' by linarith only [hP]] at hE
  have h : (v' - v) * (v' - w) = 0 := by nlinarith only [hE]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linarith only [hP, h]⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linarith only [hP, h]⟩

/-- Unit directions on the velocity line. -/
abbrev Dir := sphere (0 : ℝ) 1

/-- Surface measure on S⁰, divided by the total area two. -/
def scattering : Measure Dir :=
  (ENNReal.ofReal 2)⁻¹ • (volume : Measure ℝ).toSphere

/-- The one-dimensional scattering convention is normalised. -/
instance scattering_probability : IsProbabilityMeasure scattering where
  measure_univ := by
    rw [scattering, smul_apply, smul_eq_mul, Measure.toSphere_apply_univ,
      Module.finrank_self, Nat.cast_one, one_mul, Real.volume_ball, mul_one]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top

/-- First outgoing velocity in (1.1) on the real line. -/
def postV (v w : ℝ) (σ : Dir) : ℝ := (v + w + |v - w| * σ.val) / 2

/-- Second outgoing velocity in (1.1) on the real line. -/
def postW (v w : ℝ) (σ : Dir) : ℝ := (v + w - |v - w| * σ.val) / 2

/-- The post-collision velocities satisfy the permutation law. -/
theorem post_permutation (v w : ℝ) (σ : Dir) :
    (postV v w σ = v ∧ postW v w σ = w) ∨ (postV v w σ = w ∧ postW v w σ = v) := by
  have hσ : |σ.val| = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs] using σ.property
  have h : (|v - w| * σ.val) ^ 2 = (v - w) ^ 2 := by
    rw [mul_pow, sq_abs, ← sq_abs σ.val, hσ, one_pow, mul_one]
  apply elastic_permutation
  · unfold postV postW
    linarith
  · unfold postV postW
    nlinarith only [h]

/-- Boltzmann's gain and loss products coincide for every velocity density. -/
theorem product_invariant (F : ℝ → ℝ) (v w : ℝ) (σ : Dir) :
    F (postV v w σ) * F (postW v w σ) = F v * F w := by
  rcases post_permutation v w σ with ⟨hV, hW⟩ | ⟨hV, hW⟩
  · rw [hV, hW]
  · rw [hV, hW, mul_comm]

/-- The integrand in (1.1) for a velocity slice F = f(t,x,·). -/
def collisionTerm (γ : ℝ) (b F : ℝ → ℝ) (v : ℝ) (z : ℝ × Dir) : ℝ :=
  |v - z.1| ^ γ * b ((v - z.1) / |v - z.1| * z.2.val) *
    (F (postV v z.1 z.2) * F (postW v z.1 z.2) - F v * F z.1)

/-- The full gain-minus-loss collision operator on a velocity slice. -/
def collision (γ : ℝ) (b F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ z, collisionTerm γ b F v z ∂(volume.prod scattering)

/-- The integrand vanishes even before integration. -/
theorem collisionTerm_eq_zero (γ : ℝ) (b F : ℝ → ℝ) (v : ℝ) :
    collisionTerm γ b F v = 0 := by
  funext z
  rw [collisionTerm, product_invariant, sub_self, mul_zero]
  rfl

/-- No integrability restriction on the two terms separately is necessary. -/
theorem collision_integrable (γ : ℝ) (b F : ℝ → ℝ) (v : ℝ) :
    Integrable (collisionTerm γ b F v) (volume.prod scattering) := by
  rw [collisionTerm_eq_zero]
  exact integrable_zero _ _ _

/-- The collision term Q(f,f) is zero in one dimension. -/
theorem collision_eq_zero (γ : ℝ) (b F : ℝ → ℝ) : collision γ b F = 0 := by
  funext v
  rw [collision, collisionTerm_eq_zero]
  simp

end BoltzmannSoft.OneDimensional
