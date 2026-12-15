module

public import BoltzmannBlowup.Fluid.Moments.Initial
public import BoltzmannBlowup.Fluid.Moments.Exchange

/-!
# Testing the collision operator by the relative logarithm

In `sec:perturbation` the proof of `th:main` (i) separates gain and loss at
fixed positions where two moments are finite. They are recombined before
integrating in position. This file justifies the velocity calculation and
symmetrises the incoming pair.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

variable {f : Vel → ℝ} {K A : ℝ}

/-- Product of the velocity values for a pair of particles. -/
def product (f : Vel → ℝ) (z : Vel × Vel) := f z.1 * f z.2

/-- Nonlinear collision difference at a fixed position. -/
def change (f : Vel → ℝ) (p : Vel × CollisionSpace) :=
  product f (afterPair p) - product f (beforePair p)

/-- The collision difference tested against one incoming relative logarithm. -/
def tested (f : Vel → ℝ) (p : Vel × CollisionSpace) :=
  change f p * logRatio p.1 (f p.1)

/-- The velocity integrand in the characteristic entropy derivative. -/
def entropyRate (f : Vel → ℝ) (v : Vel) := Q f f v * logRatio v (f v)

/-- The sum of the two logarithms on a pair. -/
def pairLog (f : Vel → ℝ) (z : Vel × Vel) :=
  logRatio z.1 (f z.1) + logRatio z.2 (f z.2)

/-- The symmetric collision test of two ordered pairs. -/
def pairTest (f : Vel → ℝ) (z : (Vel × Vel) × (Vel × Vel)) :=
  (product f z.2 - product f z.1) * pairLog f z.1

/-- The gain and loss terms with the single logarithm are dominated
by the moment majorants on the two pairs. -/
theorem tested_le (hk : 0 ≤ K)
    (hl : ∀ v, |logRatio v (f v)| ≤ K * bracket v ^ (2 : ℝ)) (p : Vel × CollisionSpace) :
    |tested f p| ≤ K * (pairWeight 2 f f (afterPair p) + pairWeight 2 f f (beforePair p)) := by
  have h₁ : bracket p.1 ^ (2 : ℝ) * |product f (afterPair p)| ≤ pairWeight 2 f f (afterPair p) :=
    gain_pair_le zero_le_two le_rfl f f p
  have h₂ : bracket p.1 ^ (2 : ℝ) * |product f (beforePair p)| ≤ pairWeight 2 f f (beforePair p) := by
    rw [product, abs_mul, ← mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (vWeight_nonneg _ _ _))
  rw [tested, change, abs_mul, mul_comm]
  refine (mul_le_mul (hl _) (abs_sub _ _) (abs_nonneg _)
    (mul_nonneg hk (weight_pos _ _).le)).trans ?_
  rw [mul_assoc, mul_add (bracket _ ^ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk

/-- A measurable velocity input gives a measurable collision test. -/
theorem tested_meas (hm : Measurable f) : Measurable (tested f) := by
  have hc := continuous_M.measurable
  unfold tested change product beforePair afterPair postV postW logRatio
  fun_prop

/-- Integrability of the single-particle test. -/
theorem tested_integrable (hf : VBound 2 f A) (hk : 0 ≤ K)
    (hl : ∀ v, |logRatio v (f v)| ≤ K * bracket v ^ (2 : ℝ)) :
    Integrable (tested f) collisionVolume := by
  have hf₀ := hf.lower zero_le_two
  have hi := hf.pair_int hf₀ hf hf₀
  have hm := tested_meas hf.measurable
  exact (((after_preserving.integrable_comp_of_integrable hi).add
    (before_preserving.integrable_comp_of_integrable hi)).const_mul K).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => tested_le hk hl p)

/-- Integrating the partner velocity and angle recovers the collision
operator at almost every velocity. -/
theorem tested_integral (hf : VBound 2 f A) :
    ∀ᵐ v, (∫ p, tested f (v,p) ∂collisionMeasure) = entropyRate f v := by
  have hi := hf.int zero_le_two
  have hl : Integrable (fun p : CollisionSpace => f p.1) collisionMeasure :=
    hi.comp_fst scattering
  have he : (∫ p : CollisionSpace, f p.1 ∂collisionMeasure) = mass f :=
    preserved_integral (measurePreserving_fst (ν := scattering)) hf.measurable
  filter_upwards [gain_int_ae hi hi] with v hv
  change (∫ p, (QplusTerm f f v p - f v * f p.1) * logRatio v (f v) ∂collisionMeasure) = _
  rw [integral_mul_const, integral_sub hv (hl.const_mul _), integral_const_mul, he,
    entropyRate, Mild.Q_self]
  rfl

/-- Swapping incoming velocities preserves the collision difference. -/
theorem change_swap (f : Vel → ℝ) (p : Vel × CollisionSpace) :
    change f (swapPair p) = change f p := by
  rw [change, after_swap, change]
  simp only [product, beforePair, swapPair, mul_comm (f p.2.1)]

/-- Incoming symmetrisation, with finiteness stated explicitly. -/
theorem pairTest_integral (hf : VBound 2 f A) (hi : Integrable (tested f) collisionVolume) :
    Integrable (fun p => pairTest f (beforePair p, afterPair p)) collisionVolume ∧
    (∫ p, pairTest f (beforePair p, afterPair p) ∂collisionVolume) =
      2 * ∫ v, entropyRate f v := by
  have hs := swap_preserving.integrable_comp_of_integrable hi
  have he : (fun p => pairTest f (beforePair p, afterPair p)) =
      tested f + tested f ∘ swapPair := by
    funext p
    simp only [Pi.add_apply, Function.comp_apply, tested, change_swap, ← mul_add]
    rfl
  rw [he]
  refine ⟨hi.add hs, ?_⟩
  have hm := tested_meas hf.measurable
  have he' : (∫ p, (tested f ∘ swapPair) p ∂collisionVolume) =
      ∫ p, tested f p ∂collisionVolume := preserved_integral swap_preserving hm
  rw [integral_add' hi hs, he', ← two_mul, integral_prod _ hi, integral_congr_ae (tested_integral hf)]

end BoltzmannBlowup.Fluid.Moments
