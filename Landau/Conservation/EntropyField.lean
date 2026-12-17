module

public import Landau.Conservation.Translation
public import Landau.Data.EntropyPair
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Using h log h as a test for the distributional identity

Section 4.1, entropy identity. The Hessian of h log h consists of the
tested velocity Hessian and a diagonal logarithmic gradient term.
Quadratic growth of the logarithm and its velocity gradient gives the
integrability needed for the Coulomb pairings.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Landau.Conservation

/-- At most quadratic growth can be absorbed by a weighted decaying field. -/
theorem WeightedDecay.mul_quadratic {f g : Vel → ℝ} (hf : WeightedDecay f) (hg : Continuous g)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ v, |g v| ≤ C * bracket v ^ 2) :
    Decays (fun v => g v * f v) := by
  obtain ⟨A, ha, hA⟩ := hf.bound
  refine ⟨hg.mul hf.continuous, C * A, mul_nonneg hc ha, fun v => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc C A]
  exact mul_le_mul_of_nonneg_left (hA v) hc

/-- The entropy multiplier 1 + log h in the weak form. -/
def multiplier (h : Vel → ℝ) (v : Vel) : ℝ := 1 + log (h v)

/-- Diagonal logarithmic gradient product after expanding the square. -/
def diagonal (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  logVelocity h v i * first h j v

/-- A velocity Hessian component multiplied by the entropy multiplier. -/
def entropyHess (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  multiplier h v * second h i j v

/-- The local entropy density. -/
def entropyValue (h : Vel → ℝ) (v : Vel) : ℝ := log (h v) * h v

/-- Its first velocity derivative. -/
def entropyGrad (h : Vel → ℝ) (j : Fin 3) (v : Vel) : ℝ :=
  multiplier h v * first h j v

/-- Its second velocity derivative. -/
def entropySecond (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  diagonal h i j v + entropyHess h i j v

namespace EntropySlice

variable {h : Vel → ℝ} (hh : EntropySlice h)
include hh

/-- The logarithm multiplies a weighted decaying field to a decaying field. -/
theorem log_mul {f : Vel → ℝ} (hf : WeightedDecay f) : Decays (fun v => log (h v) * f v) := by
  obtain ⟨_, hC, hc⟩ := hh.log_bound
  exact hf.mul_quadratic (hh.value.continuous.log (fun v => (hh.pos v).ne')) hC hc

/-- The same holds for the entropy multiplier. -/
theorem multiplier_mul {f : Vel → ℝ} (hf : WeightedDecay f) :
    Decays (fun v => multiplier h v * f v) := by
  simp only [multiplier, add_mul, one_mul]
  exact hf.decays.add (hh.log_mul hf)

/-- The logarithmic gradient product has integrable decay. -/
theorem diagonal_decay (i j : Fin 3) : Decays (diagonal h i j) := by
  obtain ⟨C, hC, hc⟩ := hh.grad_bound
  exact (hh.first j).mul_quadratic
    ((hh.first i).continuous.div hh.value.continuous (fun v => (hh.pos v).ne'))
    hC (fun v => hc v i)

/-- The tested Hessian has integrable decay. -/
theorem entropyHess_decay (i j : Fin 3) : Decays (entropyHess h i j) :=
  hh.multiplier_mul (hh.second i j)

/-- Ordinary differentiation gives the logarithmic velocity gradient. -/
theorem hasPartial_log (i : Fin 3) (v : Vel) :
    HasPartial i v (fun w => log (h w)) (logVelocity h v i) := by
  have hi := hasPartial_first hh.smooth i v
  unfold HasPartial at *
  simpa only [zero_smul, add_zero, logVelocity_apply] using
    hi.log (by simpa using (hh.pos v).ne')

/-- First derivative of the entropy density. -/
theorem field_entropy : Field (entropyValue h) (entropyGrad h) := by
  refine ⟨hh.log_mul hh.value, fun i => hh.multiplier_mul (hh.first i), fun i v => ?_⟩
  refine ((hh.hasPartial_log i v).mul (hasPartial_first hh.smooth i v)).congr ?_
  rw [logVelocity_apply, div_mul_cancel₀ _ (hh.pos v).ne', entropyGrad, multiplier, add_mul, one_mul]

/-- Hessian of the entropy density. -/
theorem field_entropyGrad (j : Fin 3) :
    Field (entropyGrad h j) (fun i => entropySecond h i j) := by
  refine ⟨hh.multiplier_mul (hh.first j),
    fun i => (hh.diagonal_decay i j).add (hh.entropyHess_decay i j), fun i v => ?_⟩
  have he : HasPartial i v (multiplier h) (logVelocity h v i) :=
    ((HasPartial.const i v 1).add (hh.hasPartial_log i v)).congr (zero_add _)
  exact he.mul (hasPartial_second hh.smooth i j v)

/-- Testing the double divergence with the entropy density. -/
theorem paired_entropy :
    (∑ i, ∑ j, pairing i j (diagonal h i j) h) +
      (∑ i, ∑ j, pairing i j (entropyHess h i j) h) =
    -(8 * π * ∫ v, entropyValue h v * h v) := by
  have he := hh.field_entropy.paired_div_div_K (ddf := entropySecond h)
    hh.field_entropyGrad hh.value.decays
  have ht (i j : Fin 3) := pairing_add i j (hh.diagonal_decay i j)
    (hh.entropyHess_decay i j) hh.value.decays
  unfold entropySecond at he
  simp only [ht, Finset.sum_add_distrib] at he
  exact he

end EntropySlice
end Landau.Conservation
