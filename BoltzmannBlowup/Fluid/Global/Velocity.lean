module

public import BoltzmannBlowup.Fluid.Global.Cost
public import BoltzmannBlowup.Fluid.Capped.Velocity
public import BoltzmannBlowup.Fluid.Moments.Logarithm
public import BoltzmannBlowup.Fluid.Renormalized.Young

/-!
# A local entropy and dissipation bound

Remark 4 (`sec:conclude`). For each position and time, only the entropy
and the capped entropy production enter the comparison. Both are
nonnegative integrable functions in the velocity variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

/-- The regularity available at fixed time and position in the capped approximations. -/
structure Slice (f : Vel → ℝ) : Prop where
  /-- A pointwise velocity bound, allowed to depend on the approximation. -/
  decay : ∃ B, Capped.Slice B f
  /-- Strict positivity of the approximating solution. -/
  positive : ∀ v, 0 < f v
  /-- Finiteness of the entropy integral on the velocity slice. -/
  entropy : Integrable (fun v => entropyTerm v (f v))
  /-- Absolute convergence of the collision production integral. -/
  production : Integrable (Moments.production f) (volume.prod collisionMeasure)

/-- Entropy per unit spatial volume. -/
def localEntropy (f : Vel → ℝ) := ∫ v, entropyTerm v (f v)

/-- Dissipation per unit spatial volume, including the cap. -/
def localDissipation (a : ℝ) (f : Vel → ℝ) :=
  ∫ p, Capped.factor a (mass f) * Moments.production f p ∂volume.prod collisionMeasure

/-- Total local comparison bound. -/
def budget (a : ℝ) (f : Vel → ℝ) := localEntropy f + localDissipation a f

variable {a : ℝ} {f : Vel → ℝ}

namespace Slice

/-- Measurability in velocity. -/
theorem meas (h : Slice f) : Measurable f := h.decay.choose_spec.meas

/-- Absolute integrability in velocity. -/
theorem integrable (h : Slice f) : Integrable f := h.decay.choose_spec.integrable

/-- Nonnegative approximations. -/
theorem nonneg (h : Slice f) (v) : 0 ≤ f v := (h.positive v).le

/-- Nonnegative velocity mass. -/
theorem mass_nonneg (h : Slice f) : 0 ≤ mass f := integral_nonneg h.nonneg

/-- Nonnegativity of local entropy. -/
theorem entropy_nonneg (h : Slice f) : 0 ≤ localEntropy f :=
  integral_nonneg fun v => Moments.entropyTerm_nonneg _ (h.positive v)


/-- Nonnegativity of the dissipation including the density cap. -/
theorem dissipation_nonneg (h : Slice f) (ha : 0 < a) : 0 ≤ localDissipation a f :=
  integral_nonneg_of_ae ((Renormalized.production_ae (.of_forall h.nonneg)).mono
    fun _ hp => mul_nonneg (Capped.factor_pos ha h.mass_nonneg).le hp)

/-- The budget controls entropy alone. -/
theorem entropy_le (h : Slice f) (ha : 0 < a) : localEntropy f ≤ budget a f :=
  le_add_of_nonneg_right (h.dissipation_nonneg ha)

/-- Nonnegativity of the total comparison bound. -/
theorem budget_nonneg (h : Slice f) (ha : 0 < a) : 0 ≤ budget a f :=
  h.entropy_nonneg.trans (h.entropy_le ha)

/-- A sublinear bound for the density in terms of entropy. -/
theorem mass_bound (h : Slice f) {δ : ℝ} (hδ : 0 < δ) :
    mass f ≤ δ * localEntropy f + δ * Real.exp δ⁻¹ := by
  have j := integrable_M.const_mul (δ * Real.exp δ⁻¹)
  have i := h.entropy.const_mul δ
  have b := integral_mono h.integrable (i.add j)
    (fun v => Renormalized.density_dom v (h.nonneg v) hδ)
  simp only [Pi.add_apply] at b
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_M, mul_one] at b
  exact b

end Slice

end Global

end BoltzmannBlowup.Fluid
