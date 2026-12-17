module

public import Boltzmann.Collision.Measure

/-!
# Angular integration of the Carleman transformation

For `eq:change` (2.1) in §2, Tonelli first gives `lintegral_change` over
arbitrary s-finite angular measures. Applying it to the norm gives
`integrable_change`. The positive and negative parts then yield the
signed change of variables `integral_change` without a positivity
assumption on either of the two functions.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory
open scoped ENNReal

/-- Incoming collision data as a function on the joint measure space. -/
def before (v : Vel) (p : CollisionPoint) : GainData := incoming v p.1.2 p.1.1 p.2

/-- Outgoing collision data as a function on the joint measure space. -/
def afterGain (v : Vel) (p : CollisionPoint) : GainData := outgoing v p.1.2 p.1.1 p.2

/-- Jacobian c⁻³ of the transformation. -/
def gainJac (p : CollisionPoint) : ℝ := stretch p.1.2 ^ 3

/-- The Jacobian does not change the sign of a test. -/
theorem gainJac_nonneg (p : CollisionPoint) : 0 ≤ gainJac p :=
  (pow_pos (stretch_pos _) _).le

/-- Measurability of the Jacobian. -/
theorem measurable_gainJac : Measurable gainJac := by
  unfold gainJac stretch
  fun_prop

/-- Measurability in the incoming variables. -/
theorem measurable_before (v : Vel) : Measurable (before v) := by
  have h := measurable_incoming.comp (show Measurable
    (fun p : CollisionPoint => (v, p.1.2, p.1.1, p.2)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

/-- Measurability in the outgoing variables. -/
theorem measurable_afterGain (v : Vel) : Measurable (afterGain v) := by
  have h := measurable_outgoing.comp (show Measurable
    (fun p : CollisionPoint => (v, p.1.2, p.1.1, p.2)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

variable {v : Vel} {μ : Measure ℝ} [SFinite μ]

/-- The two orientations of the axis give the same conditional law. -/
theorem azimuth_sub (v z : Vel) : azimuth (v - z) = azimuth (z - v) := by
  rw [← neg_sub z v, azimuth_neg]

/-- Nonnegative Carleman transformation at all angles. -/
theorem lintegral_change (v : Vel) (μ : Measure ℝ) [SFinite μ]
    {F : GainData → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (before v p) ∂angularVolume v μ) =
      ∫⁻ p, ENNReal.ofReal (gainJac p) * F (afterGain v p) ∂angularVolume v μ := by
  have hi : Measurable (fun p => F (before v p)) := hF.comp (measurable_before v)
  have ho : Measurable (fun p => ENNReal.ofReal (gainJac p) * F (afterGain v p)) :=
    measurable_gainJac.ennreal_ofReal.mul (hF.comp (measurable_afterGain v))
  rw [lintegral_angularVolume_swap v μ hi, lintegral_angularVolume_swap v μ ho]
  refine lintegral_congr fun ρ => ?_
  simp only [before, gainJac, afterGain, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_gain v ρ hF]
  congr 1
  exact lintegral_congr fun z => by rw [azimuth_sub v z]

/-- In either parametrisation the gain is absolutely integrable exactly
when it is so in the other one. -/
theorem integrable_change {F : GainData → ℝ} (hF : Measurable F) :
    Integrable (fun p => F (before v p)) (angularVolume v μ) ↔
      Integrable (fun p => gainJac p * F (afterGain v p)) (angularVolume v μ) := by
  have hi : Measurable (fun p => F (before v p)) := hF.comp (measurable_before v)
  have ho : Measurable (fun p => gainJac p * F (afterGain v p)) :=
    measurable_gainJac.mul (hF.comp (measurable_afterGain v))
  simp only [Integrable, hi.aestronglyMeasurable, ho.aestronglyMeasurable, true_and,
    hasFiniteIntegral_iff_norm, norm_mul, Real.norm_of_nonneg (gainJac_nonneg _),
    ENNReal.ofReal_mul (gainJac_nonneg _)]
  rw [lintegral_change v μ (F := fun z => ENNReal.ofReal ‖F z‖) hF.norm.ennreal_ofReal]

/-- Signed change of variables for integrable gains. -/
theorem integral_change {F : GainData → ℝ} (hF : Measurable F)
    (hi : Integrable (fun p => F (before v p)) (angularVolume v μ)) :
    (∫ p, F (before v p) ∂angularVolume v μ) =
      ∫ p, gainJac p * F (afterGain v p) ∂angularVolume v μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((integrable_change hF).mp hi),
    lintegral_change v μ (F := fun z => ENNReal.ofReal (F z)) hF.ennreal_ofReal,
    lintegral_change v μ (F := fun z => ENNReal.ofReal (-F z)) hF.neg.ennreal_ofReal]
  simp only [← mul_neg, ENNReal.ofReal_mul (gainJac_nonneg _)]

end Boltzmann
