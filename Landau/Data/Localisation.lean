module

public import Landau.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The algebraic localisation

Section 1, equation (1.2) (`eq:data`). The radial factor Φ decays like
the inverse tenth power at infinity. `integrable_Phi` uses the
Japanese-bracket integrability test in dimension three.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

/-- The localisation in the profile is integrable on Euclidean three-space. -/
theorem integrable_Phi : Integrable Phi := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vel) (μ := volume)
    (r := 10) (by norm_num [Vel])
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖ ^ 2) ^ (-(10 : ℝ) / 2) = Phi y
  rw [show -(10 : ℝ) / 2 = -(5 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_ofNat, Phi, one_div]

end Landau
