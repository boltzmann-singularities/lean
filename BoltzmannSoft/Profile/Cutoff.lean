module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.NormNum

/-!
# Rescaled radial integral in `eq:profile` (2.10)

For q = 9/10 the radial density z^(−q) is integrable near zero.
The calculation `cutoff_integral` evaluates the limiting coefficient
on the finite interval in §2.5. We use it also on the entire positive
ray, since the limit vanishes above the cutoff.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section

namespace BoltzmannSoft

open Filter MeasureTheory Set Topology

/-- The integral of the limiting profile in `eq:profile` gives the coefficient
c^(1-q)/(1-q), before the angular factor and the amplitude d. -/
theorem cutoff_integral {c : ℝ} (hc : 0 < c) (hc₂ : c ≤ 2) :
    (∫ z in Ioo (0 : ℝ) 2, (Ioo (0 : ℝ) c).indicator
      (fun x : ℝ => x ^ (-9 / 10 : ℝ)) z) =
      c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10) := by
  have hsub : Ioo (0 : ℝ) c ⊆ Ioo (0 : ℝ) 2 :=
    fun _ hx => ⟨hx.1, hx.2.trans_le hc₂⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -9 / 10)),
    Real.zero_rpow (by norm_num : (-9 / 10 : ℝ) + 1 ≠ 0), sub_zero,
    show (-9 / 10 : ℝ) + 1 = 1 - 9 / 10 by norm_num]

end BoltzmannSoft
