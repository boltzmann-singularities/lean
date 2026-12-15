module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.NormNum

/-!
# Rescaled radial integral in `eq:profile`

Section 2 changes variables to z = log r / log(1/τ). For q = 9/10 the
majorant z^(-q) is integrable even at zero. We integrate the limiting
profile exactly and apply dominated convergence along any countably
generated filter, including sequences of admissible parameter choices.
The almost-everywhere convergence of the Gaussian cutoff, the majorant
and measurability are inputs. No values at exceptional z are required.

§2.7, `eq:profile` (2.9). Main declarations `cutoff_integral` and `cutoff_tendsto`.
-/

@[expose] public section

namespace BoltzmannBlowup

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

/-- Dominated convergence in `eq:profile` (2.9) on the rescaled interval.
The limiting amplitude A and the majorant constant C are independent.
For a fixed direction ω one may take A = A(ω) and C = 2. For angularly
integrated inputs take A equal to the integral of the attenuation and
C = 8π. The pointwise limit is a hypothesis in each case. -/
theorem cutoff_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {c A C : ℝ} (hc : 0 < c) (hc₂ : c ≤ 2)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume.restrict (Ioo (0 : ℝ) 2)))
    (hb : ∀ᶠ i in l, ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 2),
      ‖F i z‖ ≤ C * z ^ (-9 / 10 : ℝ))
    (hlim : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 2), Tendsto (fun i => F i z) l
      (𝓝 (A * (Ioo (0 : ℝ) c).indicator (fun x : ℝ => x ^ (-9 / 10 : ℝ)) z))) :
    Tendsto (fun i => ∫ z in Ioo (0 : ℝ) 2, F i z) l
      (𝓝 (A * (c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  have hi : IntegrableOn (fun z : ℝ => z ^ (-9 / 10 : ℝ)) (Ioo (0 : ℝ) 2) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)
  rw [← cutoff_integral hc hc₂, ← integral_const_mul]
  unfold IntegrableOn at hi
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ => C * z ^ (-9 / 10 : ℝ)) hm hb (hi.const_mul C) hlim

end BoltzmannBlowup
