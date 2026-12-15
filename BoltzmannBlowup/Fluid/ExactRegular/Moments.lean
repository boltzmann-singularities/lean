module

public import BoltzmannBlowup.Fluid.ExactRegular.Comparison
public import BoltzmannBlowup.Fluid.Expansion.Comparison

/-!
# The linear rate for the thermal moments

In `eq:approx`, the density error has one more factor of ε than
the velocity error. Here the bound on the squared velocity-space
discrepancy is proportional to ε², with a coefficient uniform in
the temperature parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular
open Energy

/-- Pass the uniform order ε² bound on the squared fluctuation discrepancy
to the two physical moments, keeping the additional ε in the density. -/
theorem thermal_moment_bound {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ {ε : ℝ} {f g : Vel → ℝ} {u : Vel} {θ A : ℝ},
      0 < ε → Continuous g → SquareBound volume g A →
      SquareBound volume (fun v => g v - sqrtM v * Expansion.lead u θ v) (L * ε^2) →
      (∀ v, f v = M v + ε * sqrtM v * g v) →
      ‖ε⁻¹ • (∫ v, f v • v) - u‖ + ε⁻¹ * |mass f - 1 + ε * θ| ≤ C * ε := by
  obtain ⟨K,hK,hk⟩ := Expansion.moment_comparison
  refine ⟨2 * K * Real.sqrt L,by positivity,?_⟩
  intro ε f g u θ A hε hg hb hd he
  have hh := hk (u := u) (θ := θ) hε hg hb.int hd.nonneg hd.le
  rw [funext he]
  refine (add_le_add hh.2 (mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr hε.le))).trans_eq ?_
  rw [Real.sqrt_mul hL.le, Real.sqrt_sq hε.le]
  field_simp
  ring

/-- Continuity in the supremum norm with an arbitrary real velocity weight. -/
theorem RegularGas.dependence_real {ε S : ℝ} {G : ℝ → Gas} (h : RegularGas ε S G)
    (r : ℝ) (a : ℝ) (ha : a ∈ parameters ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[parameters ε] a, ∀ t ∈ Icc 0 S, ∀ x v,
      bracket v ^ r * |G b t x v - G a t x v| ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_ge r
  filter_upwards [h.dependence k a ha δ hδ] with b hb t ht x v
  have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hp := Real.rpow_le_rpow_of_exponent_le hv hk
  rw [Real.rpow_natCast] at hp
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (hb t ht x v)

end BoltzmannBlowup.Fluid.Thermal
