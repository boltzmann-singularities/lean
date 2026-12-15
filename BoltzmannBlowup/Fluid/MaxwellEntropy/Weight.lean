module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Main
public import BoltzmannBlowup.Fluid.Energy.Squares

/-!
# Two square integrable factors for the preparation error

The common compact spatial support in `sec:conclude` permits a
direct estimate of the linearised data in the weighted phase norm.
The velocity weight is absorbed by one square root of M.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Energy Expansion

namespace WeightedInitial

variable {u : Vel → Vel} {ψ : Vel → ℝ} {U : Field} {θ : ℝ → Vel → ℝ} {ε a : ℝ}

/-- Common test multiplier on the union of the two spatial supports. -/
def test (u : Vel → Vel) (ψ : Vel → ℝ) (z : Phase) : ℝ :=
  (tsupport u ∪ tsupport ψ).indicator (fun _ => 1) z.1 *
    (sqrtM z.2 * (1 + ‖z.2‖^2))

/-- The contribution of the temperature to the first variation of the gas. -/
def thermal (ψ : Vel → ℝ) (z : Phase) : ℝ :=
  ψ z.1 * (sqrtM z.2 * C z.2)

/-- Fluctuation after subtracting the pure velocity mode. -/
def difference (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (z : Phase) : ℝ :=
  datum ε u ψ a z.1 z.2 - sqrtM z.2 * ⟪z.2,u z.1⟫

private theorem gaussian_bound {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    ∃ B : ℝ, SquareBound volume (fun v => sqrtM v * f v) B := by
  have hm := continuous_sqrtM.measurable.mul hf.1.continuous.measurable
  exact ⟨_,SquareBound.of_int hm (memLp_sqrtM_mul hf).integrable_sq⟩

private theorem support_bound {K : Set Vel} (hk : IsCompact K) :
    ∃ B : ℝ, SquareBound volume (K.indicator (fun _ => 1)) B := by
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_ne_top)
  refine ⟨_,SquareBound.of_int (measurable_const.indicator hk.measurableSet) (hi.congr ?_)⟩
  exact .of_forall fun x => by by_cases hx : x ∈ K <;> simp [hx]

/-- The weight needed for the velocity moment is square integrable. -/
theorem test_bound (hk : HasCompactSupport u) (hp : Seed ψ) :
    ∃ B : ℝ, SquareBound (volume.prod volume) (test u ψ) B := by
  obtain ⟨_,hx⟩ := support_bound (hk.isCompact.union hp.compact.isCompact)
  obtain ⟨_,hv⟩ := gaussian_bound ((Function.HasTemperateGrowth.const (1:ℝ)).add
    (Function.hasTemperateGrowth_norm_sq Vel))
  exact ⟨_,hx.tensor hv⟩

/-- The leading temperature contribution has a finite phase square integral. -/
theorem thermal_bound (hp : Seed ψ) :
    ∃ B : ℝ, SquareBound (volume.prod volume) (thermal ψ) B := by
  have hc := hp.smooth.continuous
  have hi : Integrable (fun x => ψ x ^ 2) := by
    simp only [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport hp.compact.mul_right
  obtain ⟨_,hv⟩ := gaussian_bound temperate_C
  exact ⟨_,(SquareBound.of_int hc.measurable hi).tensor hv⟩

/-- The weighted phase integrand agrees exactly with the norm of a product. -/
theorem phase_eq (he : 0 < ε) (U : Field) (ψ : Vel → ℝ) (a : ℝ) (z : Phase) :
    phaseWeight 2 (Regular.initialError ε U (fun _ => initial ε (U 0) ψ a)) z =
      ‖test (U 0) ψ z * difference ε (U 0) ψ a z‖ := by
  rcases z with ⟨x,v⟩
  by_cases hx : x ∈ tsupport (U 0) ∪ tsupport ψ
  · have hv : ε⁻¹ * (initial ε (U 0) ψ a x v - M v) - M v * ⟪v,U 0 x⟫ =
        sqrtM v * difference ε (U 0) ψ a (x,v) := by
      have hs := sqrtM_pos v
      simp only [difference,datum]
      rw [mul_sub (sqrtM v),← mul_assoc (sqrtM v) (sqrtM v),← sq,sqrtM_sq]
      field_simp
    simp only [phaseWeight,Regular.initialError,Real.rpow_two,bracket_sq,hv,test,
      indicator_of_mem hx,one_mul,Real.norm_eq_abs]
    simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖^2)]
    ring
  · have hu : U 0 x = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp hx).1
    have hp : ψ x = 0 := image_eq_zero_of_notMem_tsupport (not_or.mp hx).2
    simp [phaseWeight,Regular.initialError,initial_outside hu hp,hu,test,hx]

end WeightedInitial

end BoltzmannBlowup.Fluid.Thermal
