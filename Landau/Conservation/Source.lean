module

public import Landau.Conservation.Weak
public import Landau.Conservation.Mass

/-!
# The local reaction term as a concentration limit

Section 4.1, weak form of (1.1) (`eq:Landau`). We rescale the partner
velocity and use two dominated convergence arguments. The mass 8π comes
from the source calculation, and the bound for the outer integral uses
only the moment and boundedness of the distribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Real

namespace Landau.Conservation

/-- The convolution written in units of the regularisation scale. -/
def sourceAvg (δ : ℝ) (h : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ u, source 1 u * h (v - δ • u)

/-- Scaling the relative velocity absorbs the singular prefactor. -/
theorem source_convolution {δ : ℝ} (hδ : 0 < δ) (h : Vel → ℝ) (v : Vel) :
    (∫ w, source δ (v - w) * h w) = sourceAvg δ h v := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun u => source δ u * h (v - u)) δ (hR := hδ.le)
  simp only [show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul, source_smul hδ,
    mul_assoc, integral_const_mul] at he
  rw [← integral_sub_left_eq_self (fun w => source δ (v - w) * h w) volume v]
  simp only [sub_sub_cancel]
  exact (mul_left_cancel₀ (by positivity : (δ ^ 3)⁻¹ ≠ 0) he).symm

variable {h : Vel → ℝ}

/-- The rescaled convolution is bounded uniformly over scales. -/
theorem sourceAvg_bound {C : ℝ} (hc : ∀ u, |h u| ≤ C) (δ : ℝ) (v : Vel) :
    |sourceAvg δ h v| ≤ 8 * π * C := by
  rw [← integral_source_one, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_source_one.mul_const C)
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (source_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hc _) (source_nonneg _ _)

/-- Convolution against the rescaled source converges to the original
function multiplied by 8π. -/
theorem limit_sourceAvg (hh : BoundedCoefficient h) (v : Vel) :
    Tendsto (fun δ => sourceAvg δ h v) (𝓝 0) (𝓝 (8 * π * h v)) := by
  obtain ⟨C, _, hC⟩ := hh.bound
  rw [← integral_source_one, ← integral_mul_const]
  unfold sourceAvg
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_source_one.mul_const C) ?_
  · refine .of_forall fun δ => integrable_source_one.aestronglyMeasurable.mul ?_
    have hc : Continuous (fun u : Vel => h (v - δ • u)) :=
      hh.continuous.comp (show Continuous (fun u : Vel => v - δ • u) by fun_prop)
    exact hc.aestronglyMeasurable
  · refine .of_forall fun δ => .of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (source_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hC _) (source_nonneg _ _)
  refine .of_forall fun u => ?_
  have hc : Continuous (fun δ : ℝ => source 1 u * h (v - δ • u)) :=
    continuous_const.mul (hh.continuous.comp (continuous_const.sub
      (continuous_id.smul continuous_const)))
  simpa only [zero_smul, sub_zero] using hc.tendsto 0

private theorem source_inner {δ : ℝ} (hδ : 0 < δ) (p : Invariant) (h : Vel → ℝ) (v : Vel) :
    (∫ w, sourceIntegrand δ p h (v, w)) = (p.test v * h v) * sourceAvg δ h v := by
  rw [← source_convolution hδ, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [sourceIntegrand, pairWeight]
  ring

namespace Slice

variable (hh : Slice h)
include hh

/-- Integrability of the tested reaction term. -/
theorem integrable_reaction (p : Invariant) :
    Integrable (fun v => p.test v * (8 * π * h v ^ 2)) := by
  have hi := (((hh.value.test p).coeff_mul hh.value.decays.bounded).const_mul (8 * π)).integrable
  refine hi.congr (.of_forall fun v => ?_)
  ring

/-- Limit of the tested source is the local quadratic reaction term in (1.1). -/
theorem limit_source (p : Invariant) :
    Tendsto (fun δ => ∫ z, sourceIntegrand δ p h z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ v, p.test v * (8 * π * h v ^ 2))) := by
  obtain ⟨C, _, hC⟩ := hh.value.decays.bounded.bound
  have hi := (hh.value.test p).integrable.abs.mul_const (8 * π * C)
  let F := fun δ v => ∫ w, sourceIntegrand δ p h (v, w)
  suffices hf : Tendsto (fun δ => ∫ v, F δ v) (𝓝[>] 0)
      (𝓝 (∫ v, p.test v * (8 * π * h v ^ 2))) by
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (integral_prod _ (hh.integrable_source hδ p)).symm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hh.integrable_source hδ p).integral_prod_left.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine .of_forall fun v => ?_
    rw [show F δ v = _ from source_inner hδ p h v, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (sourceAvg_bound hC δ v) (abs_nonneg _)
  refine .of_forall fun v => ?_
  rw [show p.test v * (8 * π * h v ^ 2) = (p.test v * h v) * (8 * π * h v) by ring]
  refine (((limit_sourceAvg hh.value.decays.bounded v).mono_left nhdsWithin_le_nhds).const_mul
    (p.test v * h v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (source_inner hδ p h v).symm

end Slice
end Landau.Conservation
