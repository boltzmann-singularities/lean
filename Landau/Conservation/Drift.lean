module

public import Landau.Conservation.Field
public import Landau.Conservation.Pair

/-!
# The singular limit of the drift

Sections 1.1 and 4.1, (1.1) (`eq:Landau`). The first derivative of
the Coulomb matrix has an integrable singularity of order two.
Dominated convergence transfers the regularised integrations by parts
to the true kernel and the explicit drift.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology

namespace Landau.Conservation

/-- The drift vector in §1.1, in coordinates. -/
def coulombDrift (i : Fin 3) (u : Vel) : ℝ := -2 * u i / ‖u‖ ^ 3

/-- Domination of the drift, uniform in the parameter. -/
theorem abs_drift_le (δ : ℝ) (i : Fin 3) (u : Vel) :
    |drift δ i u| ≤ 2 * (‖u‖ ^ 2)⁻¹ := by
  by_cases hu : u = 0
  · simp [drift, hu]
  have hn := norm_pos_iff.mpr hu
  have hr := hn.trans_le (norm_le_radius δ u)
  have hi : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i
  rw [drift, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (pow_pos hr 3)]
  refine (div_le_div₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le)
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)) (pow_pos hn 3)
    (pow_le_pow_left₀ hn.le (norm_le_radius δ u) 3)).trans_eq ?_
  field_simp

/-- The explicit formula for the drift is the pointwise limit. -/
theorem tendsto_drift (i : Fin 3) (u : Vel) :
    Tendsto (fun δ => drift δ i u) (𝓝 0) (𝓝 (coulombDrift i u)) := by
  by_cases hu : u = 0
  · simp [drift, coulombDrift, hu]
  have hc : Continuous (fun δ => radius δ u) := by unfold radius; fun_prop
  have he : Tendsto (fun δ => radius δ u ^ 3) (𝓝 0) (𝓝 (‖u‖ ^ 3)) := by
    simpa only [radius_zero] using (hc.tendsto 0).pow 3
  exact tendsto_const_nhds.div he (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))

private def nearSq (u : Vel) : ℝ :=
  (ball (0 : Vel) 1).indicator (fun v => (‖v‖ ^ 2)⁻¹) u

private theorem integrable_nearSq : Integrable nearSq := by
  have h : IntegrableOn (fun u : Vel => (‖u‖ ^ 2)⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by norm_num [Vel])
      (by norm_num [Vel]) (.of_forall fun z => ?_)
      (measurable_norm.pow_const (2 : ℕ)).inv.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      Real.rpow_two]
  exact h.integrable_indicator measurableSet_ball

private theorem inv_norm_sq_le (u : Vel) : (‖u‖ ^ 2)⁻¹ ≤ nearSq u + 1 := by
  by_cases h : ‖u‖ < 1
  · have hu : u ∈ ball (0 : Vel) 1 := by simpa using h
    rw [nearSq, Set.indicator_of_mem hu]
    exact le_add_of_nonneg_right zero_le_one
  have hu : u ∉ ball (0 : Vel) 1 := by simpa using h
  rw [nearSq, Set.indicator_of_notMem hu, zero_add]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_gt h))

namespace Decays

variable {f : Vel → ℝ} (hf : Decays f)
include hf

/-- Absolute integrability of the majorant with the drift singularity. -/
theorem integrable_inv_sq (w : Vel) :
    Integrable (fun v => (‖v - w‖ ^ 2)⁻¹ * |f v|) := by
  obtain ⟨C, _, hC⟩ := hf.bounded.bound
  have hi := (integrable_nearSq.comp_sub_left w).mul_bdd (g := fun v => |f v|) (c := C)
    hf.continuous.abs.aestronglyMeasurable (.of_forall fun v => by simpa using hC v)
  refine (hi.add hf.integrable.abs).mono'
    ((((measurable_id.sub measurable_const).norm.pow_const (2 : ℕ)).inv.mul
      hf.continuous.abs.measurable).aestronglyMeasurable) (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_sub_rev]
  simpa only [add_mul, one_mul, Pi.add_apply] using
    mul_le_mul_of_nonneg_right (inv_norm_sq_le (w - v)) (abs_nonneg (f v))

/-- Absolute convergence of the singular drift integral. -/
theorem integrable_drift (w : Vel) (i : Fin 3) :
    Integrable (fun v => coulombDrift i (v - w) * f v) := by
  have hi : Measurable (fun v : Vel => coulombDrift i (v - w)) := by
    unfold coulombDrift
    fun_prop
  refine ((hf.integrable_inv_sq w).const_mul 2).mono'
    (hi.mul hf.continuous.measurable).aestronglyMeasurable (.of_forall fun v => ?_)
  have he : coulombDrift i (v - w) = drift 0 i (v - w) := by
    rw [coulombDrift, drift, radius_zero]
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc, he]
  exact mul_le_mul_of_nonneg_right (abs_drift_le _ _ _) (abs_nonneg _)

/-- Removing the regularisation from a single drift integral. -/
theorem limit_drift (w : Vel) (i : Fin 3) :
    Tendsto (fun δ => ∫ v, drift δ i (v - w) * f v) (𝓝[>] 0)
      (𝓝 (∫ v, coulombDrift i (v - w) * f v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((hf.integrable_inv_sq w).const_mul 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hf.coeff_mul ((bounded_drift hδ i).shift w)).continuous.aestronglyMeasurable
  · refine .of_forall fun δ => .of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_drift_le _ _ _) (abs_nonneg _)
  exact .of_forall fun v =>
    ((tendsto_drift i (v - w)).mono_left nhdsWithin_le_nhds).mul_const (f v)

/-- Removing the regularisation from a single matrix entry integral. -/
theorem limit_reg (w : Vel) (i j : Fin 3) :
    Tendsto (fun δ => ∫ v, reg δ i j (v - w) * f v) (𝓝[>] 0)
      (𝓝 (∫ v, K (v - w) i j * f v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hf.finiteCollision w).potential.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hf.coeff_mul ((bounded_reg hδ i j).shift w)).continuous.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine .of_forall fun v => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [norm_sub_rev w v]
    exact mul_le_mul_of_nonneg_right (abs_reg_le_inv hδ i j _) (abs_nonneg _)
  exact .of_forall fun v =>
    ((tendsto_reg i j (v - w)).mono_left nhdsWithin_le_nhds).mul_const (f v)

end Decays
end Landau.Conservation
