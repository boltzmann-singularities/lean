module

public import BoltzmannBlowup.Fluid.Parabolic.Scale
public import BoltzmannBlowup.Fluid.Hydro.Space
public import BoltzmannBlowup.Fluid.Space.Rescale

/-!
# Energy of the rescaled initial velocity

For §6, `sec:conclude`, the exponent of the kinetic energy under
parabolic rescaling is minus one in dimension three. Compact support
also gives a common integrable bound for the changes of the initial
velocity, in both L¹ and L².
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Parabolic

variable {T : ℝ} {u : Field}

/-- The initial fluid velocity is continuous and compactly supported. -/
theorem initial (hT : 0 < T) (h : NS T u) :
    Continuous (u 0) ∧ HasCompactSupport (u 0) := by
  obtain ⟨_, hs, _, h'⟩ := h.slab ⟨le_rfl, hT⟩
  exact ⟨(h'.smooth (left_mem_Icc.mpr hs.1.le)).continuous, h'.compact⟩

/-- The initial energy is finite. -/
theorem energy_integrable (hT : 0 < T) (h : NS T u) :
    Integrable (fun x => ‖u 0 x‖ ^ 2) := by
  obtain ⟨_, hs, _, h'⟩ := h.slab ⟨le_rfl, hT⟩
  exact (h'.memLp_two (left_mem_Icc.mpr hs.1.le)).norm.integrable_sq

/-- The explicit initial value of a comparison field. -/
theorem rescaled_zero (u : Field) (n : ℕ) (x : Vel) :
    rescaled u n 0 x = b n • u 0 (b n • x) := by
  rw [rescaled, changeVelocity, mul_zero]

/-- Finiteness of every comparison energy. -/
theorem scaled_integrable (hT : 0 < T) (h : NS T u) (n : ℕ) :
    Integrable (fun x => ‖rescaled u n 0 x‖ ^ 2) := by
  simp only [rescaled_zero, norm_smul, mul_pow]
  exact ((energy_integrable hT h).comp_smul (b_pos n).ne').const_mul _

/-- The factor from the amplitude squared cancels two powers from the volume. -/
theorem energy_eq (u : Field) (n : ℕ) :
    (∫ x, ‖rescaled u n 0 x‖ ^ 2) = (b n)⁻¹ * (∫ x, ‖u 0 x‖ ^ 2) := by
  have hb := b_pos n
  simp only [rescaled_zero, norm_smul, Real.norm_of_nonneg hb.le, mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => ‖u 0 x‖ ^ 2) (b n) (hR := hb.le),
    show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul]
  field_simp

/-- The target entropy for the comparison fields tends to the prescribed kinetic energy. -/
theorem energy_limit (u : Field) :
    Tendsto (fun n => (∫ x, ‖rescaled u n 0 x‖ ^ 2) / 2) atTop
      (𝓝 ((∫ x, ‖u 0 x‖ ^ 2) / 2)) := by
  simp only [energy_eq]
  simpa only [inv_one, one_mul] using
    (((b_limit.inv₀ one_ne_zero).mul_const (∫ x, ‖u 0 x‖ ^ 2)).div_const 2)

/-- Pointwise convergence of the rescaled initial velocities. -/
theorem initial_limit (hT : 0 < T) (h : NS T u) (x : Vel) :
    Tendsto (fun n => rescaled u n 0 x) atTop (𝓝 (u 0 x)) := by
  have hi := (initial hT h).1
  have ht := b_limit.smul ((hi.tendsto _).comp (b_limit.smul_const x))
  simpa only [Function.comp_def, rescaled_zero, one_smul] using ht

/-- A common Lᵖ majorant for the changes of the initial velocity. -/
theorem initial_bound (hT : 0 < T) (h : NS T u) (p : ℝ≥0∞) :
    ∃ G : Vel → ℝ, MemLp G p volume ∧ ∀ n x, ‖rescaled u n 0 x - u 0 x‖ ≤ G x := by
  obtain ⟨hi, hk⟩ := initial hT h
  obtain ⟨G, hg, hG⟩ := compact_dilation_bound hi hk (p := p) (by norm_num : 0 < (1:ℝ)/2)
  refine ⟨_, hg.add hg, fun n x => (norm_sub_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [rescaled_zero, norm_smul, Real.norm_of_nonneg (b_pos n).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b_lt_one n).le).trans
      (hG _ (half_le_b n) x)
  · simpa only [one_smul] using hG 1 (by norm_num) x

/-- Convergence in energy space of the rescaled initial velocity. -/
theorem l2_limit (hT : 0 < T) (h : NS T u) :
    Tendsto (fun n => ∫ x, ‖rescaled u n 0 x - u 0 x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨G, hg, hG⟩ := initial_bound hT h 2
  have hi := (initial hT h).1
  conv_rhs => rw [← integral_zero Vel ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence (fun x => G x ^ 2) (fun n => ?_)
    hg.integrable_sq (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp only [rescaled_zero]
    exact (show Continuous (fun x => ‖b n • u 0 (b n • x) - u 0 x‖ ^ 2) by
      fun_prop).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG n x) _
  · simpa using ((initial_limit hT h x).sub_const (u 0 x)).norm.pow 2

end BoltzmannBlowup.Fluid.Parabolic
