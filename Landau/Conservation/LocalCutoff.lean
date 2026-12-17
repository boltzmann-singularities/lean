module

public import Landau.Conservation.LocalLaw
public import Landau.Construction.Delay

/-!
# The spatial cut-off used in the local conservation laws

Section 4.1, after (1.3) (`eq:profile`). A smooth bump at radius J
has its differential supported in the annulus J ≤ ‖x‖ ≤ 2J. On that
annulus the derivative in the transport direction is uniformly
bounded by a multiple of the moving spatial bracket on each time slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau.Conservation

/-- The smooth cut-off on position space, with inner radius J and
outer radius 2J for J positive. -/
def spatialCutoff (J : ℝ) (x : Vel) : ℝ := unitBump (E := Vel) (J⁻¹ • x)

/-- The range of each member of the cut-off family. -/
theorem spatialCutoff_mem (J : ℝ) (x : Vel) :
    spatialCutoff J x ∈ Icc (0:ℝ) 1 :=
  ⟨(unitBump (E := Vel)).nonneg, (unitBump (E := Vel)).le_one⟩

/-- Smoothness in position at every scale. -/
theorem spatialCutoff_smooth (J : ℝ) : ContDiff ℝ ∞ (spatialCutoff J) :=
  (unitBump (E := Vel)).contDiff.comp (show ContDiff ℝ ∞ (fun x : Vel => J⁻¹ • x) by fun_prop)

variable {J : ℝ} {x : Vel}

/-- The cut-off equals one on the inner closed ball. -/
theorem spatialCutoff_one (hJ : 0 < J) (hx : ‖x‖ ≤ J) : spatialCutoff J x = 1 := by
  unfold spatialCutoff
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ hJ).mpr (by simpa [unitBump] using hx)

/-- The cut-off is zero on and outside the outer sphere. -/
theorem spatialCutoff_zero (hJ : 0 < J) (hx : 2 * J ≤ ‖x‖) : spatialCutoff J x = 0 := by
  unfold spatialCutoff
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (le_inv_mul_iff₀ hJ).mpr (by simpa [unitBump, mul_comm] using hx)

/-- The gradient is supported in the closed annulus. -/
theorem spatialCutoff_deriv_zero (hJ : 0 < J) (hx : ‖x‖ < J ∨ 2 * J < ‖x‖) :
    fderiv ℝ (spatialCutoff J) x = 0 := by
  rcases hx with hx | hx
  · have h : spatialCutoff J =ᶠ[𝓝 x] Function.const Vel 1 := by
      filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy
      exact spatialCutoff_one hJ (le_of_lt hy)
    rw [h.fderiv_eq, fderiv_const]
    rfl
  · have h : spatialCutoff J =ᶠ[𝓝 x] Function.const Vel 0 := by
      filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
      exact spatialCutoff_zero hJ (le_of_lt hy)
    rw [h.fderiv_eq, fderiv_const]
    rfl

/-- Differentiating the spatial cut-off costs at most A/J in operator norm. -/
theorem spatialCutoff_deriv_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ℝ, 0 < J → ∀ x : Vel, ‖fderiv ℝ (spatialCutoff J) x‖ ≤ A / J := by
  let b : Vel → ℝ := unitBump (E := Vel)
  have h₀ : HasCompactSupport b := (unitBump (E := Vel)).hasCompactSupport
  have h₁ : ContDiff ℝ ∞ b := (unitBump (E := Vel)).contDiff
  obtain ⟨A, ha, hA⟩ := h₀.exists_bound_iteratedFDeriv h₁ 1
  refine ⟨A, ha, fun J hJ x => ?_⟩
  have h := hA 1 le_rfl (J⁻¹ • x)
  rw [norm_iteratedFDeriv_one] at h
  have hd : HasFDerivAt (spatialCutoff J)
      ((fderiv ℝ b (J⁻¹ • x)).comp (J⁻¹ • ContinuousLinearMap.id ℝ Vel)) x :=
    ((h₁.differentiable (by simp) _).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul J⁻¹)
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_id, mul_one,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The key annulus estimate converts a potential third velocity moment
into one power of the moving spatial bracket. -/
theorem norm_div_radius_le {T t : ℝ} (hT : T < 1) (ht : t ≤ T)
    (hJ : 1 ≤ J) (hx : ‖x‖ ≤ 2 * J) (v : Vel) :
    ‖v‖ / J ≤ 3 / (1 - T) * bracket (x + (1 - t) • v) := by
  let y := x + (1 - t) • v
  have h₀ := sub_pos.mpr hT
  have h₁ := sub_pos.mpr (ht.trans_lt hT)
  have hJ' := zero_lt_one.trans_le hJ
  have h₂ : (1 - t) * ‖v‖ ≤ ‖y‖ + ‖x‖ := by
    simpa only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h₁] using
      norm_sub_le (x + (1 - t) • v) x
  have h₃ : (1 - T) * (‖v‖ / J) ≤ bracket y + 2 := by
    rw [← mul_div_assoc]
    calc
      _ ≤ (‖y‖ + ‖x‖) / J := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) (norm_nonneg _)).trans h₂) hJ'.le
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add ((div_le_self (norm_nonneg _) hJ).trans (norm_le_bracket _))
          ((div_le_iff₀ hJ').mpr hx)
  rw [div_mul_eq_mul_div, le_div_iff₀ h₀, mul_comm]
  linarith only [h₃, one_le_bracket y]

/-- On a closed slab the derivative in direction v is bounded by a
fixed multiple of the moving position bracket, uniformly for J ≥ 1. -/
theorem spatialCutoff_transport_bound {T : ℝ} (hT : T < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ℝ, 1 ≤ J → ∀ t : ℝ, t ≤ T → ∀ x v : Vel,
      |fderiv ℝ (spatialCutoff J) x v| ≤ A * bracket (x + (1 - t) • v) := by
  obtain ⟨A, hA, ha⟩ := spatialCutoff_deriv_bound
  have hδ := sub_pos.mpr hT
  refine ⟨A * (3 / (1 - T)), by positivity, fun J hJ t ht x v => ?_⟩
  have hJ' := zero_lt_one.trans_le hJ
  by_cases hx : ‖x‖ ≤ 2 * J
  · rw [← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha J hJ' x) (norm_nonneg _))).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_div_radius_le hT ht hJ hx v) hA
  rw [spatialCutoff_deriv_zero hJ' (.inr (lt_of_not_ge hx)), zero_apply,
    abs_zero]
  exact mul_nonneg (by positivity) (bracket_pos _).le

end Landau.Conservation
