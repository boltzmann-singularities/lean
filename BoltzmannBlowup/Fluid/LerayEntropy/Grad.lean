module

public import BoltzmannBlowup.Fluid.LerayEntropy.Reflected
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Grad cutoff and the symmetry of the reflection law

Remark 4 in `sec:conclude` uses the Maxwell angular kernel.
In reflection coordinates it satisfies GSR (1.5) and (1.6) with
exponent zero. Its exact integral is one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- Away from the origin this is precisely the absolute directional cosine over 2π. -/
theorem b_formula {z : Vel} (hz : z ≠ 0) (ω : Normal) :
    b z ω = |⟪‖z‖⁻¹ • z,ω.val⟫| / (2 * π) := by
  rw [b,kernel,incomingUnit,ite_eq_right hz]

/-- Direction reversal does not change the weight. -/
theorem b_neg (z : Vel) (ω : Normal) : b (-z) ω = b z ω := by
  by_cases hz : z = 0
  · rw [hz,neg_zero]
  rw [b_formula hz,b_formula (neg_ne_zero.mpr hz),norm_neg,smul_neg,inner_neg_left,abs_neg]

/-- Pair exchange preserves the relative velocity length and reverses the normal cosine. -/
theorem reflected_cosine (z : Vel) (ω : Normal) :
    ⟪reflect z ω.val,ω.val⟫ = -⟪z,ω.val⟫ := by
  rw [reflect,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ‖ω.val‖ = 1 by simpa only [mem_sphere,dist_zero_right] using ω.property]
  ring

/-- Invariance of the kernel under a collision. -/
theorem b_reflect (z : Vel) (ω : Normal) : b (reflect z ω.val) ω = b z ω := by
  by_cases hz : z = 0
  · simp [hz,reflect]
  have hn := norm_ne_zero_iff.mpr hz
  have hr : reflect z ω.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [reflect_norm]; exact hn)
  rw [b_formula hr,b_formula hz,reflect_norm,real_inner_smul_left,
    reflected_cosine,real_inner_smul_left,mul_neg,abs_neg]

/-- The two symmetries in GSR (1.5), with no exceptional velocities. -/
theorem b_symmetry (v w : Vel) (ω : Normal) :
    b (w-v) ω = b (v-w) ω ∧ b (first v w ω - second v w ω) ω = b (v-w) ω := by
  have he : first v w ω - second v w ω = reflect (v-w) ω.val := by
    unfold first second reflect
    module
  rw [he,b_reflect,← neg_sub,b_neg]
  exact ⟨rfl,rfl⟩

/-- The kernel has unit total angular integral, hence satisfies the lower cutoff bound. -/
theorem b_mass (z : Vel) : (∫ ω, b z ω ∂area) = 1 := by
  simpa [integral_const] using angular z 0 (f := fun _ => 1) measurable_const

/-- Explicit lower bound in GSR (1.6). -/
theorem b_lower (z : Vel) :
    ‖z‖ / (1 + ‖z‖) ≤ ∫ ω, b z ω ∂area := by
  rw [b_mass,div_le_iff₀ (by positivity)]
  linarith

/-- The upper bound is independent of the magnitude of the relative velocity. -/
theorem b_upper (z : Vel) (ω : Normal) :
    b z ω ≤ |⟪incomingUnit z,ω.val⟫| :=
  div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])

private theorem equator {e : Vel} (he : ‖e‖ = 1) :
    ∀ᵐ ω ∂scattering, ⟪e,ω.val⟫ ≠ 0 := by
  let g : ℝ → ℝ≥0∞ := ({0} : Set ℝ).indicator 1
  have hm : Measurable g := measurable_one.indicator (measurableSet_singleton _)
  have hg : (∫⁻ t in Ioo (-1:ℝ) 1, g t) = 0 := by
    rw [show g = ({0} : Set ℝ).indicator 1 from rfl,lintegral_indicator_one
      (measurableSet_singleton _)]
    exact le_antisymm ((Measure.restrict_le_self _).trans (measure_singleton _).le) bot_le
  have hh := lintegral_scattering_inner he hm
  rw [hg,mul_zero] at hh
  have hi : Measurable (fun ω : Normal => g ⟪e,ω.val⟫) := hm.comp (by fun_prop)
  filter_upwards [(lintegral_eq_zero_iff hi).mp hh] with ω hω
  intro hw
  simp [g,hw] at hω

/-- The kernel is strictly positive for almost every normal at each relative velocity. -/
theorem b_positive (z : Vel) : ∀ᵐ ω ∂area, 0 < b z ω := by
  have hs : area ≪ scattering := Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  filter_upwards [hs.ae_le (equator (incoming_unit z))] with ω hω
  exact div_pos (abs_pos.mpr hω) (by positivity)
end BoltzmannBlowup.Fluid.Reflection
