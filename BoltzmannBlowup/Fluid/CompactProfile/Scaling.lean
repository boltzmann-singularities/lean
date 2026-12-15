module

public import BoltzmannBlowup.Fluid.CompactProfile.Curve

/-!
# Representing the rescaled paths in X

For `eq:profile`, identify both the smooth and weak formulations of
continuity and uniform nets with literal relative compactness. The
ambient space for smooth profiles is still the full weak derivative
graph, allowing the limits to lose classical differentiability.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

variable {T : ℝ} {w : Field} {dw : Gradient}

/-- Assembling weakly differentiable slices into a family in the
Banach space X, before any continuity or compactness assumption. -/
def weakFamily (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t))
    (r : ↥(scaleRange T)) (s : ↥profileWindow) : X :=
  ofWeak (path T w dw r.val s.val)
    ((hm _ (profile_time r.property s.property)).dilate r.property.1)
    ((hw _ (profile_time r.property s.property)).dilate r.property.1)

/-- Compactness criterion for arbitrary weakly differentiable slices. -/
theorem weak_iff (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t)) :
    RelativeCompact T w ↔
      (∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
        Tendsto (fun t => size (path T w dw r t - path T w dw r s))
          (𝓝[profileWindow] s) (𝓝 0)) ∧
      ∀ δ > (0 : ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
        ∀ r ∈ scaleRange T, ∃ b ∈ R, ∀ s ∈ profileWindow,
          size (path T w dw r s - path T w dw b s) ≤ δ := by
  refine compact_path_iff (d := fun r s b t => size (path T w dw r s - path T w dw b t))
    (weakFamily hm hw) ?_ ?_
  · intro r s
    exact value_ofWeak (path T w dw r.val s.val)
      ((hm _ (profile_time r.property s.property)).dilate r.property.1)
      ((hw _ (profile_time r.property s.property)).dilate r.property.1)
  · intro r s b t
    exact pair_dist _ _ ((hm _ (profile_time r.property s.property)).dilate r.property.1)
      ((hm _ (profile_time b.property t.property)).dilate b.property.1)

/-- Smooth slices give the same compactness criterion, with classical gradients. -/
theorem smooth_iff (hm : ∀ t ∈ Ico 0 T, MemX (w t)) :
    RelativeCompact T w ↔
      (∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
        Tendsto (fun t => xNorm (profilePath T w r t - profilePath T w r s))
          (𝓝[profileWindow] s) (𝓝 0)) ∧
      ∀ δ > (0 : ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
        ∀ r ∈ scaleRange T, ∃ b ∈ R, ∀ s ∈ profileWindow,
          xNorm (profilePath T w r s - profilePath T w b s) ≤ δ := by
  have h (r : ↥(scaleRange T)) (s : ↥profileWindow) : MemX (profilePath T w r.val s.val) :=
    (hm _ (profile_time r.property s.property)).rescale r.property.1
  have hw (r s) := weak_classical ((h r s).1.of_le (by simp))
  let g : ↥(scaleRange T) → ↥profileWindow → X :=
    fun r s => ofWeak _ (finite_classical (h r s)) (hw r s)
  refine compact_path_iff
    (d := fun r s b t => xNorm (profilePath T w r s - profilePath T w b t)) g ?_ ?_
  · intro r s
    exact value_ofWeak _ (finite_classical (h r s)) (hw r s)
  · intro r s b t
    rw [← size_classical, classical_sub (h r s).differentiable (h b t).differentiable]
    exact pair_dist _ _ (finite_classical (h r s)) (finite_classical (h b t))

end BoltzmannBlowup.Fluid.CompactProfile
