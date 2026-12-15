module

public import BoltzmannBlowup.Fluid.Classical.Frame
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A smooth local family of similarities

Section 5, `eq:control`. On the exterior of the focusing cone one solves
for ordinary derivatives using similarities of the transported position.
We use two line reflections to realise a small displacement of any unit
vector. The formulas extend smoothly in all parameters, so uniform jet
bounds follow by compactness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Chart

open scoped InnerProductSpace

/-- Regularising bump at the origin. -/
def core : ContDiffBump (0 : Vel) := ⟨1/4,1/2,by norm_num,by norm_num⟩

/-- Cutoff restricting the size of a displacement. -/
def cutoff : ContDiffBump (0 : Vel) := ⟨1/8,1/4,by norm_num,by norm_num⟩

/-- A positive smooth regularisation of the squared norm. -/
def safe (u : Vel) := ‖u‖ ^ 2 + core u

/-- A small bounded displacement equal to the given displacement locally. -/
def step (d : Vel) := cutoff d • d

/-- The step map is smooth. -/
theorem step_smooth : ContDiff ℝ ∞ step := cutoff.contDiff.smul contDiff_id

/-- Uniform smallness of the displacement. -/
theorem step_le (d : Vel) : ‖step d‖ ≤ 1 / 4 := by
  rcases le_total ‖d‖ (1/4) with h|h
  · rw [step, norm_smul, Real.norm_of_nonneg cutoff.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) cutoff.le_one).trans h
  · rw [step, cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact h),zero_smul,norm_zero]
    norm_num

/-- The displacement is exact near the origin. -/
theorem step_eq : step =ᶠ[𝓝 0] id := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : Vel) cutoff.rIn_pos] with d hd
  rw [step,cutoff.one_of_mem_closedBall hd,one_smul,id_eq]

/-- The squared norm is unchanged away from zero. -/
theorem safe_eq {u : Vel} (hu : 1 / 2 ≤ ‖u‖) : safe u = ‖u‖ ^ 2 := by
  rw [safe,core.zero_of_le_dist (by rw [dist_zero_right]; exact hu),add_zero]

/-- Global positivity of the regularised square. -/
theorem safe_pos (u : Vel) : 0 < safe u := by
  rcases eq_or_ne u 0 with rfl|h
  · rw [safe,core.one_of_mem_closedBall (Metric.mem_closedBall_self core.rIn_pos.le)]
    positivity
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) _) core.nonneg

/-- Smoothness of the regularised square. -/
theorem safe_smooth : ContDiff ℝ ∞ safe := (contDiff_id.norm_sq ℝ).add core.contDiff

/-- Regularised reflection in the line through `u`. -/
def mirror (u : Vel) : Vel →L[ℝ] Vel :=
  (2 / safe u) • (InnerProductSpace.rankOne ℝ u u) -
    ContinuousLinearMap.id ℝ Vel

/-- The regularised formula agrees with the true linear isometry on all
vectors used in the local chart. -/
theorem mirror_apply {u : Vel} (hu : 1 / 2 ≤ ‖u‖) (v : Vel) :
    mirror u v = (ℝ ∙ u).reflection v := by
  simp only [mirror, safe_eq hu, sub_apply, smul_apply,
    InnerProductSpace.rankOne_def, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [smul_smul, two_smul ℕ, ← add_smul]
  congr 2
  ring

/-- Smooth dependence on the reflecting vector. -/
theorem mirror_smooth : ContDiff ℝ ∞ mirror := by
  have hs : ContDiff ℝ ∞ (fun u => 2 / safe u) :=
    contDiff_const.div safe_smooth (fun u => (safe_pos u).ne')
  have hi : ContDiff ℝ ∞ (fun u : Vel => innerSL ℝ u) :=
    (show Vel →L[ℝ] Vel →L[ℝ] ℝ from innerSL ℝ).contDiff
  have hj : ContDiff ℝ ∞ (fun u : Vel => ContinuousLinearMap.toSpanSingleton ℝ u) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ Vel).contDiff
  have hu : ContDiff ℝ ∞ (fun u : Vel => InnerProductSpace.rankOne ℝ u u) := by
    simp only [InnerProductSpace.rankOne_def']
    exact hj.clm_comp hi
  have hv : ContDiff ℝ ∞ (fun u : Vel =>
      (2 / safe u) • (InnerProductSpace.rankOne ℝ u u)) := hs.smul hu
  exact hv.sub (contDiff_const (c := ContinuousLinearMap.id ℝ Vel))

/-- Magnitude of the displaced unit vector. -/
def size (e d : Vel) : ℝ := Real.sqrt (safe (e + step d))

/-- Normalised displaced vector. -/
def unit (e d : Vel) : Vel := (size e d)⁻¹ • (e + step d)

/-- A dilation times a product of two line reflections. -/
def matrix (e d : Vel) : Vel →L[ℝ] Vel :=
  size e d • (mirror (e + unit e d)).comp (mirror e)

/-- Strict positivity of the scale. -/
theorem size_pos (e d : Vel) : 0 < size e d := Real.sqrt_pos.mpr (safe_pos _)

/-- Joint smoothness of the scale. -/
theorem size_smooth : ContDiff ℝ ∞ (Function.uncurry size) :=
  (safe_smooth.comp (contDiff_fst.add (step_smooth.comp contDiff_snd))).sqrt
    (fun _ => (safe_pos _).ne')

/-- Joint smoothness of the normalized displacement. -/
theorem unit_smooth : ContDiff ℝ ∞ (Function.uncurry unit) :=
  (size_smooth.inv (fun z => (size_pos z.1 z.2).ne')).smul
    (contDiff_fst.add (step_smooth.comp contDiff_snd))

/-- Joint smoothness of the matrix. -/
theorem matrix_smooth : ContDiff ℝ ∞ (Function.uncurry matrix) :=
  size_smooth.smul ((mirror_smooth.comp (contDiff_fst.add unit_smooth)).clm_comp
    (mirror_smooth.comp contDiff_fst))

end Chart
end BoltzmannBlowup.Fluid.Classical
