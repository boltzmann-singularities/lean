module

public import BoltzmannSoft.Plane.Angular.Normalisation
public import BoltzmannSoft.Plane.Angular.Arcs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An angular average vanishing at high relative speed

Remark 4 on dimension two. In the planar analogue of §2.5, `eq:gain` (2.9), the
two arcs shrink to a null set. The factor `cap` bounds the slower outgoing profile
by a power of 1 + r²(1−|μ|). Dominated convergence for circular measure gives
`mean_tendsto_zero` for each fixed density b. The averaging axis is arbitrary by
rotational invariance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannSoft.Plane.AngularGain

/-- Decay factor which stays bounded at the two poles. -/
def cap (k : Kernel) (r μ : ℝ) : ℝ :=
  (1 + max 0 (1 - |μ|) * r ^ 2) ^ (-(degree k / 2))

/-- Nonnegativity of the angular majorant. -/
theorem cap_nonneg (k : Kernel) (r μ : ℝ) : 0 ≤ cap k r μ := by
  unfold cap
  positivity

/-- The angular majorant is bounded uniformly in the relative speed. -/
theorem cap_le_one (k : Kernel) (r μ : ℝ) : cap k r μ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (sq_nonneg _)))
    (neg_nonpos.mpr (half_pos (degree_pos k)).le)

/-- Decay at every interior cosine. -/
theorem cap_tendsto_zero (k : Kernel) {μ : ℝ} (hμ : μ ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun r => cap k r μ) atTop (𝓝 0) := by
  have h : 0 < max 0 (1 - |μ|) :=
    lt_max_of_lt_right (sub_pos.mpr (abs_lt.mpr hμ))
  have h₁ : Tendsto (fun r : ℝ => max 0 (1 - |μ|) * r ^ 2) atTop atTop :=
    tendsto_const_mul_pow_atTop (by decide) h
  exact (tendsto_rpow_neg_atTop (half_pos (degree_pos k))).comp
    (tendsto_atTop_add_const_left _ (1 : ℝ) h₁)

/-- An arbitrary axis, used only for evaluating rotation-invariant means. -/
def axis : Dir := Classical.choice (nonempty_of_isProbabilityMeasure scattering)

/-- The angular average of the majorant on the circle. -/
def mean (k : Kernel) (r : ℝ) : ℝ :=
  ∫ σ, k.b ⟪axis.val, σ.val⟫ * cap k r ⟪axis.val, σ.val⟫ ∂scattering

private theorem cap_measurable (k : Kernel) (r : ℝ) :
    Measurable (fun μ => k.b μ * cap k r μ) := by
  refine k.b_measurable.mul ?_
  unfold cap
  fun_prop

private theorem cap_dom (k : Kernel) (r μ : ℝ) : ‖k.b μ * cap k r μ‖ ≤ k.b μ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (k.b_nonneg μ) (cap_nonneg k r μ))]
  exact mul_le_of_le_one_right (k.b_nonneg μ) (cap_le_one k r μ)

private theorem axis_integrable (k : Kernel) :
    Integrable (fun σ : Dir => k.b ⟪axis.val, σ.val⟫) scattering :=
  Integrable.of_integral_ne_zero ((k.b_integral axis).trans_ne one_ne_zero)

/-- The mean is nonnegative. -/
theorem mean_nonneg (k : Kernel) (r : ℝ) : 0 ≤ mean k r :=
  integral_nonneg fun σ => mul_nonneg (k.b_nonneg ⟪axis.val, σ.val⟫) (cap_nonneg _ _ _)

/-- The mean is at most one by circular normalisation. -/
theorem mean_le_one (k : Kernel) (r : ℝ) : mean k r ≤ 1 := by
  have h := norm_integral_le_of_norm_le (axis_integrable k) (ae_of_all _ fun σ =>
    cap_dom k r ⟪axis.val, σ.val⟫)
  rw [Real.norm_eq_abs, k.b_integral] at h
  exact (le_abs_self _).trans h

/-- Dominated convergence applies along the two shrinking arcs for each
fixed integrable b. -/
theorem mean_tendsto_zero (k : Kernel) : Tendsto (mean k) atTop (𝓝 0) := by
  let c := fun σ : Dir => ⟪axis.val, σ.val⟫
  have hc : Measurable c := by unfold c; fun_prop
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun r (σ : Dir) => k.b (c σ) * cap k r (c σ)) (f := fun _ => 0)
    (fun σ => k.b (c σ))
    (Eventually.of_forall fun r => ((cap_measurable k r).comp hc).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun σ => cap_dom k r (c σ))
    (axis_integrable k)
    ((scattering_cosine_interior axis).mono fun σ hμ => by
      have hσ : c σ ∈ Ioo (-1 : ℝ) 1 := hμ
      simpa only [mul_zero] using (cap_tendsto_zero k hσ).const_mul (k.b (c σ)))
  rwa [integral_zero] at h

/-- The scattering cosine at a relative velocity and a unit direction. -/
def cosine (u : Vel) (σ : Dir) : ℝ := ⟪‖u‖⁻¹ • u, σ.val⟫

/-- Density giving the mean after angular integration. -/
def weightedCap (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  angularWeight k u σ * cap k ‖u‖ (cosine u σ)

/-- The weighted majorant is integrable for each incoming pair. -/
theorem weightedCap_integrable (k : Kernel) (u : Vel) :
    Integrable (weightedCap k u) scattering := by
  have hm : Measurable (weightedCap k u) :=
    (cap_measurable k ‖u‖).comp (show Measurable (cosine u) by unfold cosine; fun_prop)
  exact (angularWeight_integrable k u).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun σ => cap_dom k ‖u‖ (cosine u σ))

/-- The integrated majorant depends only on the relative speed. -/
theorem integral_weightedCap (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ σ, weightedCap k u σ ∂scattering) = mean k ‖u‖ :=
  integral_change_axis (fun μ => k.b μ * cap k ‖u‖ μ) (u := ‖u‖⁻¹ • u) (v := axis.val)
    (by rw [relative_direction_norm hu]; symm
        simpa only [Metric.mem_sphere, dist_zero_right] using axis.property)

end BoltzmannSoft.Plane.AngularGain
