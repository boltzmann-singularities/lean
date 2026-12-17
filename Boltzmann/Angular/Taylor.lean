module

public import Boltzmann.Collision.Azimuth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Azimuthal cancellation for phase-space functions

The linear term vanishes in the Taylor expansion for `eq:slow` (2.2) and
`eq:small`. `Angular.quadratic_remainder` uses the mean value inequality
twice. `Angular.average_sub_le` averages the remainder against the actual
azimuthal probability measure. The target space may be vector-valued so
the estimate applies unchanged to a phase gradient.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set Metric

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Quadratic Taylor remainder on a ball containing the entire displacement. -/
theorem quadratic_remainder {F : D → E} (hF : ContDiff ℝ 2 F) {z q : D} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ y : D, ‖y - z‖ ≤ ‖q‖ → ‖iteratedFDeriv ℝ 2 F y‖ ≤ M) :
    ‖F (z + q) - F z - fderiv ℝ F z q‖ ≤ M * ‖q‖ ^ 2 := by
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hf := hF.differentiable (by norm_num)
  have hball := convex_closedBall z ‖q‖
  have hz : z ∈ closedBall z ‖q‖ := mem_closedBall_self (norm_nonneg q)
  have hq : z + q ∈ closedBall z ‖q‖ := by simp [mem_closedBall, dist_eq_norm]
  have hD : ∀ y ∈ closedBall z ‖q‖, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M := by
    intro y hy
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb _ (by rwa [mem_closedBall, dist_eq_norm] at hy)
  have hg : ∀ y ∈ closedBall z ‖q‖, ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ M * ‖q‖ := by
    intro y hy
    exact (hball.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y) hD hz hy).trans
      (mul_le_mul_of_nonneg_left (by rwa [mem_closedBall, dist_eq_norm] at hy) hM)
  simpa [sq, mul_assoc] using
    hball.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hf y) hg hz hq

/-- The azimuthal jump as a linear map on unit directions. -/
def jump (a : ℝ) : Vel →L[ℝ] Vel × Vel :=
  a • ContinuousLinearMap.inr ℝ Vel Vel

/-- Explicit components of the phase jump. -/
theorem jump_apply (a : ℝ) (ω : Vel) : jump a ω = (0, a • ω) := by
  simp [jump, Prod.smul_mk]

/-- The size of a jump in the azimuthal average. -/
theorem norm_jump (a : ℝ) {ω : Vel} (hω : ‖ω‖ = 1) : ‖jump a ω‖ = |a| := by
  rw [jump_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
    hω, mul_one, Real.norm_eq_abs]

/-- The identity is integrable against the azimuthal law. -/
theorem integrable_azimuth_id (e : Vel) : Integrable (fun ω => ω) (azimuth e) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_azimuth e] with ω hω
  exact hω.1.le

/-- Azimuthal average at a fixed phase point and a fixed jump size. -/
def average (F : Vel × Vel → E) (z : Vel × Vel) (a : ℝ) (e : Vel) : E :=
  ∫ ω, F (z + jump a ω) ∂azimuth e

omit [NormedSpace ℝ E] in
/-- The integrand of an azimuthal average is integrable for continuous data. -/
theorem integrable_average {F : Vel × Vel → E} (hF : Continuous F)
    (z : Vel × Vel) (a : ℝ) (e : Vel) :
    Integrable (fun ω => F (z + jump a ω)) (azimuth e) := by
  have h : Continuous (fun ω => F (z + jump a ω)) := by fun_prop
  have hb := (isCompact_sphere (0 : Vel) 1).exists_bound_of_continuousOn h.continuousOn
  obtain ⟨M, hM⟩ := hb
  refine (integrable_const M).mono' h.aestronglyMeasurable ?_
  filter_upwards [ae_azimuth e] with ω hω
  exact hM ω (by simpa using hω.1)

/-- The average is strongly measurable in ρ for fixed azimuthal axis. -/
theorem measurable_average {F : Vel × Vel → E} (hF : Continuous F)
    (z : Vel × Vel) (r : ℝ) (e : Vel) :
    StronglyMeasurable (fun ρ : ℝ => average F z (r * ρ) e) := by
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  simp only [jump_apply]
  fun_prop


/-- Bound an average by the pointwise bound on the entire jump sphere. -/
theorem norm_average_le {F : Vel × Vel → E} {z : Vel × Vel} {a M : ℝ}
    (hb : ∀ y, ‖y - z‖ = |a| → ‖F y‖ ≤ M) (e : Vel) : ‖average F z a e‖ ≤ M := by
  unfold average
  have h : ∀ᵐ ω ∂azimuth e, ‖F (z + jump a ω)‖ ≤ M := by
    filter_upwards [ae_azimuth e] with ω hω
    apply hb
    rw [add_sub_cancel_left, norm_jump _ hω.1]
  simpa using norm_integral_le_of_norm_le_const h

variable [CompleteSpace E]

/-- Taylor's formula after azimuthal averaging. The derivative term integrates
to zero without any choice of coordinates in the perpendicular plane. -/
theorem average_sub_le {F : Vel × Vel → E} (hF : ContDiff ℝ 2 F) {z : Vel × Vel} {a M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ y, ‖y - z‖ ≤ |a| → ‖iteratedFDeriv ℝ 2 F y‖ ≤ M)
    (e : Vel) : ‖average F z a e - F z‖ ≤ M * a ^ 2 := by
  let T := (fderiv ℝ F z).comp (jump a)
  have hlin : (∫ ω, T ω ∂azimuth e) = 0 := by
    rw [T.integral_comp_comm (integrable_azimuth_id e), integral_azimuth_id, map_zero]
  have heq : (∫ ω, F (z + jump a ω) - F z - T ω ∂azimuth e) = average F z a e - F z := by
    have h := integrable_average hF.continuous z a e
    have hsub : Integrable (fun ω => F (z + jump a ω) - F z) (azimuth e) :=
      h.sub (integrable_const (F z))
    rw [integral_sub hsub (T.integrable_comp (integrable_azimuth_id e)),
      integral_sub h (integrable_const _), hlin]
    simp [average, integral_const]
  have hpt : ∀ᵐ ω ∂azimuth e, ‖F (z + jump a ω) - F z - T ω‖ ≤ M * a ^ 2 := by
    filter_upwards [ae_azimuth e] with ω hω
    have hn := norm_jump a hω.1
    have h := quadratic_remainder hF (z := z) (q := jump a ω) hM
      (fun y hy => hb _ (by rwa [hn] at hy))
    rw [hn, sq_abs] at h
    exact h
  rw [← heq]
  simpa using norm_integral_le_of_norm_le_const hpt

end Boltzmann.Angular
