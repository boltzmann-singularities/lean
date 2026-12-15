module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Singularity.Origin
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The true gain integral at the focus

In `eq:boltzmann` (1.1) take x = v = 0. With the normalised angular
measure, the remaining analytic gain premise is integrability of one
time-independent majorant. The estimate below converts this into a
uniform bound on the genuine gain for the evolving gas.

Main declarations `origin_gain_bound` and `singularity_of_barriers`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- Partner velocity and outgoing relative direction. -/
abbrev CollisionSpace := Vel × Metric.sphere (0 : Vel) 1

/-- Lebesgue measure in w and normalised surface area in σ. -/
def collisionMeasure : Measure CollisionSpace :=
  (volume : Measure Vel).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure Vel).toSphere)

/-- Nonnegative integrand of Q⁺(g,g)(0) for a single velocity slice g. -/
def gainIntegrand (k : Kernel) (g : Vel → ℝ) (z : CollisionSpace) : ℝ :=
  speed k z.1 * (g (postV 0 z.1 z.2) * g (postW 0 z.1 z.2))

/-- Gain in the stationary trace equation. -/
def originGain (k : Kernel) (f : Gas) (t : ℝ) : ℝ :=
  ∫ z, gainIntegrand k (f t 0) z ∂collisionMeasure

/-- The upper barrier alone controls the actual gain by a fixed integral.
The integrability assumption is on B, independently of the solution. -/
theorem origin_gain_bound (k : Kernel) (f : Gas) {t d : ℝ}
    (hint : Integrable (gainIntegrand k (profile k)) collisionMeasure)
    (hm : Measurable (f t 0)) (hn : ∀ w, 0 ≤ f t 0 w)
    (hu : ∀ w, f t 0 w ≤ 2 * d * profile k w) :
    Integrable (gainIntegrand k (f t 0)) collisionMeasure ∧
    originGain k f t ≤ (2 * d) ^ 2 * ∫ z, gainIntegrand k (profile k) z ∂collisionMeasure := by
  have hp (z : CollisionSpace) : 0 ≤ gainIntegrand k (f t 0) z :=
    mul_nonneg (speed_nonneg k _) (mul_nonneg (hn _) (hn _))
  have hdom (z : CollisionSpace) :
      gainIntegrand k (f t 0) z ≤ (2 * d) ^ 2 * gainIntegrand k (profile k) z := by
    let v := postV 0 z.1 z.2
    let w := postW 0 z.1 z.2
    have h := mul_le_mul (hu v) (hu w) (hn w) ((hn v).trans (hu v))
    refine (mul_le_mul_of_nonneg_left h (speed_nonneg k z.1)).trans ?_
    unfold gainIntegrand
    unfold v w
    exact le_of_eq (by ring)
  have hmeas : Measurable (gainIntegrand k (f t 0)) := by
    have hs := speed_measurable k
    unfold gainIntegrand postV postW
    fun_prop
  have hmaj := hint.const_mul ((2 * d) ^ 2)
  have hi : Integrable (gainIntegrand k (f t 0)) collisionMeasure := by
    refine hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z)]
    exact hdom z
  refine ⟨hi, ?_⟩
  unfold originGain
  rw [← integral_const_mul]
  exact integral_mono hi hmaj hdom

/-- `eq:sing` (1.3) for the entire hard-potential interval, conditional on the
stationary equation, measurable slices, `eq:bounds` at x = 0 and the static
integrability input. In particular no time-dependent gain bound is assumed. -/
theorem singularity_of_barriers (k : Kernel) (f : Gas) {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (hint : Integrable (gainIntegrand k (profile k)) collisionMeasure)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      Measurable (f t 0) ∧
      (∀ w, c * free k d t 0 w ≤ f t 0 w) ∧
      (∀ w, f t 0 w ≤ 2 * d * profile k w * Real.exp (-(‖(1 - t) • w‖ ^ 2))) ∧
      HasDerivAt (fun s => f s 0 0) (originGain k f t - f t 0 0 * frequency k f t) t) :
    PointwiseBreakdown k f := by
  refine breakdown_of_estimates k f (originGain k f) (M := (2*d)^2 *
    ∫ z, gainIntegrand k (profile k) z ∂collisionMeasure) hd hc ?_
  intro t ht
  obtain ⟨hm, hl, hu, he⟩ := h t ht
  refine ⟨hm, hl, hu, ?_, he⟩
  have hn (w : Vel) : 0 ≤ f t 0 w :=
    (mul_pos hc (datum_pos hd k (0 - t • w) w)).le.trans (hl w)
  have hub (w : Vel) : f t 0 w ≤ 2 * d * profile k w :=
    (hu w).trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (profile_pos k w).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
  exact (origin_gain_bound k f hint hm hn hub).2

end BoltzmannBlowup
