module

public import BoltzmannBlowup.Fluid.Space.Cutoff

/-!
# Local norm estimates for the velocity quotient

For the bounded-density alternative in `th:main` (iv), `eq:rho` is
combined with Hölder's inequality on each fixed ball. The results in
this file give finiteness for smooth functions and local bounds in
terms of the global X norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

/-- The reference measure for the local H¹ convergence. -/
def ballMeasure (R : ℝ) : Measure Vel := volume.restrict (Metric.ball 0 R)

/-- Finiteness of the spatial measure restricted to a fixed ball. -/
instance finiteBall (R : ℝ) : IsFiniteMeasure (ballMeasure R) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {E : Type*} [NormedAddCommGroup E] {R : ℝ} {p : ℝ≥0∞}

/-- Real value of the local Lᵖ norm. -/
def lp (R : ℝ) (p : ℝ≥0∞) (f : Vel → E) := (eLpNorm f p (ballMeasure R)).toReal

/-- Local norms have nonnegative values. -/
theorem lp_nonneg (R : ℝ) (p : ℝ≥0∞) (f : Vel → E) : 0 ≤ lp R p f :=
  ENNReal.toReal_nonneg

/-- The closed ball controls almost every point for the local measure. -/
theorem ae_ball (R : ℝ) : ∀ᵐ x ∂ballMeasure R, ‖x‖ ≤ R := by
  unfold ballMeasure
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

/-- A continuous function has finite local Lᵖ norm at every exponent. -/
theorem local_mem {f : Vel → E} (hf : Continuous f) (R : ℝ) (p : ℝ≥0∞) :
    MemLp f p (ballMeasure R) := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Vel) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable D ?_
  filter_upwards [ae_ball R] with x hx
  exact hD x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)

/-- The local and global norms agree in the direction needed for restriction. -/
theorem lp_restrict {f : Vel → E} (hf : MemLp f p volume) (R : ℝ) :
    lp R p f ≤ (eLpNorm f p volume).toReal :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Triangle inequality on a ball for continuous representatives. -/
theorem lp_add {f g : Vel → E} (hp : 1 ≤ p) (hf : Continuous f) (hg : Continuous g) :
    lp R p (f + g) ≤ lp R p f + lp R p g :=
  by
    have h₁ := (local_mem hf R p).eLpNorm_ne_top
    have h₂ := (local_mem hg R p).eLpNorm_ne_top
    unfold lp
    rw [← ENNReal.toReal_add h₁ h₂]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (eLpNorm_add_le hp)

variable [NormedSpace ℝ E]

/-- Pointwise comparison up to a nonnegative factor on the closed ball. -/
theorem lp_dom {f g : Vel → E} (hf : Continuous f) (hg : Continuous g) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ C * ‖g x‖) (p : ℝ≥0∞) :
    lp R p f ≤ C * lp R p g := by
  have he : lp R p (C • g) = C * lp R p g := by
    simp only [lp, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_eq_abs, abs_of_nonneg hC]
  rw [← he]
  refine ENNReal.toReal_mono ((local_mem hg R p).const_smul C).eLpNorm_ne_top
    (eLpNorm_mono_ae hf.aestronglyMeasurable ?_)
  filter_upwards [ae_ball R] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
  exact hd x hx

/-- A uniformly small scalar multiplier preserves smallness of the local norm. -/
theorem lp_factor {f : Vel → E} {g : Vel → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, ‖x‖ ≤ R → |g x| ≤ C) (p : ℝ≥0∞) :
    lp R p (g • f) ≤ C * lp R p f := by
  refine lp_dom (hg.smul hf) hf hC (fun x hx => ?_) p
  rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hd x hx) (norm_nonneg _)

/-- The scalar L³ factor and the vector L⁶ factor give a local L² product. -/
theorem lp_holder {g : Vel → ℝ} {u : Vel → Vel} (hg : Continuous g) (hu : Continuous u) :
    lp R 2 (g • u) ≤ lp R 3 g * lp R 6 u :=
  (holder_three_six_bound (local_mem hg R 3) (local_mem hu R 6)).2

/-- Hölder with the constant function gives a local L² estimate. -/
theorem lp_two_six {u : Vel → Vel} (hu : Continuous u) :
    lp R 2 u ≤ lp R 3 (fun _ => (1 : ℝ)) * lp R 6 u := by
  have he : (fun _ : Vel => (1 : ℝ)) • u = u := by funext x; simp
  have h := lp_holder (R := R) (continuous_const (y := (1 : ℝ))) hu
  rwa [he] at h

/-- The L⁶ component of X controls every local L⁶ norm. -/
theorem lp_six_x {u : Vel → Vel} (hu : MemX u) (R : ℝ) : lp R 6 u ≤ xNorm u :=
  (lp_restrict hu.2.1 R).trans (le_add_of_nonneg_right (gradNorm_nonneg _))

/-- The value part in local H¹ is bounded by the X norm. -/
theorem lp_two_x {u : Vel → Vel} (hu : MemX u) (R : ℝ) :
    lp R 2 u ≤ lp R 3 (fun _ => (1 : ℝ)) * xNorm u :=
  (lp_two_six hu.1.continuous).trans
    (mul_le_mul_of_nonneg_left (lp_six_x hu R) (lp_nonneg ..))

/-- Each derivative column in local H¹ is bounded by the X norm. -/
theorem lp_column_x {u : Vel → Vel} (hu : MemX u) (R : ℝ) (i : Fin 3) :
    lp R 2 (spatialDerivative i u) ≤ xNorm u :=
  (lp_restrict (hu.2.2 i) R).trans ((Finset.single_le_sum
    (f := fun j => (eLpNorm (spatialDerivative j u) 2 volume).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (gradNorm_le_xNorm _))

end BoltzmannBlowup.Fluid.Velocity
