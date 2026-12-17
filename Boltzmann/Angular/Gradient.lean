module

public import Boltzmann.Angular.Time

/-!
# Phase regularity of the slow term

The second estimate of `eq:slow` (2.2) is uniform in the phase point.
`Angular.hasFDerivAt_slow` passes the actual Fréchet derivative through both
integrals with the axis and radius fixed. `Angular.gradient_bound` and
`Angular.slow_lipschitz` give the gradient and stability estimates.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular
open MeasureTheory Set Filter Topology

variable {p γ s t ε r M : ℝ} {N : Bool} {K : ℕ} {f g : Gas} {C : ℕ → ℝ}
  {F : Vel × Vel → ℝ}

/-- Global bounds through phase order three suffice to differentiate J. -/
structure PhaseBounds (F : Vel × Vel → ℝ) (M : ℝ) : Prop where
  /-- Smoothness up to the order used by the argument. -/
  smooth : ContDiff ℝ 3 F
  /-- The uniform bound on each order. -/
  bound : ∀ j : ℕ, j ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ M

/-- The unweighted estimates of `eq:approx` give the required bounds. -/
theorem phaseBounds_of_approximation (hp : 0 ≤ p) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 2) :
    PhaseBounds (slice f t) (phaseConstant C * ε) := by
  have hs := hf.phase 0 (Nat.zero_le _) t ht
  rw [slabD_zero] at hs
  exact ⟨hs.of_le (by simp), fun _ hj z => (phase_uniform hp ha hε ht hj z).1⟩

/-- Consequence for undifferentiated angular increments. -/
theorem PhaseBounds.localBound (h : PhaseBounds F M) (z : Vel × Vel) (r : ℝ) :
    LocalBound F z r M := by
  refine ⟨h.smooth.of_le (by norm_num), fun y _ => ?_, fun y _ => h.bound 2 (by decide) y⟩
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (by decide) y

/-- Consequence for angular increments of the phase gradient. -/
theorem PhaseBounds.derivBound (h : PhaseBounds F M) (z : Vel × Vel) (r : ℝ) :
    LocalBound (fderiv ℝ F) z r M := by
  refine ⟨h.smooth.fderiv_right (by norm_num), fun y _ => ?_, fun y _ => ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact h.bound 1 (by decide) _
  · rw [norm_iteratedFDeriv_fderiv]
    exact h.bound 3 (by decide) _

/-- Derivative of the average at fixed azimuthal axis and jump size. -/
theorem hasFDerivAt_average (h : PhaseBounds F M) (z : Vel × Vel) (b : ℝ) (e : Vel) :
    HasFDerivAt (fun y => average F y b e) (average (fderiv ℝ F) z b e) z := by
  have hd := h.smooth.differentiable (by norm_num)
  have hD := (h.derivBound z b).smooth.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := azimuth e)
    (F := fun y ω => F (y + jump b ω)) (F' := fun y ω => fderiv ℝ F (y + jump b ω))
    univ_mem (Eventually.of_forall fun y =>
      (integrable_average h.smooth.continuous y b e).aestronglyMeasurable)
    (integrable_average h.smooth.continuous z b e)
    (integrable_average hD z b e).aestronglyMeasurable ?_ (integrable_const M) ?_
  · filter_upwards with ω y _
    rw [← norm_iteratedFDeriv_one]
    exact h.bound 1 (by decide) _
  · filter_upwards with ω y _
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hd (y + jump b ω)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (jump b ω))

/-- Derivative of the angular integrand before integrating against μ. -/
theorem hasFDerivAt_increment (h : PhaseBounds F M) (z : Vel × Vel)
    (γ r : ℝ) (e : Vel) (ρ : ℝ) :
    HasFDerivAt (fun y => increment γ F y r e ρ) (increment γ (fderiv ℝ F) z r e ρ) z :=
  ((hasFDerivAt_average h z (r * ρ) e).const_smul (jacobian γ ρ)).sub
    ((h.smooth.differentiable (by norm_num)) z).hasFDerivAt

variable (L : AngularLaw s N)

/-- The linear map in the phase derivative of J is the integral of the
increment applied to the phase derivative of the density. -/
theorem hasFDerivAt_slow (h : PhaseBounds F M) (hγ : -3 < γ) (hγ' : γ ≤ 1) (hr : 0 ≤ r)
    (z : Vel × Vel) (e : Vel) :
    HasFDerivAt (fun y : Vel × Vel => slow γ L.μ (fun w => F (y.1, w)) y.2 r e)
      (∫ ρ, increment γ (fderiv ℝ F) z r e ρ ∂L.μ) z := by
  simp only [slow_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y => increment γ F y r e) (F' := fun y => increment γ (fderiv ℝ F) y r e)
    univ_mem (Eventually.of_forall fun y =>
      (measurable_increment h.smooth.continuous _ _ _ _).aestronglyMeasurable)
    (integrable_increment L (h.localBound z r) hγ hγ' hr e)
    (measurable_increment (h.derivBound z r).smooth.continuous _ _ _ _).aestronglyMeasurable
    ?_ ((L.integrable_cost r).const_mul (8 * M)) ?_
  · filter_upwards [L.ae_mem] with ρ hρ y _
    exact norm_increment_le (h.derivBound y r) hγ hγ' hr hρ e
  · exact Eventually.of_forall fun _ _ _ => hasFDerivAt_increment h _ _ _ _ _


/-- J as a function of the joint phase variable at fixed time, radius and axis. -/
def atPhase (γ : ℝ) (μ : Measure ℝ) (f : Gas) (t r : ℝ) (e : Vel) (z : Vel × Vel) : ℝ :=
  slow γ μ (f t z.1) z.2 r e

/-- Uniform phase gradient bound of `eq:slow` including differentiability. -/
theorem gradient_bound (hp : Parameters p γ s N) (K : ℕ) (C : ℕ → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {f g : Gas}, PhaseRegular K f →
      Approximation p ε K C f g → 0 < ε → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 →
      ∀ {r : ℝ}, 0 ≤ r → ∀ e : Vel,
        Differentiable ℝ (atPhase γ L.μ f t r e) ∧
          ∀ z, ‖fderiv ℝ (atPhase γ L.μ f t r e) z‖ ≤ B * ε * slowWeight s N r := by
  obtain ⟨B, hB, h⟩ := L.cost_bound
  have hC := phaseConstant_pos C
  refine ⟨8 * phaseConstant C * B, by positivity, fun {ε f g} hf ha hε {t} ht {r} hr e => ?_⟩
  have hloc := phaseBounds_of_approximation (by linarith [hp.p_gt] : 0 ≤ p) hf ha hε ht
  have hd (z : Vel × Vel) : HasFDerivAt (atPhase γ L.μ f t r e)
      (∫ ρ, increment γ (fderiv ℝ (slice f t)) z r e ρ ∂L.μ) z :=
    hasFDerivAt_slow L hloc hp.γ_gt hp.γ_le hr z e
  refine ⟨fun z => (hd z).differentiableAt, fun z => ?_⟩
  rw [(hd z).fderiv]
  refine (norm_integral_increment_le L h (hloc.derivBound z r) hp.γ_gt hp.γ_le hr e).trans_eq ?_
  ring

/-- The phase displacement costs one factor of the phase distance. This
extends the sign of J from the origin to a fixed neighbourhood. -/
theorem slow_lipschitz (hp : Parameters p γ s N) (K : ℕ) (C : ℕ → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {f g : Gas}, PhaseRegular K f →
      Approximation p ε K C f g → 0 < ε → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 →
      ∀ {r : ℝ}, 0 ≤ r → ∀ e x v : Vel,
        |slow γ L.μ (f t x) v r e - slow γ L.μ (f t 0) 0 r e| ≤
          B * ε * slowWeight s N r * (‖x‖ + ‖v‖) := by
  obtain ⟨B, hB, h⟩ := gradient_bound L hp K C
  refine ⟨B, hB, fun {ε f g} hf ha hε {t} ht {r} hr e x v => ?_⟩
  obtain ⟨hd, hu⟩ := h hf ha hε ht hr e
  rw [← Real.norm_eq_abs]
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (fun y _ => hu y) (mem_univ (0 : Vel × Vel)) (mem_univ (x, v))
  rw [sub_zero, Prod.norm_mk] at hmv
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · exact mul_nonneg (by positivity) (slowWeight_pos s N hr).le

end Boltzmann.Angular
