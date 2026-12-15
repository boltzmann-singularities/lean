module

public import BoltzmannBlowup.Fluid.Moments.Picard

/-!
# Convergence to the known perturbation

In the projected iteration for §5, `eq:integrated`, the signed
collision source is Lipschitz on one fixed weighted ball. We obtain
a geometric estimate on the whole slab by inserting the exponential
of the integrated time majorant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U A B C : ℝ} {F G P : Gas}

/-- Lipschitz coefficient on the triple ball. -/
def rate (ε A C : ℝ) := (ε ^ 2)⁻¹ * (4 * (3*A) * C)

namespace Comparison

/-- Each step halves the error measured with the exponential weight. -/
theorem contraction (h : Comparison ε T U A B C F G) {D : ℝ} (hD : 0 ≤ D)
    (hP : Mild.Weighted ε T U (2*A) P)
    (hd : ∀ t ∈ Icc 0 U, ∀ x v, |P t x v - (F - G) t x v| ≤
      D * Mild.clock T (2 * (rate ε A C * 1)) t * envelope ε T t x v)
    (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
    |step ε F G P t x v - (F - G) t x v| ≤
      D / 2 * Mild.clock T (2 * (rate ε A C * 1)) t * envelope ε T t x v := by
  have hA := h.radius
  have hC := h.kernel.pos
  have h₃ : 0 ≤ 3*A := by positivity
  have hr : 0 ≤ rate ε A C := by unfold rate; positivity
  have hs := (h.kernel.signed_source h.knudsen h₃ (h.total hP)).sub
    (h.kernel.signed_source h.knudsen hA h.full.weighted)
  refine (h.step_le hP ht x v).trans
    (Mild.response_bound h.focus hr hD (Mild.envelope_flightWeight ε T U)
      (hs.integrable ε) ?_ t ht x v)
  intro s hs' y w
  refine h.kernel.signed_lipschitz h₃ (h.total hP) (h.full.weighted.enlarge (by linarith)) hs'
    (mul_nonneg hD (Mild.clock_pos _ _ _).le) ?_ w
  intro z
  have he : (G + P) s y z - F s y z = P s y z - (F - G) s y z := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [he]
  exact hd s hs'.1 y z

/-- Explicit geometric bound in the moving envelope. -/
theorem geometric (h : Comparison ε T U A B C F G) (n : ℕ) :
    ∀ t ∈ Icc 0 U, ∀ x v, |iterate ε F G n t x v - (F - G) t x v| ≤
      (2*A * (1/2 : ℝ)^n) * Mild.clock T (2 * (rate ε A C * 1)) t * envelope ε T t x v := by
  have hA := h.radius
  induction n with
  | zero =>
    intro t ht x v
    have hC := h.kernel.pos
    simp only [iterate, Pi.zero_apply, zero_sub, abs_neg, pow_zero, mul_one]
    refine (h.weighted.bound t ht x v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Mild.clock_one (by unfold rate; positivity) _ _)) (Gain.envelope_pos _ _ _ _ _).le
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, show 2*A * (1/2 : ℝ)^n * (1/2) =
      2*A * (1/2 : ℝ)^n / 2 by ring]
    exact h.contraction (by positivity) (h.iterated n) ih

/-- The iterates converge pointwise at every phase point, including
the focusing time. -/
theorem converge (h : Comparison ε T U A B C F G) {t : ℝ} (ht : t ∈ Icc 0 U)
    (x v : Vel) :
    Tendsto (fun n => iterate ε F G n t x v) atTop (𝓝 ((F - G) t x v)) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h₁ := ((h₀.const_mul (2*A)).mul_const
    (Mild.clock T (2 * (rate ε A C * 1)) t)).mul_const (envelope ε T t x v)
  simp only [mul_zero, zero_mul] at h₁
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (Real.dist_eq _ _).trans_le (h.geometric n t ht x v)) h₁

end Comparison

end BoltzmannBlowup.Fluid.Moments
