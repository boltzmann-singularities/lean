module

public import BoltzmannBlowup.Fluid.Moments.Convergence

/-!
# Propagation of the perturbation moment

This gives the bound on the weighted phase norm of L = F−G in
§5 just before `eq:integrated`. Finite estimates at each step are
propagated with the exact same multiplicative factor. Fatou transfers
the result to the actual solution without assuming integrability of
the perturbation beforehand.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U A B C : ℝ} {F G P : Gas}

/-- Moment growth coefficient on the triple ball. -/
def growth (ε A B C : ℝ) := (ε ^ 2)⁻¹ * (4 * ((3*A) * C + 2 * B))

/-- Integrability of the exponential majorant after multiplication
by its instantaneous rate. -/
theorem clock_int {t : ℝ} (ht : 0 ≤ t) (T K : ℝ) :
    IntegrableOn (fun s => K * timeWeight T s * Mild.clock T K s) (Icc 0 t) :=
  IntegrableOn.mul_continuousOn ((Gain.integrableOn_timeWeight T 0 t).const_mul K)
    (Mild.clock_continuous ht _ _) isCompact_Icc

namespace Comparison

/-- The coefficient is nonnegative. -/
theorem growth_nonneg (h : Comparison ε T U A B C F G) : 0 ≤ growth ε A B C := by
  have hA := h.radius
  have hB := h.moment
  have hC := h.kernel.pos
  unfold growth
  positivity

/-- A single forcing term in the projected iteration. -/
theorem forcing_bound (h : Comparison ε T U A B C F G)
    (hp : Mild.Weighted ε T U (2*A) P) {t D : ℝ} (ht : t ∈ Mild.regularTimes T U)
    (hP : Bound 2 (P t) D) :
    Bound 2 (forcing ε G P t) (growth ε A B C * timeWeight T t * D) := by
  have hL : Bound 2 ((G + P) t - G t) D := by
    rw [Pi.add_apply, add_sub_cancel_left]
    exact hP
  exact signed_difference h.kernel (mul_nonneg (by norm_num) h.radius) h.moment
    (h.total hp) h.background.weighted.joint ht (h.local_moment _ ht.1) hL

/-- Propagate the exponential majorant through one projected step. -/
theorem propagate (h : Comparison ε T U A B C F G)
    (hp : Mild.Weighted ε T U (2*A) P) {D : ℝ} (h₀ : Bound 2 ((F - G) 0) D)
    (hP : ∀ t ∈ Icc 0 U, Bound 2 (P t) (Mild.clock T (growth ε A B C) t * D))
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    Bound 2 (step ε F G P t) (Mild.clock T (growth ε A B C) t * D) := by
  let K := growth ε A B C
  have hi := (clock_int ht.1 T K).mul_const D
  have hb (s) (hs : s ∈ Mild.regularTimes T t) :
      Bound 2 (forcing ε G P s) (K * timeWeight T s * Mild.clock T K s * D) := by
    have hsu := Icc_subset_Icc le_rfl ht.2 hs.1
    rw [mul_assoc (K * timeWeight T s)]
    exact h.forcing_bound hp ⟨hsu, hs.2⟩ (hP s hsu)
  have hs := Bound.transport (h.source hp) ht hi hb ε
  have hfree : Bound 2 (datum ε F G t) D := h₀.flight ε (-t)
  have hstep : Mild.Joint (Icc 0 U) (step ε F G P) := by
    have h₁ := h.weighted.joint
    have h₂ := h.datum_joint.add ((h.source hp).integral_joint ε)
    unfold Mild.Joint at h₁ h₂
    exact (h₁.abs.neg).sup (h₁.abs.inf h₂)
  refine ((hfree.add hs).mono (hstep.phase ht).measurable le_rfl
    (fun _ _ => clip_le _ _)).widen ?_
  rw [integral_mul_const, Mild.clock_integral h.focus ht.1]
  unfold K
  exact le_of_eq (by ring)

/-- The exponential estimate is uniform in the iteration index. -/
theorem uniform (h : Comparison ε T U A B C F G) {D : ℝ} (h₀ : Bound 2 ((F - G) 0) D)
    (n : ℕ) :
    ∀ t ∈ Icc 0 U, Bound 2 (iterate ε F G n t) (Mild.clock T (growth ε A B C) t * D) := by
  induction n with
  | zero =>
    intro t _
    exact (Bound.zero 2).widen (mul_nonneg (Mild.clock_pos _ _ _).le h₀.nonneg)
  | succ n ih =>
    exact fun _ ht => h.propagate (h.iterated n) h₀ ih ht

/-- Propagation of two velocity moments of the perturbation up to the
closed time endpoint, even when it lies after the focus. -/
theorem bound (h : Comparison ε T U A B C F G) {D : ℝ} (h₀ : Bound 2 ((F - G) 0) D)
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    Bound 2 ((F - G) t) (Mild.clock T (growth ε A B C) U * D) := by
  refine Bound.limit (u := fun n => iterate ε F G n t)
    (fun n => (h.uniform h₀ n t ht).widen ?_) (h.converge ht)
  exact mul_le_mul_of_nonneg_right (Mild.clock_mono h.growth_nonneg T ht.2) h₀.nonneg

/-- Uniform estimate with the exact initial weighted norm. -/
theorem estimate (h : Comparison ε T U A B C F G) {D : ℝ} (h₀ : Bound 2 ((F - G) 0) D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U,
      Bound 2 (F t - G t) (C * phaseNorm 2 (F 0 - G 0)) :=
  ⟨_, Mild.clock_pos _ _ _, fun _ ht => h.bound h₀.exact_norm ht⟩

end Comparison

end BoltzmannBlowup.Fluid.Moments
