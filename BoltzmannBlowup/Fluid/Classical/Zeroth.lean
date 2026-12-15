module

public import BoltzmannBlowup.Fluid.Classical.Kernel

/-!
# Uniform zeroth-order estimate in the stronger envelope

In §5 (`eq:control`) the global mild bound is known for the damped inputs.
The ordered gain estimate therefore gives a linear iteration for the
stronger weighted bound, with no derivative loss.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S C t : ℝ} {F : Gas}

/-- Integrating a constant times a clock increment. -/
theorem integral_budget (hT : 0 ≤ T) (ht : 0 ≤ t) (D K : ℝ) :
    (∫ s in Icc 0 t, D * increment T K s) = D * (Mild.clock T K t - 1) := by
  rw [integral_const_mul, integral_increment hT ht]

/-- The increment majorant can be multiplied by any real constant. -/
theorem budget_integrable (ht : 0 ≤ t) (D T K : ℝ) :
    IntegrableOn (fun s => D * increment T K s) (Icc 0 t) :=
  (increment_integrable ht T K).const_mul D

namespace Scheme

variable (a : Scheme ε T S F)

/-- The first data estimate, written for the functions themselves. -/
theorem initial_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n x v, |a.g n 0 x v| ≤ D * weight ε T 0 x v := by
  obtain ⟨A,_,ha⟩ := a.data.ordinary 0
  refine ⟨max 1 A, le_max_left .., fun n x v => ?_⟩
  have hh := ha n x v
  rw [jet, norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (weight_pos ..).le)

private theorem strong_step (hT : 0 ≤ T) (h : Estimates ε T S C)
    {n : ℕ} {D B : ℝ} (hD : 1 ≤ D) (hB : 0 < B)
    (hg : ∀ j x v, |a.g j 0 x v| ≤ D * weight ε T 0 x v)
    (hb : Mild.Weighted ε T S B (a.input n))
    {K : ℝ} (hK : K = (ε ^ 2)⁻¹ * (4 * B * C))
    (hi : ∀ t ∈ Icc 0 S, ∀ x v,
      |a.P n t x v| ≤ D * Mild.clock T K t * weight ε T t x v)
    (ht : t ∈ Icc 0 S) (x v : Vel) :
    |a.P (n+1) t x v| ≤ D * Mild.clock T K t * weight ε T t x v := by
  have hD' := zero_le_one.trans hD
  let W := weight ε T t x v
  have hfree : |free ε (a.g (a.index n)) t x v| ≤ D * W := by
    have hh := hg (a.index n) (freeX ε (-t) x v) v
    rw [weight_initial] at hh
    exact hh
  have hsrc (s : ℝ) (hs : s ∈ Icc 0 t) (y : Vel) :
      |a.rhs n s y v| ≤ D * weight ε T s y v * increment T K s := by
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    have hc := Mild.clock_pos T K s
    have hf (u : Vel) : |a.input n s y u| ≤ D * Mild.clock T K s * weight ε T s y u := by
      rw [input, scale, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (a.contraction n s)).trans (hi s hs' y u)
    change |(ε ^ 2)⁻¹ * Q (a.input n s y) (a.input n s y) v| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (h.signed hs' (hb.joint.measurable hs' y)
      (mul_nonneg hD' hc.le) hB.le hf (hb.bound s hs' y) v) (by positivity)).trans_eq ?_
    rw [increment,hK]
    ring
  have hint : |Mild.transportIntegral ε (a.rhs n) t x v| ≤ D * W * (Mild.clock T K t - 1) := by
    rw [← integral_budget hT ht.1, ← Real.norm_eq_abs, Mild.transportIntegral]
    apply norm_integral_le_of_norm_le (budget_integrable ht.1 (D*W) T K)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hh := hsrc s hs (freeX ε (s-t) x v)
    rw [weight_flight] at hh
    rw [Real.norm_eq_abs]
    exact hh
  rw [a.advance, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hfree hint).trans_eq (by unfold W; ring))

/-- The Picard sequence is uniformly bounded by the stronger envelope. -/
theorem strong (hT : 0 ≤ T) (h : Estimates ε T S C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n, ∀ t ∈ Icc 0 S, ∀ x v,
      |a.P n t x v| ≤ A * weight ε T t x v := by
  obtain ⟨B,hB,hb⟩ := a.weak
  obtain ⟨D,hD,hg⟩ := a.initial_bound
  have hC := h.pos
  have hD' := zero_le_one.trans hD
  let K := (ε ^ 2)⁻¹ * (4 * B * C)
  have hK : 0 ≤ K := by unfold K; positivity
  have hi (n : ℕ) : ∀ t ∈ Icc 0 S, ∀ x v,
      |a.P n t x v| ≤ D * Mild.clock T K t * weight ε T t x v := by
    induction n with
    | zero =>
      intro t _ x v
      rw [a.zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg hD' (Mild.clock_pos ..).le) (weight_pos ..).le
    | succ n ih => exact fun _ ht => a.strong_step hT h hD hB hg (hb n) rfl ih ht
  refine ⟨D * Mild.clock T K S, one_le_mul_of_one_le_of_one_le hD (Mild.clock_one hK T S),
    fun n t ht x v => ?_⟩
  exact (hi n t ht x v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD') (weight_pos ..).le)

end Scheme
end BoltzmannBlowup.Fluid.Classical
