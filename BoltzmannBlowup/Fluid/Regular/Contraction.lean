module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Picard iteration in a continuous envelope

This fixed point lemma for `sec:regular` and `sec:perturbation` allows
weights that degenerate or grow at the boundary of a time interval.
The estimate implies local uniform convergence on the specified domain.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

/-- A contraction measured in a continuous envelope has a continuous fixed
point. Both the equation and bounds are relative to the prescribed domain. -/
theorem weighted_fixed_point {α : Type*} [TopologicalSpace α] {S : Set α} {W : α → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (_hw : ∀ x ∈ S, 0 ≤ W x) (hc : ContinuousOn W S)
    (T : (α → ℝ) → α → ℝ) (hm : ∀ f, ContinuousOn f S → ContinuousOn (T f) S)
    (hi : ∀ x ∈ S, |T 0 x| ≤ R * W x)
    (ht : ∀ f g, ContinuousOn f S → ContinuousOn g S → ∀ D : ℝ, 0 ≤ D →
      (∀ x ∈ S, |f x - g x| ≤ D * W x) → ∀ x ∈ S, |T f x - T g x| ≤ D / 2 * W x) :
    ∃ f, ContinuousOn f S ∧ EqOn (T f) f S ∧ ∀ x ∈ S, |f x| ≤ 2 * R * W x := by
  let F : ℕ → α → ℝ := fun n => T^[n] 0
  have step (n : ℕ) : F (n+1) = T (F n) := Function.iterate_succ_apply' ..
  have cont (n : ℕ) : ContinuousOn (F n) S := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih => rw [step]; exact hm _ ih
  have bound (n : ℕ) : ∀ x ∈ S, |F n x - F (n+1) x| ≤ R * (1/2)^n * W x := by
    induction n with
    | zero =>
      intro x hx
      change |0 - T 0 x| ≤ R * (1/2)^0 * W x
      simpa only [zero_sub, abs_neg, pow_zero, mul_one] using hi x hx
    | succ n ih =>
      have h := ht _ _ (cont n) (cont (n+1)) _ (by positivity : 0 ≤ R * (1/2)^n) ih
      rw [show R * (1/2 : ℝ)^(n+1) = R * (1/2)^n / 2 by ring]
      simp only [step] at h ⊢
      exact h
  have half : (1/2 : ℝ) < 1 := by norm_num
  have geo (x : α) (hx : x ∈ S) (n : ℕ) :
      dist (F n x) (F (n+1) x) ≤ R * W x * (1/2)^n := by
    rw [Real.dist_eq, mul_right_comm]
    exact bound n x hx
  have converges (x : α) : ∃ z, x ∈ S → Tendsto (fun n => F n x) atTop (𝓝 z) := by
    by_cases hx : x ∈ S
    · obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric _ _ half (geo x hx))
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using converges
  have rate (n : ℕ) (x : α) (hx : x ∈ S) :
      |F n x - f x| ≤ 2 * R * (1/2)^n * W x := by
    rw [← Real.dist_eq]
    exact (dist_le_of_le_geometric_of_tendsto _ _ half (geo x hx) (hf x hx) n).trans_eq
      (by ring)
  have decay : Tendsto (fun n : ℕ => 2 * R * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) half).const_mul (2 * R)
  have hcont : ContinuousOn f S := by
    refine TendstoLocallyUniformlyOn.continuousOn (p := atTop) ?_ (Frequently.of_forall cont)
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hU : S ∩ {y | W y < W x + 1} ∈ 𝓝[S] x :=
      inter_mem self_mem_nhdsWithin ((hc x hx).tendsto.eventually_lt_const (by linarith))
    have hz : Tendsto (fun n : ℕ => 2 * R * (1/2 : ℝ)^n * (W x + 1)) atTop (𝓝 0) := by
      simpa using decay.mul_const (W x + 1)
    refine ⟨_,hU,?_⟩
    filter_upwards [hz.eventually_lt_const hε] with n hn
    intro y hy
    rw [dist_comm, Real.dist_eq]
    exact (rate n y hy.1).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hy.2) (by positivity)) hn)
  refine ⟨f,hcont,?_,?_⟩
  · intro x hx
    have h₁ : Tendsto (fun n => F (n+1) x) atTop (𝓝 (f x)) :=
      (hf x hx).comp (tendsto_add_atTop_nat 1)
    have h₂ : Tendsto (fun n : ℕ => 2 * R * (1/2 : ℝ)^n / 2 * W x) atTop (𝓝 0) := by
      simpa using (decay.div_const 2).mul_const (W x)
    have he : |f x - T f x| ≤ 0 :=
      le_of_tendsto_of_tendsto (h₁.sub_const (T f x)).abs h₂
        (Eventually.of_forall fun n => by
          change |F (n+1) x - T f x| ≤ _
          rw [step]
          exact ht _ _ (cont n) hcont _ (by positivity) (rate n) x hx)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm
  · intro x hx
    have hr := rate 0 x hx
    change |0 - f x| ≤ _ at hr
    simpa only [zero_sub, abs_neg, pow_zero, mul_one] using hr

end BoltzmannBlowup.Fluid.Regular
