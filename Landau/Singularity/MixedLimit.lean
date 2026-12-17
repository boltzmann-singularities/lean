module

public import Landau.Singularity.ProductLimits

/-!
# The time derivative of the spatial Hessian

Section 4.5. Only the contraction of the second spatial derivative
of the matrix with the limiting scalar Y Hessian survives the H₂*
normalization. Its constant is the product of the two negative
limits in `eq:k` and `eq:curv`. The convergence is uniform along
arbitrary paths in the shrinking focusing region.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Landau.Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
variable {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → Vel}

/-- Bounded factors preserve convergence to zero. -/
theorem tendsto_bounded_mul_zero {F G : α → ℝ} {A : ℝ}
    (hF : ∀ᶠ a in l, |F a| ≤ A) (hG : Tendsto G l (𝓝 0)) :
    Tendsto (fun a => F a * G a) l (𝓝 0) := by
  have h := hG.abs.const_mul A
  rw [abs_zero, mul_zero] at h
  refine tendsto_zero_of_abs_le h ?_
  filter_upwards [hF] with a ha
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- One entry of the differentiated diffusion term after subtracting
the product of the differentiated matrix and the scalar limit. -/
theorem tendsto_entry_error (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : Tendsto t l (𝓝[<] 1)) (hx : Tendsto x l (𝓝 0)) (i j k : Fin 3) :
    Tendsto (fun a =>
      mixed (xx k k) 1 (fun p => diffusion (1 - t a) (g (t a)) p i j *
        Y2 (1 - t a) (g (t a)) i j p) (x a, 0) / Hstar 2 (1 - t a) -
      (if i = j then -c g else 0) *
        (Aword (1 - t a) (g (t a)) (xx k k) i j (x a, 0) / Hstar 2 (1 - t a)))
      l (𝓝 0) := by
  have hY := (tendsto_Y2 hg hr ht hx i j).sub_const (if i = j then -c g else 0)
  rw [sub_self] at hY
  have hA := eventually_Aword_le hg (xx k k) (by simp) ht (fun a => (x a, 0)) i j
  have h₁ := tendsto_bounded_mul_zero hA hY
  have h₂ := tendsto_lower_entry hg ht x i j k
  have h₃ := tendsto_cross_product hg ht x i j k
  have h := (h₁.add h₂).add (h₃.const_mul 2)
  rw [zero_add, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually eventually_preFocus] with a ha
  rw [xx_mul (smooth_A hg ha i j) (smooth_Y2 (hg.smooth _ ha) _ i j)]
  unfold Aword
  ring

private theorem sum_diagonal (z : ℝ) (F : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, (if i = j then z else 0) * F i j) = z * ∑ i, F i i := by
  simp [ite_mul, Finset.mul_sum]

/-- All nine entries together give exactly the contraction of the
trace limit with the scalar velocity curvature. -/
theorem tendsto_diffuse_xx (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun a => ‖x a‖ * D (M (1 - t a))) l (𝓝 0)) (k : Fin 3) :
    Tendsto (fun a =>
      (∑ i, ∑ j, mixed (xx k k) 1 (fun p => diffusion (1 - t a) (g (t a)) p i j *
        Y2 (1 - t a) (g (t a)) i j p) (x a, 0)) / Hstar 2 (1 - t a))
      l (𝓝 (k₀ * c g)) := by
  have h₁ := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_entry_error hg hr ht (tendsto_focus_space ht hx) i j k
  have h₂ := (tendsto_trWord hg ht hx k).const_mul (-c g)
  have h := h₁.add h₂
  simp only [Finset.sum_const_zero, zero_add, neg_mul_neg, mul_comm (c g) k₀] at h
  refine h.congr fun a => ?_
  simp only [Finset.sum_sub_distrib]
  rw [sum_diagonal, ← Finset.sum_div, trWord]
  simp only [Finset.sum_div, sub_add_cancel]

/-- The twice spatially differentiated right hand side in moving
variables, uniformly for |x| D(M) → 0, including the centre. Multiplying
by the physical amplitude gives the coefficient k₀ cε ε² of §4.5. -/
theorem tendsto_mixed_rhs (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun a => ‖x a‖ * D (M (1 - t a))) l (𝓝 0)) (i : Fin 3) :
    Tendsto (fun a => mixed (xx i i) 1 (movingRhs ε (1 - t a) (g (t a))) (x a, 0) /
      Hstar 2 (1 - t a)) l (𝓝 (k₀ * c g * ε)) := by
  have h₁ := tendsto_diffuse_xx hg hr ht hx i
  have h₂ := (tendsto_reaction_xx hg ht x i).const_mul (8 * π)
  have h := (h₁.add h₂).mul_const ε
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually eventually_preFocus] with a ha
  rw [mixed_rhs hg (xx i i) ha]
  ring

end Landau.Singularity
