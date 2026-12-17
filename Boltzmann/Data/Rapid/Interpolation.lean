module

public import Boltzmann.Data.Rapid.Ball

/-!
# Interpolating the rapid decay of phase derivatives

The argument after `eq:mom` (5.1) uses a first-order Taylor expansion of a
tensor-valued phase derivative. An increment of length k⁻¹ converts pointwise k⁻²
decay and a uniform second derivative bound into k⁻¹ decay for the next
derivative. The operator norm estimate is dimension independent.

The main results are `scaled_gradient` and `next_decay`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Set Metric
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Vel × Vel → E} {B : ℝ}

/-- First-order Taylor estimate with a Lipschitz derivative. -/
theorem taylor_bound (hg : Differentiable ℝ g) (hB : 0 ≤ B)
    (hlip : ∀ z w, ‖fderiv ℝ g w - fderiv ℝ g z‖ ≤ B * ‖w - z‖) (z w : Vel × Vel) :
    ‖g w - g z - fderiv ℝ g z (w - z)‖ ≤ B * ‖w - z‖ ^ 2 := by
  let S := closedBall z ‖w - z‖
  let D := fderiv ℝ g z
  have hd (u : Vel × Vel) (_ : u ∈ S) :
      HasFDerivWithinAt (fun y => g y - D y) (fderiv ℝ g u - D) S u :=
    ((hg u).hasFDerivAt.sub D.hasFDerivAt).hasFDerivWithinAt
  have hb (u : Vel × Vel) (hu : u ∈ S) : ‖fderiv ℝ g u - D‖ ≤ B * ‖w - z‖ := by
    apply (hlip z u).trans
    exact mul_le_mul_of_nonneg_left (by simpa [S, mem_closedBall, dist_eq_norm] using hu) hB
  have h := (convex_closedBall z ‖w - z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (mem_closedBall_self (norm_nonneg _)) (show w ∈ S by simp [S, dist_eq_norm])
  rw [map_sub, sub_sub_sub_comm, sq, ← mul_assoc]
  exact h

/-- Local bound for the gradient by a finite difference of length 1/k. -/
theorem scaled_gradient (hg : Differentiable ℝ g) (hB : 0 ≤ B)
    (hlip : ∀ z w, ‖fderiv ℝ g w - fderiv ℝ g z‖ ≤ B * ‖w - z‖)
    {k C : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C) (z : Vel × Vel)
    (hlocal : ∀ w, ‖w - z‖ ≤ 1 → k ^ 2 * ‖g w‖ ≤ C) :
    k * ‖fderiv ℝ g z‖ ≤ 2 * C + B := by
  have hk0 := zero_lt_one.trans_le hk
  rw [mul_comm, ← le_div_iff₀ hk0]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := z + k⁻¹ • v
  have he : w - z = k⁻¹ • v := add_sub_cancel_left _ _
  have hw : ‖w - z‖ = k⁻¹ := by
    rw [he, norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
  have hr := taylor_bound hg hB hlip z w
  rw [hw] at hr
  have hu : ‖fderiv ℝ g z (w - z)‖ ≤ ‖g w‖ + ‖g z‖ + B * k⁻¹ ^ 2 := by
    have h := norm_sub_le (g w - g z) (g w - g z - fderiv ℝ g z (w - z))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (norm_sub_le _ _) hr)
  rw [he, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hu
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg k)
  have he' : k ^ 2 * (k⁻¹ * ‖fderiv ℝ g z v‖) = ‖fderiv ℝ g z v‖ * k := by field_simp
  have hb' : k ^ 2 * (B * k⁻¹ ^ 2) = B := by field_simp
  rw [he', mul_add, hb', mul_add] at hu'
  rw [le_div_iff₀ hk0]
  linarith only [hu', hlocal z (by simp), hlocal w (hw.trans_le (inv_le_one_of_one_le₀ hk))]

end

/-- The derivative of a phase tensor is Lipschitz with the same constant
as the norm bound on the next tensor of order two higher. -/
theorem tensor_lipschitz {f : Vel × Vel → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    {B : ℝ} (hb : ∀ w, ‖iteratedFDeriv ℝ (j + 2) f w‖ ≤ B) (z w : Vel × Vel) :
    ‖fderiv ℝ (iteratedFDeriv ℝ j f) w - fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤
      B * ‖w - z‖ := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Vel × Vel) ℝ
  have he := e.isometry.dist_eq (iteratedFDeriv ℝ (j + 1) f w) (iteratedFDeriv ℝ (j + 1) f z)
  rw [dist_eq_norm, dist_eq_norm] at he
  rw [fderiv_iteratedFDeriv]
  refine he.trans_le ?_
  apply (convex_univ : Convex ℝ (univ : Set (Vel × Vel))).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable_iteratedFDeriv (m := j + 1) (mod_cast ENat.natCast_lt_top (j + 1)) x)
    _ (mem_univ z) (mem_univ w)
  intro x _
  rw [norm_fderiv_iteratedFDeriv]
  exact hb x

/-- A single inductive step in the proof of rapid decay. -/
theorem next_decay (d : Mode) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    {f : Vel × Vel → ℝ} (hf : ContDiff ℝ ∞ f) (j N : ℕ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ w, ‖iteratedFDeriv ℝ (j + 2) f w‖ ≤ B)
    (hc : ∀ w : Vel × Vel, d.weight t w.1 w.2 ^ (2 * N) * ‖iteratedFDeriv ℝ j f w‖ ≤ C)
    (z : Vel × Vel) :
    d.weight t z.1 z.2 ^ N * ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ 2 * (3 ^ (2 * N) * C) + B := by
  rw [← norm_fderiv_iteratedFDeriv]
  refine scaled_gradient (hf.differentiable_iteratedFDeriv (m := j)
    (mod_cast ENat.natCast_lt_top j)) hB
    (tensor_lipschitz hf j hb) (one_le_pow₀ (d.one_le_weight _ _ _)) (by positivity) z ?_
  intro w hw
  rw [← pow_mul, Nat.mul_comm N]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.weight_pos _ _ _).le
    (d.comparable ht z w hw) (2 * N)) (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc w) (by positivity)

end Boltzmann.Povzner
