module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A local Glaeser estimate

The one-dimensional argument in the proof of Proposition 3 (`prop:uniform`), just
before (4.8) `eq:cross`. Applied to a restriction to a commutator flow,
`local_glaeser` bounds a first derivative by the square root of the density times
its local second derivative scale. The same argument for signed functions gives
the derivative interpolation in §5.

Main declarations
* `local_glaeser`
* `local_derivative_interpolation`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter
open scoped Topology

variable {M S : ℝ} {f : ℝ → ℝ}

/-- Second order control on a segment through the origin. There is no
assumption of continuity of the second derivative. -/
theorem local_taylor_quadratic (hM : 0 ≤ M)
    (h₁ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv (deriv f) x| ≤ M)
    {y : ℝ} (hy : |y| ≤ 1) :
    |f y - f 0 - deriv f 0 * y| ≤ M * y ^ 2 := by
  let g := fun x => f x - deriv f 0 * x
  have hsub : Icc (-|y|) |y| ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hy) hy
  have hd : ∀ x ∈ Icc (-|y|) |y|, HasDerivAt g (deriv f x - deriv f 0) x := by
    intro x hx
    simpa only [mul_one] using!
      (h₁ x (hsub hx)).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (deriv f 0))
  have hdb : ∀ x ∈ Icc (-|y|) |y|, ‖deriv g x‖ ≤ M * |y| := by
    intro x hx
    rw [(hd x hx).deriv]
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le h₂
      (fun z hz => by simpa only [Real.norm_eq_abs] using hb z hz)
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (hsub hx)
    rw [sub_zero, Real.norm_eq_abs x] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hM)
  have h := (convex_Icc (-|y|) |y|).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hdb
    (show (0 : ℝ) ∈ Icc (-|y|) |y| from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (show y ∈ Icc (-|y|) |y| from abs_le.mp le_rfl)
  simp only [g, mul_zero, sub_zero, Real.norm_eq_abs] at h
  rw [sub_right_comm, ← sq_abs y, pow_two, ← mul_assoc]
  exact h

/-- Local Glaeser inequality on a commutator flow. Only the value at zero
and a local second derivative bound enter the scale `M`. -/
theorem local_glaeser
    (h₁ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv (deriv f) x| ≤ M)
    (h₀ : f 0 ≤ M) :
    deriv f 0 ^ 2 ≤ 4 * M * f 0 := by
  have hf := hn 0 (by norm_num)
  rcases hf.eq_or_lt with hf | hf
  · have hmin : IsLocalMin f 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with x hx
      exact hf.symm.trans_le (hn x hx)
    rw [hmin.deriv_eq_zero, ← hf]
    simp
  have hM := hf.trans_le h₀
  let d := Real.sqrt (f 0 / M)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hf hM)
  have hd' : d ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hM).mpr h₀)
  have hd₂ : M * d ^ 2 = f 0 := by
    rw [show d ^ 2 = f 0 / M from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hM.ne']
  have h : ∀ t : ℝ, |t| ≤ 1 → -f 0 - M * t ^ 2 ≤ deriv f 0 * t := by
    intro t ht
    have he := (abs_le.mp (local_taylor_quadratic hM.le h₁ h₂ hb ht)).2
    linarith [hn t (abs_le.mp ht)]
  have hp := h d (by rwa [abs_of_pos hd])
  have hm := h (-d) (by rwa [abs_neg, abs_of_pos hd])
  have hs : (deriv f 0 * d) ^ 2 ≤ (2 * f 0) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  calc
    _ = (deriv f 0 * d) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ _ := hs
    _ = 4 * M * f 0 * d ^ 2 := by
      linarith [congrArg (fun y => y * f 0) hd₂]

/-- The signed interpolation version for the regularity argument in §5.
Taking a constant `M` which bounds the function and the second derivatives
on all balls, the square of the first derivative is controlled by the
local supremum `S`. -/
theorem local_derivative_interpolation
    (h₁ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (hS : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ S)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv (deriv f) x| ≤ M)
    (hSM : S ≤ M) :
    deriv f 0 ^ 2 ≤ 16 * M * S := by
  have h₀ := hS 0 (by norm_num)
  have hM := ((abs_nonneg _).trans h₀).trans hSM
  have he : f 0 + S ≤ 2 * S := by linarith [(abs_le.mp h₀).2]
  have hg := local_glaeser (f := fun x => f x + S) (M := 2 * M)
    (fun x hx => (h₁ x hx).add_const _)
    (by rw [deriv_add_const']; exact h₂)
    (fun x hx => by linarith [(abs_le.mp (hS x hx)).1])
    (by rw [deriv_add_const']; intro x hx; linarith [hb x hx]) (by linarith)
  rw [deriv_add_const'] at hg
  linarith [mul_le_mul_of_nonneg_left he hM]

/-- Symmetrised Taylor estimate for the azimuthal average: the two linear
parts cancel without differentiation of the angular measure. -/
theorem local_symmetric_difference (hM : 0 ≤ M)
    (h₁ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |deriv (deriv f) x| ≤ M)
    {y : ℝ} (hy : |y| ≤ 1) :
    |(f y + f (-y)) / 2 - f 0| ≤ M * y ^ 2 := by
  obtain ⟨ha, hb'⟩ := abs_le.mp (local_taylor_quadratic hM h₁ h₂ hb hy)
  obtain ⟨hc, hd⟩ := abs_le.mp (local_taylor_quadratic hM h₁ h₂ hb (y := -y) (by rwa [abs_neg]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Boltzmann
