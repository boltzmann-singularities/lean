module

public import Landau.Linear.Lift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

/-!
# Taylor estimates in a fixed direction

For the alternative construction in §3.1 (`eq:delay`), symmetric differences
have no term of first order. Both the stability estimate and the limiting
equation use the resulting second-order bound. The direction is fixed along a
line even when chosen using the value of a vector field at its centre.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial Hessian tested twice against a fixed vector. -/
def second (u : E → ℝ) (x v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x v v

/-- The repeated directional derivative agrees with the Fréchet Hessian. -/
theorem second_eq_iterated (u : E → ℝ) (x v : E) :
    second u x v = iteratedFDeriv ℝ 2 u x ![v, v] := by
  rw [iteratedFDeriv_two_apply]
  rfl

/-- Two tangent lifts contain the second derivative in a fixed direction. -/
theorem liftSource_twice (f : ℝ → E → ℝ) (t : ℝ) (hf : ContDiff ℝ ∞ (f t)) (x v : E) :
    liftSource (liftSource f) t ((x, v), (v, 0)) = second (f t) x v := by
  let π := ContinuousLinearMap.fst ℝ E E
  let σ := ContinuousLinearMap.snd ℝ E E
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x).hasFDerivAt
  have hu := (hd.comp (x, v) (π.hasFDerivAt)).clm_apply σ.hasFDerivAt
  change fderiv ℝ (fun z => (fderiv ℝ (f t) ∘ π) z (σ z)) (x, v) (v, 0) = _
  rw [hu.fderiv]
  change fderiv ℝ (f t) x 0 + second (f t) x v = _
  rw [map_zero, zero_add]

/-- Differentiation of a straight line in space. -/
theorem line_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

/-- Differentiation along a straight line gives a directional first derivative. -/
theorem line_deriv_fun {u : E → ℝ} (hu : Differentiable ℝ u) (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => u (x + r • v))
      (fderiv ℝ u (x + t • v) v) t :=
  (hu _).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)

/-- The derivative of the slope along a line is the Hessian on that line. -/
theorem line_deriv_slope {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fderiv ℝ u (x + r • v) v)
      (second u (x + t • v) v) t := by
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h := ((hd _).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)).clm_apply
    (hasDerivAt_const t v)
  simpa [Function.comp_def, second] using h

private theorem mean_abs {f g : ℝ → ℝ} {r C : ℝ} (hr : 0 ≤ r)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, |t| ≤ r → |g t| ≤ C) {s : ℝ} (hs : |s| ≤ r) :
    |f s - f 0| ≤ C * |s| := by
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := C) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t (abs_le.mpr ht))
    (show 0 ∈ Icc (-r) r from ⟨neg_nonpos.mpr hr, hr⟩) (abs_le.mp hs)
  simpa [Real.norm_eq_abs] using h

/-- Taylor's estimate with a prescribed approximate second derivative.
The less sharp constant here allows a proof using just two mean value bounds. -/
theorem taylor_line {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) {r A C s : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, |t| ≤ r → |second u (x + t • v) v - A| ≤ C)
    (hs : |s| ≤ r) :
    |u (x + s • v) - u x - fderiv ℝ u x v * s - A / 2 * s ^ 2| ≤ C * r ^ 2 := by
  let m := fderiv ℝ u x v
  let g (t : ℝ) := fderiv ℝ u (x + t • v) v - m - A * t
  let f (t : ℝ) := u (x + t • v) - u x - m * t - A / 2 * t ^ 2
  have hg (t : ℝ) : HasDerivAt g (second u (x + t • v) v - A) t := by
    simpa [g, Pi.sub_def] using (((line_deriv_slope hu x v t).sub_const m).sub
      ((hasDerivAt_id' t).const_mul A))
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have h₁ := ((line_deriv_fun (hu.differentiable (by simp)) x v t).sub_const (u x)).sub
      ((hasDerivAt_id' t).const_mul m)
    have h₂ := ((hasDerivAt_id' t).pow 2).const_mul (A / 2)
    convert h₁.sub h₂ using 1
    simp [g]
    ring
  have hg' (t : ℝ) (ht : |t| ≤ r) : |g t| ≤ C * r := by
    have hh := mean_abs hr hg h ht
    rw [show g 0 = 0 by simp [g, m], sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ht hC)
  have hh := mean_abs hr hf hg' hs
  rw [show f 0 = 0 by simp [f], sub_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hs (mul_nonneg hC hr)).trans_eq
    (by ring))

/-- Central differences approximate the second directional derivative. -/
theorem central_error {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) {r A C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, |t| ≤ r → |second u (x + t • v) v - A| ≤ C) :
    |u (x + r • v) + u (x + (-r) • v) - 2 * u x - r ^ 2 * A| ≤ 2 * C * r ^ 2 := by
  have hp := abs_le.mp (taylor_line hu x v hr hC h (s := r) (abs_of_nonneg hr).le)
  have hm := abs_le.mp (taylor_line hu x v hr hC h (s := -r) (by rw [abs_neg, abs_of_nonneg hr]))
  exact abs_le.mpr ⟨by linarith only [hp.1, hm.1], by linarith only [hp.2, hm.2]⟩

end Landau.Linear
