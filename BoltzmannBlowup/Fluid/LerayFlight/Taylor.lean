module

public import BoltzmannBlowup.Fluid.LerayFlight.Costs

/-!
# Quadratic remainder for an outward shift

Both the acoustic observation and its energy depend on the first
derivative of the radial profile. Smooth compact support permits a
uniform first-order expansion of the translation in this norm
for the proof of Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {a b d s T M : ℝ} {g : ℝ → ℝ}

/-- Shift a radial profile outwards by d. -/
def outward (d : ℝ) (g : ℝ → ℝ) (r : ℝ) := g (r-d)

/-- Error in translating a profile by s after shifting by d. -/
def residual (g : ℝ → ℝ) (d s : ℝ) (r : ℝ) :=
  outward (d+s) g r + (-1) * outward d g r + s * deriv (outward d g) r

/-- Translation commutes with the radial derivative. -/
theorem Annular.outward_deriv (h : Annular a b g) (d : ℝ) :
    deriv (outward d g) = outward d (deriv g) := by
  ext r
  have hg := (h.smooth.differentiable (by simp) (r-d)).hasDerivAt
  exact (hg.comp r ((hasDerivAt_id' r).sub_const d)).deriv.trans (mul_one _)

/-- The same radial size works for all translates. -/
theorem Annular.outward_size (h : Annular a b g) (hm : Size g M) (d : ℝ) :
    Size (outward d g) M := by
  refine ⟨hm.pos,fun r => hm.value _,?_⟩
  rw [h.outward_deriv]
  exact fun r => hm.derivative _

/-- Translates by bounded amounts have a common annular support bound. -/
theorem Annular.outward (h : Annular a b g) (hd : d ∈ Icc 0 T) :
    Annular a (b+T) (LerayFlight.outward d g) :=
  (h.slide hd.1).widen h.pos (le_add_of_nonneg_right hd.1) (add_le_add_right hd.2 _)

/-- The remainder has the same common support bound. -/
theorem Annular.remainder (h : Annular a b g) (hd : d ∈ Icc 0 T) (hs : d+s ∈ Icc 0 T) :
    Annular a (b+T) (residual g d s) :=
  ((h.outward hs).add_scaled (h.outward hd) (-1)).add_scaled (h.outward hd).diff s

private theorem scalar_taylor (h : Annular a b g) (hm : Size (deriv g) M)
    (x : ℝ) (hs : 0 < s) :
    |g (x-s) - g x + s * deriv g x| ≤ M*s^2 := by
  have ht : x-s < x := sub_lt_self _ hs
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope g ht h.smooth.continuous.continuousOn
    (h.smooth.differentiable (by simp)).differentiableOn
  rw [sub_sub_cancel,eq_div_iff hs.ne'] at he
  have hd : |deriv g x - deriv g z| ≤ M * |x-z| := by
    simp only [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r _ => h.diff.smooth.differentiable (by simp) r)
      (fun r _ => by rw [Real.norm_eq_abs]; exact hm.derivative r) convex_univ
      (mem_univ z) (mem_univ x)
  have hdist : |x-z| ≤ s := by
    rw [abs_of_pos (sub_pos.mpr hz.2)]
    linarith only [hz.1]
  have hid : g (x-s) - g x + s * deriv g x = s * (deriv g x - deriv g z) :=
    by linarith only [he]
  rw [hid,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hdist hm.pos.le)) hs.le).trans_eq (by ring)

private theorem residual_eq (h : Annular a b g) (d s r : ℝ) :
    residual g d s r = g (r-d-s) - g (r-d) + s * deriv g (r-d) := by
  rw [residual,h.outward_deriv]
  unfold outward
  rw [show r-(d+s) = r-d-s by ring]
  ring

private theorem residual_deriv (h : Annular a b g) (hd : d ∈ Icc 0 T) (hs : d+s ∈ Icc 0 T) :
    deriv (residual g d s) = residual (deriv g) d s := by
  ext r
  have h₁ := ((h.outward hs).smooth.differentiable (by simp) r).hasDerivAt
  have h₂ := ((h.outward hd).smooth.differentiable (by simp) r).hasDerivAt
  have h₃ := ((h.outward hd).diff.smooth.differentiable (by simp) r).hasDerivAt
  refine ((h₁.fun_add (h₂.const_mul (-1))).fun_add (h₃.const_mul s)).deriv.trans ?_
  rw [h.outward_deriv,h.outward_deriv]
  rfl

/-- The size of the translation remainder is quadratic, uniformly
in the initial outward shift over any fixed interval. -/
theorem Annular.taylor (h : Annular a b g) :
    ∃ M > (0:ℝ), ∀ {T d s : ℝ}, d ∈ Icc 0 T → d+s ∈ Icc 0 T → 0 < s →
      Size (residual g d s) (M*s^2) := by
  obtain ⟨M₁,hm⟩ := h.diff.size
  obtain ⟨M₂,hn⟩ := h.diff.diff.size
  have h₁ := hm.pos
  have h₂ := hn.pos
  refine ⟨max M₁ M₂,by positivity,fun {T d s} hd hs hpos => ⟨by positivity,?_,?_⟩⟩
  · intro r
    rw [residual_eq h]
    exact (scalar_taylor h hm _ hpos).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _))
  · intro r
    rw [residual_deriv h hd hs,residual_eq h.diff]
    exact (scalar_taylor h.diff hn _ hpos).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _))


end BoltzmannBlowup.Fluid.LerayFlight
