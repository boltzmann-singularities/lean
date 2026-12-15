module

public import BoltzmannBlowup.Fluid.Renormalized.Dissipation

/-!
# Pointwise bounds by collision production

Uniform integrability of the normalised source for Remark 4,
`sec:conclude`, rests on a scalar estimate. For a large ratio of
outgoing to incoming products the logarithm absorbs the difference.
For bounded ratios `pair_square` uses a quadratic estimate. The
combined bound is `uniform_pair`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {a b x y g k C η : ℝ}

/-- Entropy production for an outgoing and an incoming product. -/
def cost (a b : ℝ) := (a-b) * Real.log (a/b) / 4

/-- Elementary quadratic estimate from below for the logarithmic production. -/
theorem pair_square (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2 ≤ 4 * max a b * cost a b := by
  unfold cost
  rcases le_total b a with h | h
  · rw [max_eq_left h,Real.log_div ha.ne' hb.ne']
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rw [Real.log_div hb.ne' ha.ne',mul_sub a (b/a),mul_div_cancel₀ _ ha.ne'] at hl
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]
  · rw [max_eq_right h]
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
    rw [mul_sub,mul_div_cancel₀ _ hb.ne'] at hl
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

/-- A square-root decay bound for the multiplier absorbs one incoming factor. -/
theorem multiplier (hx : 0 < x) (hC : 0 ≤ C) (hg : |g| ≤ C / Real.sqrt (1+x)) :
    |g| ≤ C ∧ g^2*x ≤ C^2 := by
  have hu := Real.one_le_sqrt.mpr (le_add_of_nonneg_right hx.le)
  have hs := (div_le_self hC hu)
  have h₁ := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp hg) 2
  rw [mul_pow,sq_abs,Real.sq_sqrt (by positivity)] at h₁
  exact ⟨hg.trans hs,by linarith only [h₁,sq_nonneg g]⟩

private theorem lower_square {u A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : u ^ 2 ≤ 4*A*B) : |u| ≤ A+B := by
  nlinarith only [ha,hb,h,sq_nonneg (A-B),sq_abs u,abs_nonneg u]

/-- When the ratio is bounded, Young's inequality recovers the other
incoming factor as the only error. -/
theorem bounded_ratio {L D : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hl : max a (x*y) ≤ L*(x*y)) (hL : 0 < L) (hd : C^2*L ≤ D*η) (hD : 0 ≤ D)
    (hη : 0 < η) (hg : g^2*x ≤ C^2) :
    |g*(a-x*y)| ≤ η * cost a (x*y) + D*y := by
  have hc : 0 ≤ cost a (x*y) := signed_log_nonneg ha.le (mul_pos hx hy).le
  refine lower_square (mul_nonneg hη.le hc) (mul_nonneg hD hy.le) ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (pair_square ha (mul_pos hx hy)) (sq_nonneg g)).trans ?_
  have hh : g^2 * max a (x*y) ≤ D*η*y := by
    refine (mul_le_mul_of_nonneg_left hl (sq_nonneg g)).trans ?_
    rw [show g^2 * (L*(x*y)) = g^2*x*L*y by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hg hL.le).trans hd) hy.le
  linarith only [mul_le_mul_of_nonneg_right hh hc]

/-- A large ratio makes the entropy production dominate the absolute
source for every bounded multiplier. -/
theorem large_ratio (hb : 0 < b)
    (hC : 0 ≤ C) (hη : 0 < η) (hg : |g| ≤ C)
    (hr : Real.exp (4*C/η)*b ≤ a) : |g*(a-b)| ≤ η * cost a b := by
  have ht := Real.one_le_exp_iff.mpr (show 0 ≤ 4*C/η by positivity)
  have h := (le_mul_of_one_le_left hb.le ht).trans hr
  have hh := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hb).mpr hr)
  rw [Real.log_exp] at hh
  have hd := (div_le_iff₀ hη).mp hh
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)]

/-- Uniform scalar estimate including a cap on the collision frequency. -/
theorem uniform_pair (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ {a x y k g : ℝ}, 0 < a → 0 < x → 0 < y →
      k ∈ Icc 0 1 → |g| ≤ C / Real.sqrt (1+x) →
      |k*g*(a-x*y)| ≤ η * (k * cost a (x*y)) + D*y := by
  let L := Real.exp (4*C/η)
  have hL : 0 < L := Real.exp_pos _
  have hl : 1 ≤ L := Real.one_le_exp_iff.mpr (by positivity)
  let D := (C^2 * L + 1) / η
  have hD : 0 < D := by unfold D; positivity
  have hd : C^2 * L ≤ D*η := by
    unfold D
    rw [div_mul_cancel₀ _ hη.ne']
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨D,hD,fun {a x y k g} ha hx hy hk hg => ?_⟩
  obtain ⟨h₁,h₂⟩ := multiplier hx hC hg
  have hh : |g*(a-x*y)| ≤ η * cost a (x*y) + D*y := by
    rcases le_total a (L*(x*y)) with h | h
    · exact bounded_ratio ha hx hy
        (max_le h (le_mul_of_one_le_left (mul_pos hx hy).le hl)) hL hd hD.le hη h₂
    · exact (large_ratio (mul_pos hx hy) hC hη h₁ h).trans
        (le_add_of_nonneg_right (mul_pos hD hy).le)
  rw [mul_assoc, abs_mul k,abs_of_nonneg hk.1]
  refine (mul_le_mul_of_nonneg_left hh hk.1).trans ?_
  rw [mul_add,mul_left_comm k η]
  exact add_le_add le_rfl (mul_le_of_le_one_left (mul_pos hD hy).le hk.2)

end BoltzmannBlowup.Fluid.Renormalized
