module

public import BoltzmannBlowup.Fluid.HeatPositive.Strict

/-!
# The localized travelling barrier

In §2 (`sec:regular`, `eq:approx`) a compact barrier carries a
strictly positive lower bound from a point of the initial seed to a
point at positive time. Clipping outside the ball is harmless because
contact at a negative minimum is impossible there.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S t r a K C : ℝ} {U : Field} {ψ : Vel → ℝ} {y v x : Vel}

/-- The moving quadratic barrier cut off on the boundary of the ball. -/
def bump (y v : Vel) (r a K t : ℝ) (x : Vel) :=
  a * Real.exp (-K * t) * (max 0 (deficit y v r t x)) ^ 2

/-- Outside its moving ball the barrier vanishes. -/
theorem bump_zero (hn : deficit y v r t x ≤ 0) (a K : ℝ) :
    bump y v r a K t x = 0 := by
  simp [bump,max_eq_left hn]

/-- At positive values the smooth interior formula applies in a neighborhood. -/
theorem bump_below (hr : 0 < r) (ha : 0 < a)
    (hc : ‖U t x - v‖ ^ 2 ≤ C) (hn : 0 < bump y v r a (damping C r) t x) :
    Below S U (bump y v r a (damping C r)) t x := by
  have hq : 0 < deficit y v r t x := by
    by_contra! hq
    rw [bump_zero hq] at hn
    exact (lt_irrefl _ hn)
  refine ⟨interiorBump y v r a (damping C r),?_,interior_strict _ _ _ hc hr ha⟩
  have hd : Continuous (Function.uncurry (deficit y v r)) := by
    unfold Function.uncurry deficit offset
    fun_prop
  have hq' : 0 < Function.uncurry (deficit y v r) (t,x) := hq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hq')] with z hz
  have he : 0 < deficit y v r z.1 z.2 := hz
  simp only [Function.uncurry,bump,interiorBump,max_eq_right he.le]

/-- A fixed exterior region on the closed slab where the barrier vanishes. -/
theorem bump_far (hr : 0 < r) (ht : t ∈ Icc 0 S)
    (hx : ‖y‖ + S * ‖v‖ + r ≤ ‖x‖) (a K : ℝ) : bump y v r a K t x = 0 := by
  have h₁ := norm_sub_norm_le x (y + t • v)
  have h₂ := norm_add_le y (t • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
  have h₄ : r ≤ ‖offset y v t x‖ := by
    unfold offset
    linarith only [hx,h₁,h₂,h₃]
  exact bump_zero (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h₄ 2)) a K

/-- A positive seed dominates a small initial bump, irrespective of the
subsequent speed or damping rate. -/
theorem bump_fits (hp : Seed ψ) :
    ∃ y : Vel, ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ ∀ v K x, bump y v r a K 0 x ≤ ψ x := by
  obtain ⟨y,hy⟩ := hp.nonzero
  let c := ψ y / 2
  have hc : 0 < c := half_pos hy
  have he : ∀ᶠ x in 𝓝 y, c < ψ x :=
    hp.smooth.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hy))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨y,r,c / (r^2)^2,hr,by positivity,?_⟩
  intro v K x
  by_cases hq : 0 < deficit y v r 0 x
  · have hq' : 0 < r^2 - ‖x-y‖^2 := by simpa [deficit,offset] using hq
    have hx : ‖x-y‖ < r := by
      by_contra! hn
      exact (pow_le_pow_left₀ hr.le hn 2).not_gt (sub_pos.mp hq')
    have hc' : c < ψ x := hb (by rwa [Metric.mem_ball,dist_eq_norm])
    have hs := pow_le_pow_left₀ hq'.le (sub_le_self _ (sq_nonneg ‖x-y‖)) 2
    simp only [bump,max_eq_right hq'.le,deficit,offset,zero_smul,add_zero,mul_zero,
      Real.exp_zero,mul_one]
    refine le_trans ?_ hc'.le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hs hc.le
  · rw [bump_zero (le_of_not_gt hq)]
    exact hp.nonnegative _

end BoltzmannBlowup.Fluid.Thermal.Positive
