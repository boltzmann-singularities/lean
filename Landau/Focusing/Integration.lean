module

public import Landau.Focusing.Uniform

/-!
# Integrating the Hessian asymptotic

For (1.5) and (1.6) in §4.5, use √(log(1/s)/2) as a primitive scale.
The factor four is obtained from the ratio of H₂* to its time
derivative. Integrating a uniform relative error from a fixed earlier
time gives the same relative precision at the upper endpoint. The
initial term disappears because the primitive diverges.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Focusing
open Singularity

/-- Reciprocal derivative of the primitive, positive for 0 < t < 1. -/
def clockWeight (t : ℝ) : ℝ := 4 * (1 - t) * hessianClock t

/-- Multiplying by the reciprocal derivative produces the factor four. -/
theorem NearFocus.rescale {A : ℝ → Vel → ℝ} {a : ℝ}
    (h : NearFocus (fun t x => A t x / Hstar 2 (1 - t)) a) :
    NearFocus (fun t x => A t x * clockWeight t) (4 * a) := by
  intro α l t x ht hx
  rw [mul_comm]
  apply ((h ht hx).mul (tendsto_Hstar_mul_clock.comp ht)).congr
  intro b
  change A (t b) (x b) / Hstar 2 (1 - t b) * (Hstar 2 (1 - t b) * clockWeight (t b)) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (Hstar_pos 2 _).ne']

variable {F A : ℝ → Vel → ℝ} {a : ℝ}

/-- Growth from a fixed earlier time with relative error δ. -/
theorem clock_error {T t δ : ℝ} {x : Vel} (hT : 0 < T) (ht : t < 1)
    (hTt : T ≤ t) (hδ : 0 < δ)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ y, HasDerivAt (fun u => F u y) (A r y) r)
    (ha : ∀ u ∈ Icc T t, |A u x * clockWeight u - a| ≤ δ) :
    |F t x - a * hessianClock t| ≤
      δ * hessianClock t + |F T x - a * hessianClock T| := by
  have hh {r : ℝ} (hr : r ∈ Icc T t) : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨hT.trans_le hr.1, hr.2.trans_lt ht⟩
  have hle (r) (hr : r ∈ Icc T t) :
      |A r x - a * (1 / clockWeight r)| ≤ δ * (1 / clockWeight r) := by
    have hw : 0 < clockWeight r :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hh hr).2)) (hessianClock_pos (hh hr))
    have he : A r x - a * (1 / clockWeight r) = (A r x * clockWeight r - a) / clockWeight r := by
      field_simp
    rw [he, abs_div, abs_of_pos hw, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (ha r hr) hw.le
  have hb := abs_sub_le_of_deriv_bound (convex_Icc T t)
    (f := fun u => F u x - a * hessianClock u) (g := fun u => δ * hessianClock u)
    (df := fun u => A u x - a * (1 / clockWeight u)) (dg := fun u => δ * (1 / clockWeight u))
    (fun r hr => ((hd r (hh hr) x).sub ((hessianClock_deriv (hh hr)).const_mul a)).hasDerivWithinAt)
    (fun r hr => ((hessianClock_deriv (hh hr)).const_mul δ).hasDerivWithinAt)
    hle ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
  have h₀ := mul_pos hδ (hessianClock_pos (hh (show T ∈ Icc T t from ⟨le_rfl, hTt⟩)))
  linarith only [hb, h₀, abs_sub_abs_le_abs_sub (F t x - a * hessianClock t)
    (F T x - a * hessianClock T)]

/-- A uniform estimate on the time derivative integrates to a uniform
asymptotic for F, with no assumption on its rate at the earlier time. -/
theorem NearFocus.primitive
    (h : NearFocus (fun t x => A t x * clockWeight t) a)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun u => F u x) (A r x) r)
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, ContinuousAt (F r) 0) :
    NearFocus (fun t x => F t x / hessianClock t) a := by
  intro α l t x ht hx
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T, hT, hU⟩ := h.uniform ht hx (half_pos hδ)
  have h₀ := ((((hc T hT).tendsto.comp (spatial_zero ht hx)).sub_const
    (a * hessianClock T)).abs).div_atTop (tendsto_hessianClock.comp ht)
  filter_upwards [hU, h₀.eventually_lt_const (half_pos hδ),
    ht.eventually (Ioo_mem_nhdsLT hT.2)] with b hb hsmall hbt
  have hp := hessianClock_pos (show t b ∈ Ioo (0 : ℝ) 1 from ⟨hT.1.trans hbt.1, hbt.2⟩)
  change |F T (x b) - a * hessianClock T| / hessianClock (t b) < δ / 2 at hsmall
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm (hessianClock (t b)) a, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  refine (clock_error hT.1 hbt.2 hbt.1.le (half_pos hδ) hd hb).trans_lt ?_
  linarith only [(div_lt_iff₀ hp).mp hsmall]

/-- Uniform version of the time integration at the end of §4.5. -/
theorem NearFocus.integrate
    (h : NearFocus (fun t x => A t x / Hstar 2 (1 - t)) a)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun u => F u x) (A r x) r)
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, ContinuousAt (F r) 0) :
    NearFocus (fun t x => F t x / √(log (M (1 - t)))) (4 * a) := by
  intro α l t x ht hx
  have h₁ := (NearFocus.primitive (A := A) (a := 4 * a) (NearFocus.rescale h) hd hc) ht hx
  have h₂ := h₁.mul (tendsto_hessianClock_div_sqrt_log_M.comp ht)
  rw [mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsLT zero_lt_one)] with b hb
  exact div_mul_div_cancel₀ (hessianClock_pos hb).ne'

end Landau.Focusing
