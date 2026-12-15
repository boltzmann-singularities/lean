module

public import BoltzmannBlowup.Fluid.Gain.Mixed

/-!
# Isolated plane estimate with spatial decay

Section 4, `eq:plane` (4.3). Restore the spatial factor of the faster
narrow input directly, without adding a broad profile. This retains
the full range of velocity exponents, including a slower input with
order larger than three, and allows any spatial exponent in [0,1].
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)

namespace BoltzmannBlowup.Fluid.Gain

variable {ε T t L μ h j : ℝ}

/-- Bound the output spatial scale in terms of the faster trajectory.
The point where the input is evaluated may move by at most one. -/
theorem plane_scale (v u x y : Vel) (ht : |(T - t) / ε| ≤ L)
    (hv : bracket v ≤ 2 * bracket u) (hxy : ‖x - y‖ ≤ 1) :
    bracket ((bracket v)⁻¹ • x) ≤
      ((3 + L) * bracket u + ‖Y ε T t y u‖) / bracket v := by
  have hp := bracket_pos v
  have hy := norm_sub_le (Y ε T t y u) (((T - t) / ε) • u)
  rw [show Y ε T t y u - ((T - t) / ε) • u = y by rw [Y, freeX, add_sub_cancel_right],
    norm_smul, Real.norm_eq_abs] at hy
  have hx := norm_add_le (x - y) y
  rw [sub_add_cancel] at hx
  have hu := mul_le_mul ht (norm_le_bracket u) (norm_nonneg _) ((abs_nonneg _).trans ht)
  have he := bracket_le_norm ((bracket v)⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_eq_div] at he
  refine he.trans ?_
  field_simp
  linarith only [hv, hx, hy, hu, hxy, bracket_one u]

/-- Extract the spatial decay at cost μ powers of the fast velocity.
Seven spatial powers remain in the input. -/
theorem narrow_plane_extract (hμ : 0 ≤ μ) (hμ' : μ ≤ 1)
    (h : ℝ) (x v u : Vel) (ht : |(T - t) / ε| ≤ L) (hv : bracket v ≤ 2 * bracket u) :
    narrow ε T h t x u ≤ ((4 + L) ^ μ * broad μ μ x v) *
      loose ε T (h - μ) t x u := by
  let A := bracket ((bracket u ^ transportB) • Y ε T t x u)
  have hA : 1 ≤ A := bracket_one _
  have hL := (abs_nonneg _).trans ht
  have hV := bracket_pos v
  have hU := bracket_pos u
  have hc : 0 < (4 + L) * bracket u / bracket v := by positivity
  have hs : bracket ((bracket v)⁻¹ • x) ≤ (4 + L) * bracket u / bracket v * A := by
    refine (plane_scale v u x x ht hv (by simp)).trans ?_
    have he : ‖Y ε T t x u‖ ≤ A :=
      (norm_le_bracket _).trans (bracket_le_narrow_bracket _ _ _ _ _)
    have h₁ := le_mul_of_one_le_right (show 0 ≤ (3 + L) * bracket u by positivity) hA
    have h₂ := he.trans (le_mul_of_one_le_left (zero_le_one.trans hA) (bracket_one u))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [h₁, h₂]) hV.le
  have hn := extract_decay (d := 8) hA (bracket_pos _) hc hμ hμ' hs
  rw [show (1:ℝ) - 8 = -7 by norm_num, Real.div_rpow (by positivity) hV.le,
    Real.mul_rpow (by positivity) hU.le, div_eq_mul_inv,
    ← Real.rpow_neg hV.le] at hn
  refine (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hU.le (-h))).trans_eq ?_
  unfold loose broad A
  rw [show -(h - μ) = -h + μ by ring, Real.rpow_add hU]
  ring

/-- Apply spatial extraction to a plane estimate for a general slower input. -/
theorem ordered_narrow_restore {g : Vel → ℝ} {x v : Vel} {C : ℝ}
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (ht : |(T - t) / ε| ≤ L)
    (hg : ∀ z, 0 ≤ g z) (hc : OrderedBound (loose ε T (h - μ) t x) g v C) :
    OrderedBound (narrow ε T h t x) g v (((4 + L) ^ μ * broad μ μ x v) * C) := by
  have hL := (abs_nonneg _).trans ht
  have hC := mul_nonneg (by positivity : 0 ≤ (4 + L) ^ μ) (broad_pos μ μ x v).le
  refine IntegralBound.dom hc hC fun p => ?_
  unfold orderedTerm
  split
  · rename_i ho
    obtain ⟨hv, _, _⟩ := ordered_geometry v p ho
    rw [QplusTerm, QplusTerm, abs_mul, abs_of_pos (narrow_pos ..),
      abs_of_nonneg (hg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (narrow_plane_extract hμ hμ' h x v _ ht hv) (hg _)
  · simp

/-- Formula (4.3) with the spatial factor and the original order h restored.
The same estimate holds on the extension interval, excluding the focus. -/
theorem ordered_plane_spatial (hε : 0 < ε) (hT : 0 ≤ T)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hh : 1 + μ < h) (hj : 2 < j) (hne : j ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (narrow ε T h t x) (fun z => bracket z ^ (-j)) v
        (C * broad (h - max (3 - j) 0) μ x v *
          min 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2)) := by
  obtain ⟨D, hD, hd⟩ := ordered_plane (show 1 < h - μ by linarith) hj hne
  let L := (T + 1) / ε
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(4 + L) ^ μ * D, by positivity, fun t ht ht' x v => ?_⟩
  have hs : |(T - t) / ε| ≤ L :=
    (flight_upper hε hT ht).trans (mul_le_of_le_one_right hL.le (min_le_left _ _))
  refine (ordered_narrow_restore hμ hμ' hs
    (fun u => Real.rpow_nonneg (bracket_pos u).le (-j)) (hd hε ht' x v)).enlarge (le_of_eq ?_)
  have he : bracket v ^ (-μ) * bracket v ^ (-(h - μ) + max (3 - j) 0) =
      bracket v ^ (-(h - max (3 - j) 0)) := by
    rw [← Real.rpow_add (bracket_pos v)]
    congr 1
    ring
  unfold broad
  rw [← he]
  ring

/-- Trade up to two powers of time for velocity decay in (4.3),
retaining the spatial factor. -/
theorem ordered_plane_spatial_weight {α d : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hh : 1 + μ < h) (hj : 2 < j) (hne : j ≠ 3)
    (hα : 0 ≤ α) (hα' : α ≤ 2)
    (hd : d ≤ h - max (3 - j) 0 + α * (1 + transportB)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (narrow ε T h t x) (fun z => bracket z ^ (-j)) v
        (C * timeScale T t ^ (-α) * broad d μ x v) := by
  obtain ⟨D, hD, hc⟩ := ordered_plane_weight hε (show 1 < h - μ by linarith) hj hne
    hα hα' (show d - μ ≤ h - μ - max (3 - j) 0 + α * (1 + transportB) by linarith)
  let L := (T + 1) / ε
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(4 + L) ^ μ * D, by positivity, fun t ht ht' x v => ?_⟩
  have hs : |(T - t) / ε| ≤ L :=
    (flight_upper hε hT ht).trans (mul_le_of_le_one_right hL.le (min_le_left _ _))
  refine (ordered_narrow_restore hμ hμ' hs
    (fun u => Real.rpow_nonneg (bracket_pos u).le (-j)) (hc ht' x v)).enlarge (le_of_eq ?_)
  have he : bracket v ^ (-μ) * bracket v ^ (-(d - μ)) = bracket v ^ (-d) := by
    rw [← Real.rpow_add (bracket_pos v), show -μ + -(d - μ) = -d by ring]
  unfold broad
  rw [← he]
  ring

end BoltzmannBlowup.Fluid.Gain
