module

public import BoltzmannBlowup.Fluid.Gain.Convolution
public import BoltzmannBlowup.Collision.Radial

/-!
# Polynomial gain estimates

Section 4, the polynomial case of `eq:gain`, and Section 6,
`sec:conclude`, at zero velocity. The radial kernel for the slower
partner integrates the faster polynomial profile directly, without a
dyadic partition. Main results are `ordered_polynomial`,
`polynomial_gain`, and `polynomial_gain_zero`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
open BoltzmannBlowup.Regular (bracket_one)

namespace BoltzmannBlowup.Fluid.Gain

private theorem radial_tail {V a m : ℝ} (hV : 0 < V) (ha : 0 ≤ a) (hm : 1 < m) :
    (∫⁻ r in Ici a, ENNReal.ofReal ((V + r) ^ (-m))) ≤
      ENNReal.ofReal (V ^ (1 - m) / (m - 1)) := by
  have hp : -m < -1 := neg_lt_neg hm
  have he : (∫ r in Ioi V, r ^ (-m)) = V ^ (1 - m) / (m - 1) := by
    rw [integral_Ioi_rpow_of_lt hp hV, show -m + 1 = 1 - m by ring,
      show m - 1 = -(1 - m) by ring, div_neg, neg_div]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi V)] fun r : ℝ => r ^ (-m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (hV.trans (mem_Ioi.mp hr)).le _
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← he,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hV) hn,
    ← lintegral_indicator measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ (-m))),
    ← lintegral_add_left_eq_self ((Ioi V).indicator (fun r => ENNReal.ofReal (r ^ (-m)))) V]
  refine (lintegral_mono_set (Ioi_subset_Ioi ha)).trans (le_of_eq ?_)
  rw [← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr fun r => by simp [Set.indicator]

private theorem radial_factor {m : ℝ} (hm : 1 < m)
    (g : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    ENNReal.ofReal |orderedTerm (fun u => bracket u ^ (-m)) g v p| ≤
      ENNReal.ofReal (4 ^ m) *
        (ENNReal.ofReal |g (postW v p.1 p.2.val)| *
          ENNReal.ofReal ((bracket v + ‖v - p.1‖) ^ (-m))) := by
  unfold orderedTerm
  split
  · rename_i h
    have hu := bracket_pos (postV v p.1 p.2.val)
    have hv := bracket_pos v
    simp only [QplusTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le (-m))]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      mul_comm |g _|, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (decay_compare (by positivity) hu (by norm_num) (by linarith)
        (ordered_geometry v p h).2.2) (abs_nonneg _))
  · simp

/-- Ordered estimate for any measurable slower input with finite convolution.
Only the order of the faster polynomial has to exceed one. -/
theorem ordered_polynomial_of_convolution {m D : ℝ} (hm : 1 < m)
    {g : Vel → ℝ} (hg : Measurable g) {v : Vel}
    (hd : IntegralBound volume (fun z => ‖z - v‖ ^ (-(1 : ℝ)) * g z) D) :
    OrderedBound (fun u => bracket u ^ (-m)) g v
      (4 ^ m * (2 * (bracket v ^ (1 - m) / (m - 1)) * D)) := by
  have hV := bracket_pos v
  have hm' := sub_pos.mpr hm
  let B := bracket v ^ (1 - m) / (m - 1)
  have hb : 0 < B := by unfold B; positivity
  have hn := hd.nonneg
  refine ⟨by positivity, (lintegral_mono (radial_factor hm g v)).trans ?_⟩
  let R := fun (_ r : ℝ) => ENNReal.ofReal ((bracket v + r) ^ (-m))
  have hR : Measurable (Function.uncurry R) := by unfold Function.uncurry R; fun_prop
  have hf : Measurable (fun z => ENNReal.ofReal |g z|) := by fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
    lintegral_postW_radial v hf hR]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right hd.le _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  refine le_trans (mul_le_mul_right (mul_le_mul_right
    (radial_tail hV (norm_nonneg (z - v)) hm) _) _) ?_
  change ENNReal.ofReal |g z| * (ENNReal.ofReal (2 / ‖z - v‖) * ENNReal.ofReal B) ≤
    ENNReal.ofReal (2 * B) * ENNReal.ofReal |‖z - v‖ ^ (-(1 : ℝ)) * g z|
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ‖z - v‖⁻¹)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Polynomial weight on the faster input and any integrable polynomial
weight on the slower one. -/
theorem ordered_polynomial {m j : ℝ} (hm : 1 < m) (hj : 3 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, OrderedBound (fun u => bracket u ^ (-m))
      (fun z => bracket z ^ (-j)) v (C * bracket v ^ (-m)) := by
  obtain ⟨D, hD, hd⟩ := convolution_integrable zero_le_one (by norm_num) hj
  have hm' := sub_pos.mpr hm
  refine ⟨4 ^ m * (2 / (m - 1) * D), by positivity, fun v => ?_⟩
  refine (ordered_polynomial_of_convolution hm (by unfold bracket; fun_prop) (hd v)).enlarge
    (le_of_eq ?_)
  have hV := bracket_pos v
  rw [show 1 - m = -m + 1 by ring, Real.rpow_add hV, Real.rpow_one, Real.rpow_neg_one]
  field_simp

/-- Stability of each polynomial velocity weight of order greater than
three under the full gain. -/
theorem polynomial_gain {m : ℝ} (hm : 3 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, Bound (fun u => bracket u ^ (-m))
      (fun z => bracket z ^ (-m)) v (C * bracket v ^ (-m)) := by
  obtain ⟨D, hD, hd⟩ := ordered_polynomial (show 1 < m by linarith) hm
  have h : Measurable (fun u => bracket u ^ (-m)) := by unfold bracket; fun_prop
  refine ⟨2 * D, by positivity, fun v => ?_⟩
  exact (Bound.of_ordered (hd v) (hd v) h h).enlarge (le_of_eq (by ring))

/-- Uniform estimate at zero velocity with the weaker polynomial decay
of Section 6. The bound already holds for any exponent greater than two. -/
theorem polynomial_gain_zero {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ Bound (fun u => bracket u ^ (-m)) (fun z => bracket z ^ (-m)) 0 C := by
  have h : Measurable (fun u => bracket u ^ (-m)) := by unfold bracket; fun_prop
  by_cases h3 : 3 < m
  · obtain ⟨C, hC, hc⟩ := polynomial_gain h3
    exact ⟨_, mul_pos hC (Real.rpow_pos_of_pos (bracket_pos _) _), hc 0⟩
  let j := (2 + m) / 2
  have hj : 2 < j := by unfold j; linarith
  have hj' : j < 3 := by unfold j; linarith
  obtain ⟨D, hD, hd⟩ := convolution_subcritical zero_le_one (show 1 ≤ j by linarith) hj'
    (by linarith)
  have hD' := ordered_polynomial_of_convolution (show 1 < m by linarith)
    (by unfold bracket; fun_prop) (hd 0)
  have hk : ∀ u : Vel, |bracket u ^ (-m)| ≤ 1 * bracket u ^ (-j) := by
    intro u
    rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos u).le _), one_mul]
    exact decay_mono (by unfold j; linarith) _
  have h' := hD'.dom zero_le_one zero_le_one (F := fun u => bracket u ^ (-m))
    (fun u => by rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (bracket_pos u).le _)]) hk
  have H := Bound.of_ordered h' h' h h
  exact ⟨_, add_pos_of_pos_of_nonneg zero_lt_one (IntegralBound.nonneg H),
    H.enlarge (le_add_of_nonneg_left zero_le_one)⟩

end BoltzmannBlowup.Fluid.Gain
