module

public import BoltzmannBlowup.Fluid.Pulse.Slope

/-!
# Pairing the two opposite velocities

The positive current in `eq:free` gains from cancellation of the two
axial cutoffs. The transverse coordinate is unchanged by reversing the
velocity. We estimate both the resulting difference and its spatial
derivative on the axial length scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- Odd difference in velocity of the common cutoff. -/
def pair (n : ℕ) (L : ℝ) (y w : Vel) : ℝ :=
  mask n L y w - mask n L y (-w)

/-- Only the longitudinal factor changes under velocity reversal. -/
theorem pair_eq (n : ℕ) (L : ℝ) (y w : Vel) :
    pair n L y w =
      (longitudinal n (y + L • w) - longitudinal n (y + L • (-w))) * lateral n w y := by
  rw [pair, mask_eq, mask_eq, lateral_neg, sub_mul]

/-- Angular support of the paired kernel. -/
theorem pair_cone {n : ℕ} {L : ℝ} {y w : Vel} (h : pair n L y w ≠ 0) :
    cone n y w := by
  rw [pair_eq] at h
  exact lateral_support (right_ne_zero_of_mul h)

/-- Smoothness of the paired kernel and its uniform velocity support. -/
theorem pair_sample (n : ℕ) (L : ℝ) : Sample (pair n L) := by
  have h : ContDiff ℝ ∞ (fun p : Phase => (p.1,-p.2)) := by fun_prop
  refine ⟨?_, fun y w hs => (pair_cone (n := n) (L := L) (y := y) (w := w) hs).2.1⟩
  let f := Function.uncurry (mask n L)
  let g := fun p : Phase => (p.1,-p.2)
  have he : Function.uncurry (pair n L) = f - (f ∘ g) := rfl
  rw [he]
  have h₁ : ContDiff ℝ ∞ f := (mask_sample n L).smooth
  apply ContDiff.sub h₁
  apply h₁.comp
  exact h

/-- Exact expression for the current after pairing. -/
theorem pair_average (n : ℕ) (L : ℝ) :
    average (weighted (mask n L)) = ((1:ℝ)/2) • average (weighted (pair n L)) := by
  funext y
  let f := weighted (mask n L) y
  have he (w : Vel) : weighted (pair n L) y w = f w + f (-w) := by
    simp only [weighted, pair, sub_smul, f, smul_neg]
    rw [sub_eq_add_neg]
  have h : Integrable f := (mask_sample n L).weighted_sample.integrable y
  change (∫ w, f w) = ((1:ℝ)/2) • (∫ w, weighted (pair n L) y w)
  simp_rw [he]
  rw [integral_add h h.comp_neg, integral_neg_eq_self, ← two_smul ℝ, smul_smul]
  norm_num

private theorem mask_length {n : ℕ} {L : ℝ} {y w : Vel}
    (hL : 0 ≤ L) (h : mask n L y w ≠ 0) : L ≤ 16 * sc n β + 2 * ‖y‖ := by
  have hu := (gate_support (p := flight n L y w) h).1
  change ‖y + L • w‖ ≤ 8 * sc n β at hu
  have hv := norm_sub_le (y + L • w) y
  rw [add_sub_cancel_left, norm_smul_of_nonneg hL] at hv
  linarith only [hv, hu, mul_le_mul_of_nonneg_left (mask_cone h).1 hL]

/-- Flight length constraint on the support of the paired kernel. -/
theorem pair_length {n : ℕ} {L : ℝ} {y w : Vel}
    (hL : 0 ≤ L) (h : pair n L y w ≠ 0) : L ≤ 16 * sc n β + 2 * ‖y‖ := by
  by_cases hw : mask n L y w = 0
  · exact mask_length (w := -w) hL (fun he => h (by rw [pair, hw, he, sub_zero]))
  exact mask_length hL hw

/-- The same constraint holds on the support of the spatial derivative. -/
theorem pair_derivative_length {n : ℕ} {L : ℝ} {y w : Vel}
    (hL : 0 ≤ L) (h : dy (pair n L) y w ≠ 0) : L ≤ 16 * sc n β + 2 * ‖y‖ := by
  by_contra! h₀
  have he : (fun x => pair n L x w) =ᶠ[𝓝 y] 0 := by
    have hc : Continuous (fun x : Vel => 16 * sc n β + 2 * ‖x‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with x hx
    exact not_ne_iff.mp fun hn => not_lt_of_ge (pair_length hL hn) hx
  exact h (by rw [dy, he.fderiv_eq, fderiv_zero]; rfl)

private theorem axial_difference {C : ℝ} {n : ℕ} (hC : 0 < C)
    (h : ∀ y, ‖fderiv ℝ (longitudinal n) y‖ ≤ C * sc n (-β))
    (y v : Vel) :
    |longitudinal n (y + v) - longitudinal n (y + -v)| ≤
      2 * C * sc n (-β) * bracket y := by
  rw [← longitudinal_neg n (y + -v)]
  refine (variation_le (longitudinal_smooth n) h _ _).trans ?_
  rw [show y + v - -(y + -v) = y + y by abel]
  have hh := (norm_add_le y y).trans (add_le_add (norm_le_bracket y) (norm_le_bracket y))
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hC.le (sc_nonneg _ _))).trans_eq (by ring)

private theorem longitudinal_translate (n : ℕ) (y v : Vel) :
    DifferentiableAt ℝ (fun x => longitudinal n (x + v)) y :=
  ((longitudinal_smooth n).differentiable (by simp) _).comp y (by fun_prop)

private theorem slope_difference {C : ℝ} {n : ℕ}
    (h : ∀ y, ‖fderiv ℝ (longitudinal n) y‖ ≤ C * sc n (-β))
    (y v : Vel) :
    ‖fderiv ℝ (fun x => longitudinal n (x + v) - longitudinal n (x + -v)) y‖ ≤
      2 * C * sc n (-β) := by
  let f := fun v : Vel => fun x => longitudinal n (x + v)
  change ‖fderiv ℝ (f v - f (-v)) y‖ ≤ _
  rw [fderiv_sub (longitudinal_translate n y v) (longitudinal_translate n y (-v))]
  simp only [fderiv_comp_add_right]
  exact (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

private theorem lateral_differentiable (n : ℕ) (w y : Vel) :
    DifferentiableAt ℝ (lateral n w) y := by
  have hc : ContDiff ℝ ∞ (lateral n w) :=
    (lateral_smooth n).comp (show ContDiff ℝ ∞ (fun y : Vel => (w,y)) by fun_prop)
  exact hc.differentiable (by simp) y

/-- With no cancellation the paired kernel and derivative are uniformly bounded. -/
theorem pair_crude : ∃ C : ℝ, 0 < C ∧ ∀ n L y w,
    |pair n L y w| ≤ C ∧ ‖dy (pair n L) y w‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := mask_slope
  refine ⟨1+2*C,by positivity,fun n L y w => ⟨?_,?_⟩⟩
  · rw [pair, abs_le]
    obtain ⟨h₁,h₂⟩ := mask_mem n L y w
    obtain ⟨h₃,h₄⟩ := mask_mem n L y (-w)
    constructor <;> linarith
  · let f := fun w : Vel => fun x => mask n L x w
    change ‖fderiv ℝ (f w - f (-w)) y‖ ≤ _
    have hd (u : Vel) : DifferentiableAt ℝ (f u) y :=
      ((mask_sample n L).slice u).differentiable (by simp) y
    rw [fderiv_sub (hd _) (hd _)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (h n L y w) (h n L y (-w))).trans (by linarith))

/-- Both estimates decay inversely with the length scale, with a single loss
of the bracket of position. -/
theorem pair_fine : ∃ C : ℝ, 0 < C ∧ ∀ n L y w,
    |pair n L y w| ≤ C * sc n (-β) * bracket y ∧
    ‖dy (pair n L) y w‖ ≤ C * sc n (-β) * bracket y := by
  obtain ⟨C,hC,h⟩ := longitudinal_slope
  obtain ⟨A,hA,ha⟩ := lateral_slope
  refine ⟨2*C*(1+A),by positivity,fun n L y w => ?_⟩
  have hs := axial_difference hC (h n) y (L • w)
  have hr := slope_difference (h n) y (L • w)
  have hu := sc_pos n (-β)
  have hb := bracket_pos y
  constructor
  · rw [pair_eq, smul_neg, abs_mul, abs_of_nonneg (lateral_mem _ _ _).1]
    refine (mul_le_of_le_one_right (abs_nonneg _) (lateral_mem n w y).2).trans (hs.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by linarith)) hu.le) hb.le
  · have he : (fun x => pair n L x w) = fun x =>
        (longitudinal n (x + L • w) - longitudinal n (x + -(L • w))) * lateral n w x := by
      funext x
      rw [pair_eq, smul_neg]
    rw [dy, he]
    refine (slope_mul ((longitudinal_translate n y (L • w)).sub
      (longitudinal_translate n y (-(L • w)))) (lateral_differentiable n w y)).trans ?_
    rw [abs_of_nonneg (lateral_mem _ _ _).1]
    have h₁ := mul_le_mul hs (ha n w y) (norm_nonneg _) (by positivity)
    have h₂ := hr.trans (le_mul_of_one_le_right (by positivity) (one_le_bracket y))
    exact (add_le_add h₁ ((mul_le_of_le_one_left (norm_nonneg _) (lateral_mem n w y).2).trans
      h₂)).trans_eq (by ring)

end BoltzmannBlowup.Fluid.Pulse
