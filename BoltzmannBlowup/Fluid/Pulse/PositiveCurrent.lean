module

public import BoltzmannBlowup.Fluid.Pulse.Pair
public import BoltzmannBlowup.Fluid.Pulse.Decay
public import BoltzmannBlowup.Fluid.Pulse.SingleMoments

/-!
# The positive current in the space X

For `eq:free`, interpolate the two bounds of the paired integrand
at exponent 49/100. Angular integration supplies two additional powers
of spatial decay. The resulting bound is square integrable in space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- Interpolation of a uniform and a linear estimate. -/
theorem interpolate {x C R a : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (h : x ≤ C) (h' : x ≤ C * R) :
    x ≤ C * R^a := by
  rcases le_total 1 R with hR | hR
  · exact h.trans (le_mul_of_one_le_right hC (Real.one_le_rpow hR ha))
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge_of_imp hr hR ha' (fun _ h₁ => absurd h₁ one_ne_zero)

/-- Total width, including both the intrinsic length and the flight length. -/
def width (n : ℕ) (L : ℝ) := sc n β + L

/-- Widths are positive for incoming times. -/
theorem width_pos (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 < width n L :=
  add_pos_of_pos_of_nonneg (sc_pos _ _) hL

private theorem pair_interpolate {n : ℕ} {L C A x : ℝ} {y : Vel}
    (hL : 0 ≤ L) (hC : 0 < C) (hA : 0 < A) (hx : 0 ≤ x)
    (h : x ≠ 0 → L ≤ 16 * sc n β + 2 * ‖y‖)
    (hu : x ≤ C) (hf : x ≤ A * sc n (-β) * bracket y) :
    x ≤ (2*C + 17*A) * width n L ^ (-(49:ℝ)/100) * bracket y ^ ((49:ℝ)/100) := by
  have hw := width_pos n hL
  have hb := bracket_pos y
  have hf' : x * sc n β ≤ A * bracket y := by
    refine (mul_le_mul_of_nonneg_right hf (sc_nonneg _ _)).trans_eq ?_
    rw [mul_right_comm _ (bracket y), mul_assoc A, sc_mul, neg_add_cancel, sc_zero, mul_one]
  rw [neg_div, Real.rpow_neg hw.le, mul_assoc, mul_comm ( _ ^ _ : ℝ)⁻¹, ← div_eq_mul_inv,
    ← Real.div_rpow hb.le hw.le]
  refine interpolate (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by linarith only [hu,hC,hA]) ?_
  rw [← mul_div_assoc, le_div_iff₀ hw]
  by_cases hx' : x = 0
  · rw [hx',zero_mul]; positivity
  have h' := mul_le_mul_of_nonneg_left (h hx') hx
  have he := mul_le_mul hu (norm_le_bracket y) (norm_nonneg _) hC.le
  unfold width
  linarith only [h',he,hf']

/-- Intermediate pointwise bound for the odd kernel and its derivative. -/
theorem pair_decay : ∃ C : ℝ, 0 < C ∧ ∀ n L, 0 ≤ L → ∀ y w,
    |pair n L y w| ≤ C * width n L ^ (-(49:ℝ)/100) * bracket y ^ ((49:ℝ)/100) ∧
    ‖dy (pair n L) y w‖ ≤ C * width n L ^ (-(49:ℝ)/100) * bracket y ^ ((49:ℝ)/100) := by
  obtain ⟨C,hC,hc⟩ := pair_crude
  obtain ⟨A,hA,ha⟩ := pair_fine
  refine ⟨2*C+17*A,by positivity,fun n L hL y w => ⟨?_,?_⟩⟩
  · exact pair_interpolate hL hC hA (abs_nonneg _) (fun hn =>
      pair_length hL (abs_ne_zero.mp hn)) (hc n L y w).1 (ha n L y w).1
  · exact pair_interpolate hL hC hA (norm_nonneg _) (fun hn =>
      pair_derivative_length hL (norm_ne_zero_iff.mp hn)) (hc n L y w).2 (ha n L y w).2

private theorem pair_angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → Vel → E} {C L : ℝ} {n : ℕ} {y : Vel}
    (hC : 0 < C) (hL : 0 ≤ L)
    (h : ∀ w, ‖f y w‖ ≤ (C * width n L ^ (-(49:ℝ)/100) * bracket y ^ ((49:ℝ)/100)) * ‖w‖)
    (hs : ∀ w, f y w ≠ 0 → cone n y w) :
    ‖average f y‖ ≤
      (C * 16384 * Real.pi * sc n (2*γ) * width n L ^ (-(49:ℝ)/100)) * spatialDecay y := by
  have hw := width_pos n hL
  have hb := bracket_pos y
  have hu (w : Vel) : ‖f y w‖ ≤
      (C * width n L ^ (-(49:ℝ)/100) * bracket y ^ ((49:ℝ)/100)) * 4 := by
    by_cases hf : f y w = 0
    · rw [hf,norm_zero]; positivity
    exact (h w).trans (mul_le_mul_of_nonneg_left (hs w hf).2.1 (by positivity))
  refine (average_angular y hu hs).trans_eq ?_
  rw [spatialDecay, show -(151:ℝ)/100 = 49/100 + (-2) by norm_num, Real.rpow_add hb, sc_pow]
  push_cast
  rw [mul_comm γ (2:ℝ)]
  ring

/-- X estimate for the paired moment before restoring the amplitude. -/
theorem pair_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ n L, 0 ≤ L →
    MemX (average (weighted (pair n L))) ∧
    xNorm (average (weighted (pair n L))) ≤ C * sc n (2*γ) * width n L ^ (-(49:ℝ)/100) := by
  obtain ⟨C,hC,h⟩ := pair_decay
  have h₀ := spatialCost_nonneg
  refine ⟨C * 16384 * Real.pi * spatialCost,by positivity,fun n L hL => ?_⟩
  have hw := width_pos n hL
  have hr := sc_pos n (2*γ)
  have hf := pair_sample n L
  have hc (w y : Vel) (h : weighted (pair n L) y w ≠ 0) : cone n y w :=
    pair_cone (fun he => h (by rw [weighted,he,zero_smul]))
  have he : C * 16384 * Real.pi * spatialCost * sc n (2*γ) * width n L ^ (-(49:ℝ)/100) =
      (C * 16384 * Real.pi * sc n (2*γ) * width n L ^ (-(49:ℝ)/100)) * spatialCost := by ring
  rw [he]
  refine xNorm_decay (by positivity) hf.weighted_sample.average_smooth fun y => ?_
  rw [hf.weighted_sample.average_derivative]
  constructor
  · refine pair_angular hC hL (fun w => ?_) (fun w => hc w y)
    rw [weighted_norm]
    exact mul_le_mul_of_nonneg_right (h n L hL y w).1 (norm_nonneg _)
  · refine pair_angular hC hL (fun w => ?_) (fun w => cone_derivative (hc w))
    exact (hf.weighted_derivative y w).trans
      (mul_le_mul_of_nonneg_right (h n L hL y w).2 (norm_nonneg _))

/-- The full positive current including the velocity and density factors. -/
theorem positive_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ d n L, 0 ≤ L →
    MemX (positiveCurrent d n L) ∧
    xNorm (positiveCurrent d n L) ≤ C * sc n (κ-d+2*γ) * width n L ^ (-(49:ℝ)/100) := by
  obtain ⟨C,hC,h⟩ := pair_norm
  refine ⟨C/2,by positivity,fun d n L hL => ?_⟩
  obtain ⟨hm,hu⟩ := h n L hL
  rw [positiveCurrent,pair_average]
  refine ⟨(hm.smul _).smul _,?_⟩
  rw [xNorm_smul _ (hm.smul _),xNorm_smul _ hm,abs_of_pos (sc_pos _ _),
    abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ (1:ℝ)/2)) (sc_nonneg n (κ-d))).trans_eq ?_
  rw [← sc_mul]
  ring

end BoltzmannBlowup.Fluid.Pulse
