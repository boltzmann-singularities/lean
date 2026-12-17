module

public import Landau.Threshold.Weighted

/-!
# Spatial localisation of the focusing datum

Section 1.3 contrasts Gaussian localisation uniform in velocity with
the concentration at x = −v in (1.2) (`eq:data`). This module proves the
exact spatial power threshold, and rules out an almost everywhere
Gaussian bound with arbitrary centre, amplitude and positive rate.
The lower bounds only use values on the focusing ray.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory
namespace Landau.Threshold

variable {ε m b : ℝ}

private theorem bracket_sub_sq_le (y v : Vel) :
    bracket (y - v) ^ 2 ≤ 2 * bracket y ^ 2 * bracket v ^ 2 := by
  rw [bracket_sq, bracket_sq, bracket_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y v) 2
  nlinarith only [h, sq_nonneg (‖y‖ - ‖v‖), sq_nonneg (‖y‖ * ‖v‖)]

/-- The spatial bracket costs at most two powers of the velocity bracket
and a polynomial absorbed by the exponential in the profile. -/
theorem spatial_weight_le (hε : 0 < ε) (hm : m ≤ 2) (x v : Vel) :
    bracket x ^ m * datum ε x v ≤ 4 * exp 1 * ε := by
  have h₁ : bracket x ^ m ≤ 2 * bracket (x + v) ^ 2 * bracket v ^ 2 := by
    refine (rpow_le_rpow_of_exponent_le (one_le_bracket x) hm).trans ?_
    rw [rpow_two]
    simpa only [add_sub_cancel_right] using bracket_sub_sq_le (x + v) v
  have h₂ : bracket v ^ 2 * (ε * B (bracket v)) ≤ ε := by
    simpa only [rpow_two, datum, neg_add_cancel, P_zero_left] using
      weighted_input_le hε (le_refl (2 : ℝ)) (-v) v
  have h₃ : bracket (x + v) ^ 2 * exp (1 - bracket (x + v)) ≤ exp 1 * 2 := by
    simpa only [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] using
      bracket_pow_mul_exp_le 2 (x + v)
  have hb := B_pos (bracket_pos v)
  have hΦ := Phi_pos (D (bracket v) • (x + v))
  calc
    _ ≤ 2 * bracket (x + v) ^ 2 * bracket v ^ 2 * datum ε x v :=
      mul_le_mul_of_nonneg_right h₁ (datum_pos hε _ _).le
    _ = 2 * (bracket (x + v) ^ 2 * exp (1 - bracket (x + v))) *
        (bracket v ^ 2 * (ε * B (bracket v))) * Phi (D (bracket v) • (x + v)) := by
      unfold datum P
      ring
    _ ≤ 2 * (exp 1 * 2) * ε * 1 := by
      gcongr
      exact Phi_le_one _
    _ = _ := by ring

/-- The exact polynomial decay available in position, uniformly in velocity. -/
theorem input_spatial_weight_iff (hε : 0 < ε) (m : ℝ) :
    (∃ A : ℝ, ∀ x v : Vel, bracket x ^ m * datum ε x v ≤ A) ↔ m ≤ 2 := by
  refine ⟨?_, fun hm => ⟨4 * exp 1 * ε, spatial_weight_le hε hm⟩⟩
  rintro ⟨A, hA⟩
  by_contra! hm
  obtain ⟨v, hv⟩ := input_unbounded_on_focusing_ray hε hm A
  exact hv.not_ge (by simpa only [bracket_neg] using hA (-v) v)

private theorem gaussian_four (hb : 0 < b) (x : Vel) :
    bracket x ^ 4 * exp (-b * ‖x‖ ^ 2) ≤ 2 * exp b / b ^ 2 := by
  have h : (b * bracket x ^ 2) ^ 2 ≤ exp (b * bracket x ^ 2) * 2 := by
    have h' := Real.pow_div_factorial_le_exp (b * bracket x ^ 2) (by positivity) 2
    norm_num [Nat.factorial] at h'
    linarith only [h']
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := (b * bracket x ^ 2) ^ 2 * exp (-b * ‖x‖ ^ 2)) (by ring_nf; exact le_rfl) ?_
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [mul_comm _ 2, mul_assoc, ← exp_add, bracket_sq]
  ring_nf

/-- No spatial Gaussian with fixed centre can dominate the values even
on the ray x = −v. The prefactor may be arbitrarily large. -/
theorem exceeds_spatial_gaussian (hε : 0 < ε) (hb : 0 < b) (z : Vel) (A : ℝ) :
    ∃ v : Vel, A * exp (-b * ‖-v - z‖ ^ 2) < datum ε (-v) v := by
  obtain ⟨v, hv⟩ := input_unbounded_on_focusing_ray hε (by norm_num : (2 : ℝ) < 4)
    (max A 0 * (4 * bracket z ^ 4) * (2 * exp b / b ^ 2))
  rw [Real.rpow_ofNat] at hv
  have h : bracket v ^ 4 ≤ 4 * bracket z ^ 4 * bracket (-v - z) ^ 4 := by
    have h' := bracket_sub_sq_le (-v - z) (-z)
    rw [sub_neg_eq_add, sub_add_cancel, bracket_neg, bracket_neg] at h'
    exact (show bracket v ^ 4 = (bracket v ^ 2) ^ 2 by ring).trans_le
      ((pow_le_pow_left₀ (sq_nonneg _) h' 2).trans_eq (by ring))
  refine ⟨v, ?_⟩
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (bracket_pos v).le (4 : ℕ))
  calc
    _ ≤ bracket v ^ 4 * (max A 0 * exp (-b * ‖-v - z‖ ^ 2)) := by gcongr; exact le_max_left _ _
    _ ≤ (4 * bracket z ^ 4 * bracket (-v - z) ^ 4) *
        (max A 0 * exp (-b * ‖-v - z‖ ^ 2)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = max A 0 * (4 * bracket z ^ 4) * (bracket (-v - z) ^ 4 * exp (-b * ‖-v - z‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_four hb _) (by positivity)
    _ < _ := hv

/-- Failure of Gaussian localisation in x uniform in v, even with an
almost everywhere bound and an arbitrary spatial centre. -/
theorem no_spatial_gaussian (hε : 0 < ε) (hb : 0 < b) (z : Vel) :
    ¬ ∃ A : ℝ, ∀ᵐ q : Phase, input ε q ≤ A * exp (-b * ‖q.1 - z‖ ^ 2) := by
  rintro ⟨A, hA⟩
  let G : Phase → ℝ := fun q => A * exp (-b * ‖q.1 - z‖ ^ 2)
  have hf : Continuous (input ε) := (datum_analytic ε).continuous
  have hg : Continuous G := by unfold G; fun_prop
  have he : (fun q => min (input ε q) (G q)) = input ε := by
    apply (Continuous.ae_eq_iff_eq volume (hf.min hg) hf).mp
    filter_upwards [hA] with q hq
    exact min_eq_left hq
  obtain ⟨v, hv⟩ := exceeds_spatial_gaussian hε hb z A
  exact hv.not_ge (min_eq_left_iff.mp (congrFun he (-v, v)))

end Landau.Threshold
