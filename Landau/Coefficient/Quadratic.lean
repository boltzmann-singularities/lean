module

public import Landau.Coefficient.Differentiated

/-!
# The weighted Cauchy–Schwarz estimate under N₁ alone

This proves both the uncut and cutoff versions of `eq:CS`, for every
unit vector e and without a higher weighted norm hypothesis. We keep
one λ on the left, so the remaining exponent j(d) on the right is an
ordinary natural power. `Coefficient.cs_first` gives the intermediate
inequality with the signed-input quotient integral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real ContDiff

namespace Landau
namespace Coefficient

variable {s N A : ℝ} {h χ : Phase → ℝ}

/-- Put the scalar potential on the right scale for either Z or W. -/
theorem sqrt_potential_le (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase) (k : ℕ) :
    √(potential s q.1 q.2) * lam s q.1 q.2 ≤
      √(2 * kernelConstant) * √(Lambda s) * lam s q.1 q.2 ^ k := by
  have hk := kernelConstant_pos
  have hΛ := zero_le_one.trans (Kernel.one_le_Lambda hs)
  have hp := one_le_lam hs.1.le q.1 q.2
  have h₀ : potential s q.1 q.2 * lam s q.1 q.2 ^ 2 ≤ kernelConstant * Lambda s := by
    simpa only [Diffusion.partner, pow_zero, one_pow, mul_one, potential] using
      Diffusion.partner_estimate hs q (by decide : (0 : ℕ) ≤ 1)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (potential_nonneg _ _ _), mul_pow, Real.sq_sqrt hΛ,
    Real.sq_sqrt (show 0 ≤ 2 * kernelConstant by positivity)]
  linarith only [h₀, mul_nonneg hk.le hΛ]

private theorem combine {d Q I L₀ G : ℝ} (hd : 0 ≤ d) (hd' : d ≤ A) (hN : 0 ≤ N)
    (hG : 0 ≤ G) (hi : I * L₀ ≤ G) (hq : Q * L₀ ≤ N * G) :
    (2 * d * √N * I + Q) * L₀ ≤ (1 + 2 * A) * (1 + N) * G := by
  have hs : √N ≤ 1 + N := by nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
  rw [add_mul, mul_assoc (2 * d * √N)]
  calc
    _ ≤ 2 * d * √N * G + N * G :=
      add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) hq
    _ = (2 * d * √N + N) * G := by ring
    _ ≤ _ := by
      have he := mul_le_mul hd' hs (Real.sqrt_nonneg N) (hd.trans hd')
      exact mul_le_mul_of_nonneg_right (by linarith only [he]) hG

/-- Second line of `eq:CS` with a local bound on the derivative of the
cutoff. This form is applicable even if χ(q) = 0. -/
theorem cs_second (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound 1 s N h)
    (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p) (hχ : ContDiff ℝ 1 χ)
    (q : Phase) (hc : |χ q| ≤ 1) (d : Direction) (hd : |mixed ![d] s χ q| ≤ A)
    (ξ e : Vel) (he : ‖e‖ = 1) :
    |form (matrixMixed ![d] s (cutMatrix χ s h) q) ξ e| * lam s q.1 q.2 ≤
      √(2 * kernelConstant) * (1 + 2 * A) * (1 + N) * √(form (cutMatrix χ s h q) ξ ξ) *
        √(Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
  have hm := hh.continuous.measurable
  have fm := (Bernstein.mixed_smooth ![d] s hh).continuous.measurable
  have hi := sqrt_potential_le hs q (wCount ![d])
  have hq := sqrt_quotient_le hs hN.nonneg (Bernstein.wCount_le ![d]) hm fm hp
    (hN le_rfl ![d]) q
  have hb := combine (abs_nonneg _) hd hN.nonneg (by positivity) hi (hq.trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right (cs_first hs hh hN hp hχ q hc d ξ e he) hl).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)

end Coefficient

open Coefficient

/-- Estimate `eq:CS` for χ = 1 with the first-order norm only. -/
theorem coefficient_cs {s N : ℝ} {h : Phase → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h) (hN : NormBound 1 s N h)
    (hp : ∀ p : Phase, P p.1 p.2 / 2 ≤ h p) (q : Phase) (d : Direction)
    (ξ e : Vel) (he : ‖e‖ = 1) :
    |form (matrixMixed ![d] s (diffusion s h) q) ξ e| * lam s q.1 q.2 ≤
      √(2 * kernelConstant) * N * √(form (diffusion s h q) ξ ξ) *
        √(Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  have hm := hh.continuous.measurable
  have fm := (Bernstein.mixed_smooth ![d] s hh).continuous.measurable
  have hpos : ∀ p, 0 < h p := fun p => (half_pos (P_pos _ _)).trans_le (hp p)
  have hi := hN.hasPotential hs.1 hm q
  have fi := hasPotential_mixed hs hh hN le_rfl ![d] q
  have hk := Bernstein.wCount_le ![d]
  have hq := quotient_integrable hs.1 hk hm fm hp (hN le_rfl ![d]) q
  have hb := sqrt_quotient_le hs hN.nonneg hk hm fm hp (hN le_rfl ![d]) q
  rw [matrixMixed_diffusion hs hh hN]
  refine (mul_le_mul_of_nonneg_right (form_cs hm fm hi fi hpos hq ξ e he)
    (zero_le_one.trans (one_le_lam hs.1.le q.1 q.2))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- A numerical constant for the cutoff form of `eq:CS` valid at every
positive approximation index and for every unit right vector. -/
theorem cut_coefficient_cs_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 0 < m → ∀ {s N : ℝ} {h : Phase → ℝ},
      s ∈ Ioc (0 : ℝ) 1 → ContDiff ℝ ∞ h → NormBound 1 s N h →
      (∀ p : Phase, P p.1 p.2 / 2 ≤ h p) →
      ∀ (q : Phase) (d : Direction) (ξ e : Vel), ‖e‖ = 1 →
      |form (matrixMixed ![d] s (cutMatrix (cutoff m) s h) q) ξ e| * lam s q.1 q.2 ≤
        C * (1 + N) * √(form (cutMatrix (cutoff m) s h q) ξ ξ) *
          √(Lambda s) * lam s q.1 q.2 ^ wCount ![d] := by
  obtain ⟨A, hA, ha⟩ := cutoff_mixed_bound 1
  have ha' := zero_lt_one.trans_le hA
  have hc := kernelConstant_pos
  refine ⟨√(2 * kernelConstant) * (1 + 2 * A), by positivity, ?_⟩
  intro m hm s N h hs hh hN hp q d ξ e he
  have hd := (ha m hm le_rfl ![d] s ⟨hs.1.le, hs.2⟩ q).1
  have hb : |cutoff m q| ≤ 1 := (abs_of_nonneg (cutoff_mem _ _).1).trans_le (cutoff_mem _ _).2
  exact cs_second hs hh hN hp ((cutoff_smooth m).of_le (by simp)) q hb d hd ξ e he

end Landau
