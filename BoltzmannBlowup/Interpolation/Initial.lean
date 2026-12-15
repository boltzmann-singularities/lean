module

public import BoltzmannBlowup.Interpolation.Local
public import BoltzmannBlowup.Regularity.SharpData
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Initial derivative bounds for Schwartz data

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`). We interpolate the
zeroth-order Gaussian bound and the Schwartz bounds of orders zero and
`2n` on unit balls. The resulting `initial_schwartz_deriv` holds at
any Gaussian rate strictly between zero and one half, including the
paper's one quarter. The same argument on bounded translates gives
`initial_schwartz_diff` by the mixed mean value estimate.
-/

@[expose] public section
noncomputable section

open Metric

namespace BoltzmannBlowup

open Regular

variable {k : Kernel} {d : ℝ} {g : SchwartzMap (Vel × Vel) ℝ}

namespace Interpolation

/-- Schwartz seminorms absorb the reciprocal profile and any fixed
number of velocity powers, uniformly under bounded displacements. -/
theorem polynomial_bound (k : Kernel) (g : SchwartzMap (Vel × Vel) ℝ) (n p : ℕ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w : Phase, w ∈ closedBall z D →
      ‖iteratedFDeriv ℝ n g w‖ * bracket z.2 ^ p ≤ C * profile k z.2 := by
  obtain ⟨S, hS, hs⟩ : ∃ S : ℝ, 0 < S ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ (p+5) * ‖iteratedFDeriv ℝ n g w‖ ≤ S := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p+5,n))
      (k := p+5) (n := n) le_rfl le_rfl g
    exact ⟨_, zero_lt_one.trans_le (le_max_left _ _), fun w => (h w).trans (le_max_right _ _)⟩
  have h₀ := profile_pos k 0
  refine ⟨(2 + D) ^ (p+5) * S / profile k 0, by positivity, fun z w hw => ?_⟩
  have hv := bracket_pos z.2
  have hp := profile_pos k z.2
  have hb : bracket z.2 ≤ (2 + D) * (1 + ‖w‖) := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h := (bracket_shift (v := z.2) ((norm_snd_le (w-z)).trans hw)).2
    rw [Prod.snd_sub, add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((bracket_le_norm w.2).trans (add_le_add_right (norm_snd_le w) _)) (by positivity))
  have hscale : profile k 0 ≤ bracket z.2 ^ 5 * profile k z.2 :=
    profile_scale k (bracket_one z.2) (le_mul_of_one_le_right hv.le (bracket_one 0))
  have hpoly : ‖iteratedFDeriv ℝ n g w‖ * bracket z.2 ^ p * bracket z.2 ^ 5 ≤
      (2 + D) ^ (p+5) * S := by
    rw [mul_assoc, ← pow_add, mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hb (p+5)) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs w) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ h₀]
  refine (mul_le_mul_of_nonneg_left hscale (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpoly hp.le

/-- Translate the initial envelope with an arbitrarily small loss
from rate one. The squared Gaussian is convenient for interpolation. -/
theorem gaussian_bound (hg : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v)
    {D c : ℝ} (hD : 0 ≤ D) (hc₀ : 0 < c) (hc₁ : c < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w : Phase, w ∈ closedBall z D →
      ‖g w‖ ≤ C * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2) ^ 2) := by
  let b := (1 + 2*c)/2
  have hlo : 1/4 ≤ b := by unfold b; linarith only [hc₀]
  have hhi : b < 1 := by unfold b; linarith only [hc₁]
  obtain ⟨A, hA, ha⟩ := sharp_shift k 0 0 hD hlo hhi le_rfl
  refine ⟨(|d| + 1) * A, by positivity, fun z w hw => ?_⟩
  have h := ha z (w-z) (by rwa [mem_closedBall, dist_eq_norm] at hw)
  rw [add_sub_cancel] at h
  simp only [sharpWeight, tailOrder, pow_zero, mul_one, neg_one_mul] at h
  have he : Real.exp (-b * ‖Y z‖ ^ 2) ≤ Real.exp (-c * ‖Y z‖ ^ 2) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, Real.exp_le_exp]
    have hb : 2*c ≤ b := by unfold b; linarith only [hc₁]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Y z‖)]
  have hw' : 0 < profile k w.2 * Real.exp (-‖Y w‖ ^ 2) :=
    mul_pos (profile_pos ..) (Real.exp_pos _)
  have hg' : g w ≤ d * (profile k w.2 * Real.exp (-‖Y w‖ ^ 2)) := by
    simpa only [envelope, focusY, sub_zero, one_smul, Y] using (hg w.1 w.2).2
  rw [Real.norm_eq_abs, abs_of_nonneg (hg w.1 w.2).1, mul_assoc (|d|+1)]
  exact hg'.trans (mul_le_mul
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (profile_pos ..).le) hA.le)) hw'.le (by positivity))

end Interpolation

/-- The derivative estimate of §2.9 remains valid when the weight is
evaluated a bounded distance away from the point of differentiation. -/
theorem initial_schwartz_deriv_ball
    (hg : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v)
    (n m : ℕ) (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1/2) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : Phase, w ∈ closedBall z D →
      ‖iteratedFDeriv ℝ n g w‖ * (bracket z.2 ^ 2)^m ≤
        C * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2)) := by
  have hd : 0 ≤ 1 + D := by positivity
  obtain ⟨K, hK, hk⟩ := Interpolation.unit_ball (g := g) (g.smooth ⊤) n
  obtain ⟨A, hA, ha⟩ := Interpolation.gaussian_bound hg hd hc₀ hc₁
  obtain ⟨B, hB, hb⟩ := Interpolation.polynomial_bound k g 0 (2*m*2) hd
  obtain ⟨L, hL, hl⟩ := Interpolation.polynomial_bound k g (n+n) (2*m*2) hd
  refine ⟨Real.sqrt (K * A * (B + L)), Real.sqrt_nonneg _, fun z w hw => ?_⟩
  have hsub : closedBall w 1 ⊆ closedBall z (1 + D) :=
    closedBall_subset_closedBall' (add_le_add_right (mem_closedBall.mp hw) 1)
  have hp := profile_pos k z.2
  let V := (bracket z.2 ^ 2)^m
  have hV : 0 < V := pow_pos (pow_pos (bracket_pos _) _) _
  have hpow : V ^ 2 = bracket z.2 ^ (2*m*2) := by rw [pow_mul, pow_mul]
  have h := hk w (A * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2) ^ 2))
    ((B+L) * profile k z.2 / V ^ 2) (by positivity) (by positivity)
    (fun y hy => ha z y (hsub hy)) (by
      intro y hy
      have h := hb z y (hsub hy)
      rw [norm_iteratedFDeriv_zero] at h
      rw [le_div_iff₀ (by positivity), hpow]
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) hp.le)) (by
      intro y hy
      rw [le_div_iff₀ (by positivity), hpow]
      exact (hl z y (hsub hy)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hp.le))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg V)).trans_eq ?_
  rw [mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity)]
  ring

/-- Initial derivative bound in Remark 3 (`rem:schwartz`), §2.9.
The order `n` and the velocity weight `m` are independent. -/
theorem initial_schwartz_deriv (hg : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v)
    (n m : ℕ) (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖iteratedFDeriv ℝ n g z‖ * (bracket z.2 ^ 2)^m ≤
      C * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := initial_schwartz_deriv_ball hg n m c hc₀ hc₁ (D := 0) le_rfl
  exact ⟨C, hC, fun z => h z z (mem_closedBall_self le_rfl)⟩

/-- The mixed finite differences used for the signed iteration of
§2.9 have the same velocity and Gaussian bounds as the derivatives,
with the product of the lengths of the increments. -/
theorem initial_schwartz_diff (hg : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v)
    (n m : ℕ) (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Phase, l.length = n → Small l → ∀ z : Phase,
      |diff g l z| * (bracket z.2 ^ 2)^m ≤
        C * (l.map norm).prod * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := initial_schwartz_deriv_ball hg n m c hc₀ hc₁ (Nat.cast_nonneg n)
  refine ⟨C, hC, fun l hl hs z => ?_⟩
  have hv : 0 < (bracket z.2 ^ 2)^m := pow_pos (pow_pos (bracket_pos _) _) _
  have hb (w : Phase) (hw : w ∈ closedBall z (l.length : ℝ)) :
      ‖iteratedFDeriv ℝ (0 + l.length) g w‖ ≤
        C * (profile k z.2 * Real.exp (-c * ‖Y z‖ ^ 2)) / (bracket z.2 ^ 2)^m := by
    rw [zero_add, hl, le_div_iff₀ hv]
    rw [hl] at hw
    exact h z w hw
  have hm := mixed_mvt (F := g) (g.smooth ⊤) l hs z 0 hb
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hv] at hm
  exact hm.trans_eq (by ring)

end BoltzmannBlowup
