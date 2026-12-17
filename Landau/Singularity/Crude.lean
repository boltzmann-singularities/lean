module

public import Landau.Construction.Profile
public import Landau.Kernel.Sizes
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial derivatives from the two bounds on the equation

The estimate `eq:crude` of §4.3 is proved for any number of Z factors
and any nonzero number of spatial derivatives. We first undo the
time scaling on the differentiating word. For the physical width term
we use the second bound in `eq:rhs`. For the inverse time term, the
worst power except for one inverse time is evaluated at the final
time, so a single logarithmic primitive works at every order.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Singularity

/-- A scalar derivative bound by the derivative of a comparison function
controls increments. Only one-sided derivatives are needed at the endpoints. -/
theorem compare_increment {a b : ℝ} (hab : a ≤ b) {f f' F F' : ℝ → ℝ}
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (f' r) (Icc a b) r)
    (hF : ∀ r ∈ Icc a b, HasDerivWithinAt F (F' r) (Icc a b) r)
    (hb : ∀ r ∈ Icc a b, |f' r| ≤ F' r) :
    |f b - f a| ≤ F b - F a := by
  exact abs_sub_le_of_deriv_bound (convex_Icc _ _) hf hF hb
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Bound for a sum raised to a natural power, with the constant
chosen at the highest order n. -/
theorem pow_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {j n : ℕ} (hj : j ≤ n) :
    (x + y) ^ j ≤ 2 ^ n * (x ^ j + y ^ j) := by
  have h : (x + y) ^ j ≤ (2 * max x y) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith [le_max_left x y, le_max_right x y]) _
  rw [mul_pow] at h
  refine h.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) ?_ (by positivity)
    (by positivity))
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (pow_nonneg hx _)
  · rw [max_eq_left hyx]
    exact le_add_of_nonneg_right (pow_nonneg hy _)

/-- Removing the scaled W directions from a weighted word. -/
theorem unscale_bound {n : ℕ} (I : Word n) {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    {F : Phase → ℝ} {q : Phase}
    (h : |mixed I s F q| ≤ A * weight (wCount I) s q.1 q.2) :
    |mixed I 1 F q| ≤ 2 ^ n * A * P q.1 q.2 *
      (D (bracket q.2) ^ wCount I + (s ^ wCount I)⁻¹) := by
  have hd := D_pos (bracket_pos q.2)
  have hp := P_pos q.1 q.2
  have hl : lam s q.1 q.2 ≤ s * (D (bracket q.2) + s⁻¹) := by
    have hz : zeta q.1 q.2 ≤ D (bracket q.2) :=
      div_le_self hd.le (one_le_bracket _)
    rw [lam, mul_add, mul_inv_cancel₀ hs.ne', add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hz hs.le) _
  have hu := pow_le_pow_left₀ (zero_le_one.trans (one_le_lam hs.le q.1 q.2)) hl
    (wCount I)
  rw [mul_pow] at hu
  have hk := pow_add_bound hd.le (inv_nonneg.mpr hs.le) (Bernstein.wCount_le I)
  rw [inv_pow] at hk
  rw [Bernstein.mixed_eq_pow I s, abs_mul, abs_of_pos (pow_pos hs _), weight] at h
  refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hs _)
  calc
    _ ≤ A * (P q.1 q.2 * (s ^ wCount I * (2 ^ n *
        (D (bracket q.2) ^ wCount I + (s ^ wCount I)⁻¹)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_left hk (pow_pos hs _).le)) hp.le) hA
    _ = _ := by ring

/-- The constants used after undoing the W scaling. -/
def crudeConst (C : ℕ → ℝ) (n : ℕ) : ℝ := 3 * 2 ^ n * C n

private def growth (d k r : ℝ) : ℝ := d * rateTime r + k * (-log (1 - r))

private theorem growth_deriv (d k : ℝ) {r : ℝ} (hr : r < 1) :
    HasDerivAt (growth d k)
      (d * (1 + (1 - r) ^ (-(1 / 2 : ℝ))) + k * (1 - r)⁻¹) r := by
  have h := sub_pos.mpr hr
  have hs := (hasDerivAt_id' r).const_sub 1
  refine (((rateTime_deriv hr).const_mul d).add ((hs.log h.ne').neg.const_mul k)).congr_deriv ?_
  ring

private theorem growth_bound {d k t : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (ht : t ∈ Ico (0 : ℝ) 1) :
    growth d k t - growth d k 0 ≤ 3 * (d + k * Lambda (1 - t)) := by
  have h := sub_pos.mpr ht.2
  have hlt := rateTime_le ht.2.le
  have hL : -log (1 - t) ≤ Lambda (1 - t) := by
    rw [Lambda, log_div (exp_pos 1).ne' h.ne', log_exp]
    linarith
  have he : growth d k 0 = 0 := by simp [growth]
  rw [he, sub_zero, growth]
  have hlog := zero_le_one.trans (Kernel.one_le_Lambda ⟨h, sub_le_self _ ht.1⟩)
  linarith [mul_le_mul_of_nonneg_left hlt hd, mul_le_mul_of_nonneg_left hL hk,
    mul_nonneg hk hlog]

private theorem inverse_rate_bound {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < 1)
    {j : ℕ} (hj : 1 ≤ j) :
    ((1 - r) ^ j)⁻¹ * Lambda (1 - r) ^ (1 / 4 : ℝ) ≤
      (((1 - t) ^ (j - 1))⁻¹ * Lambda (1 - t)) * (1 - r)⁻¹ := by
  have hs := sub_pos.mpr ht
  have hσ := sub_pos.mpr (hrt.trans_lt ht)
  have hsσ : 1 - t ≤ 1 - r := by linarith
  have hL := Kernel.one_le_Lambda ⟨hσ, sub_le_self _ hr⟩
  have h₁ : Lambda (1 - r) ^ (1 / 4 : ℝ) ≤ Lambda (1 - t) := by
    refine (rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans ?_
    rw [rpow_one]
    exact log_le_log (by positivity) (div_le_div_of_nonneg_left (exp_pos 1).le hs hsσ)
  have h₂ : ((1 - r) ^ (j - 1))⁻¹ ≤ ((1 - t) ^ (j - 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le hsσ _)
  have h₃ := mul_le_mul h₂ h₁ (rpow_nonneg (zero_le_one.trans hL) _) (by positivity)
  rw [show (1 - r) ^ j = (1 - r) ^ (j - 1) * (1 - r) by
    rw [← pow_succ, Nat.sub_add_cancel hj], mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h₃ (by positivity)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- The two time singularities in the unscaled form of `eq:rhs`, with
the nonsingular factors evaluated at the latest time. -/
theorem crude_rhs (hg : Controlled ε C g) (I : Word n) (hI : 1 ≤ wCount I)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc 0 t) (q : Phase) :
    |mixed I 1 (movingRhs ε (1 - r) (g r)) q| ≤
      (2 ^ n * C n * ε * P q.1 q.2) *
      ((bracket q.2 ^ (-(1 / 2 : ℝ)) * D (bracket q.2) ^ wCount I) *
        (1 + (1 - r) ^ (-(1 / 2 : ℝ))) +
      (((1 - t) ^ (wCount I - 1))⁻¹ * Lambda (1 - t)) * (1 - r)⁻¹) := by
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hs := sub_pos.mpr hr'.2
  have hε := hg.pos
  have hC := zero_lt_one.trans_le (hg.one_le n)
  have hP := P_pos q.1 q.2
  have hb := bracket_pos q.2
  have hd := D_pos hb
  have hL := zero_lt_one.trans_le (Kernel.one_le_Lambda ⟨hs, sub_le_self _ hr.1⟩)
  have hR : 0 ≤ Rate (1 - r) q.2 := by
    unfold Rate
    positivity
  have hu := hg.rhs I r hr' q
  rw [mul_right_comm _ (weight _ _ _ _) _] at hu
  refine (unscale_bound I hs (mul_nonneg (mul_pos hC hε).le hR) hu).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left
    (show Rate (1 - r) q.2 ≤ _ from min_le_right _ _) (pow_pos hd (wCount I)).le
  have h₂ := (mul_le_mul_of_nonneg_left
    (show Rate (1 - r) q.2 ≤ _ from min_le_left _ _)
    (inv_nonneg.mpr (pow_pos hs (wCount I)).le)).trans
      (inverse_rate_bound hr.1 hr.2 ht.2 hI)
  convert mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ 2 ^ n * C n * ε * P q.1 q.2 by positivity) using 1 <;> ring

/-- Crude spatial estimate `eq:crude` for each fixed mixed derivative.
The number of derivatives in the y directions is `wCount I`. -/
theorem crude (hg : Controlled ε C g) (I : Word n) (hI : 1 ≤ wCount I)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q - mixed I 1 initial q| ≤ crudeConst C n * ε * P q.1 q.2 *
      (bracket q.2 ^ (-(1 / 2 : ℝ)) * D (bracket q.2) ^ wCount I +
        ((1 - t) ^ (wCount I - 1))⁻¹ * Lambda (1 - t) ^ 2) := by
  let d := bracket q.2 ^ (-(1 / 2 : ℝ)) * D (bracket q.2) ^ wCount I
  let k := ((1 - t) ^ (wCount I - 1))⁻¹ * Lambda (1 - t)
  let A := 2 ^ n * C n * ε * P q.1 q.2
  have hs := sub_pos.mpr ht.2
  have hd : 0 ≤ d :=
    mul_nonneg (rpow_nonneg (bracket_pos _).le _) (pow_pos (D_pos (bracket_pos _)) _).le
  have hk : 0 ≤ k := mul_nonneg (by positivity)
    (zero_le_one.trans (Kernel.one_le_Lambda ⟨hs, sub_le_self _ ht.1⟩))
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (zero_le_one.trans (hg.one_le n))) hg.pos.le) (P_pos _ _).le
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have h := compare_increment ht.1 (f := fun r => mixed I 1 (g r) q)
    (f' := fun r => mixed I 1 (movingRhs ε (1 - r) (g r)) q) (F := fun r => A * growth d k r)
    (F' := fun r => A * (d * (1 + (1 - r) ^ (-(1 / 2 : ℝ))) + k * (1 - r)⁻¹))
    (fun r hr => (hg.dt I 1 r (hsub hr) q).mono hsub)
    (fun r hr => ((growth_deriv d k (hsub hr).2).const_mul A).hasDerivWithinAt)
    (fun _ hr => crude_rhs hg I hI ht hr q)
  rw [hg.initial_eq, ← mul_sub] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (growth_bound hd hk ht) hA).trans_eq ?_)
  dsimp only [A, d, k, crudeConst]
  ring

end Landau.Singularity
