module

public import Landau.Singularity.FineRhs

/-!
# The improved second spatial derivative estimate

Section 4.4, `eq:fine`. The change of regime occurs at remaining time
1/D. The early interval uses the unscaled bound `crude`. On the late
interval, we compare to an explicit primitive of `fineRate`, so no
uniform integrability at the terminal time is required.
-/

@[expose] public section
noncomputable section

open Real Set

namespace Landau.Singularity

open Bernstein

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- The two velocity-dependent terms in the bracket of (4.4). -/
def fineSpatialCost (r : ℝ) : ℝ := r ^ (-(1 / 2 : ℝ)) * D r ^ 2 + D r * L r ^ 2

/-- The complete growth factor in `eq:fine`. -/
def fineWeight (s : ℝ) (v : Vel) : ℝ := fineSpatialCost (bracket v) + Lambda s ^ 4

/-- Nonnegativity of the improved growth factor. -/
theorem fineWeight_nonneg (s : ℝ) (v : Vel) : 0 ≤ fineWeight s v := by
  have hr := bracket_pos v
  have hd := D_pos hr
  unfold fineWeight fineSpatialCost
  positivity

/-- Time where the remaining free flight has exactly length 1/D. -/
def splitTime (v : Vel) : ℝ := 1 - (D (bracket v))⁻¹

/-- The splitting time precedes the focus. -/
theorem splitTime_mem (v : Vel) : splitTime v ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_D (one_le_bracket v))),
    sub_lt_self _ (inv_pos.mpr (D_pos (bracket_pos v)))⟩

/-- Logarithmic comparison at the splitting time. -/
theorem log_D_le {r : ℝ} (hr : 0 < r) : log (D r) ≤ 2 * L r := by
  have hl := L_pos hr.le
  have h₁ : log r ≤ L r := log_le_log hr (le_add_of_nonneg_left (exp_pos 1).le)
  have h₂ := log_le_sub_one_of_pos hl
  rw [D, log_mul hr.ne' (by positivity), log_rpow hl]
  linarith

/-- In the early interval both inverse time and its logarithm can be
bounded in terms of velocity. -/
theorem early_rates (v : Vel) {t : ℝ} (he : t ≤ splitTime v) :
    (1 - t)⁻¹ ≤ D (bracket v) ∧ Lambda (1 - t) ≤ 3 * L (bracket v) := by
  have hr := bracket_pos v
  have hd := D_pos hr
  have hs : (D (bracket v))⁻¹ ≤ 1 - t := by unfold splitTime at he; linarith
  have h₁ := inv_anti₀ (inv_pos.mpr hd) hs
  rw [inv_inv] at h₁
  refine ⟨h₁, ?_⟩
  have ht := (inv_pos.mpr hd).trans_le hs
  rw [Lambda, log_div (exp_pos 1).ne' ht.ne', log_exp]
  have h₂ := log_le_log (inv_pos.mpr hd) hs
  rw [log_inv] at h₂
  linarith [log_D_le hr, one_le_L hr.le]

private theorem early_weight (v : Vel) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (he : t ≤ splitTime v) (s : ℝ) :
    bracket v ^ (-(1 / 2 : ℝ)) * D (bracket v) ^ 2 +
      (1 - t)⁻¹ * Lambda (1 - t) ^ 2 ≤ 9 * fineWeight s v := by
  have hr := bracket_pos v
  have hd := D_pos hr
  obtain ⟨hi, hl⟩ := early_rates v he
  have h := mul_le_mul hi
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_lambda_time ht)) hl 2) (sq_nonneg _) hd.le
  have h₀ : 0 ≤ bracket v ^ (-(1 / 2 : ℝ)) * D (bracket v) ^ 2 := by positivity
  unfold fineWeight fineSpatialCost
  linarith only [h, h₀, show 0 ≤ Lambda s ^ 4 by positivity]

private theorem early (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (he : t ≤ splitTime q.2) (s : ℝ) :
    |mixed I 1 (g t) q - mixed I 1 initial q| ≤
      9 * crudeConst C n * ε * P q.1 q.2 * fineWeight s q.2 := by
  have hc : 0 ≤ crudeConst C n := mul_nonneg (by positivity) (hg.const_pos n).le
  have h := crude hg I (by omega) ht q
  rw [hI, show 2 - 1 = (1 : ℕ) by decide, pow_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (early_weight q.2 ht he s)
    (mul_nonneg (mul_nonneg hc hg.pos.le) (P_pos _ _).le)).trans_eq ?_)
  ring

private def primitive (v : Vel) (t : ℝ) : ℝ :=
  logTime t * D (bracket v) ^ 2 + Lambda (1 - t) ^ 4 / 4

private theorem lambda_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun r => Lambda (1 - r)) (1 - t)⁻¹ t := by
  have hs := sub_pos.mpr ht
  have h := ((hasDerivAt_id' t).const_sub 1).log hs.ne'
  refine ((h.const_sub 1).congr_deriv (by ring : -(-1 / (1 - t)) = (1 - t)⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds ht] with r hr
  rw [Lambda, log_div (exp_pos 1).ne' (sub_pos.mpr hr).ne', log_exp]

private theorem primitive_deriv (v : Vel) {t : ℝ} (ht : t < 1) :
    HasDerivAt (primitive v) (fineRate (1 - t) v) t := by
  refine (((hasDerivAt_logTime ht).mul_const (D (bracket v) ^ 2)).add
    (((lambda_deriv ht).pow 4).div_const 4)).congr_deriv ?_
  unfold fineRate
  norm_num
  ring

private theorem primitive_bound (v : Vel) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    primitive v t - primitive v (splitTime v) ≤ 4 * fineWeight (1 - t) v := by
  have hr := bracket_pos v
  have hd := D_pos hr
  have hL := one_le_L hr.le
  have h₁ : (2 - logTime (splitTime v)) * D (bracket v) ^ 2 =
      D (bracket v) * (2 + log (D (bracket v))) := by
    rw [logTime, splitTime, sub_sub_cancel, log_inv]
    field_simp
    ring
  have h₂ : D (bracket v) * (2 + log (D (bracket v))) ≤
      D (bracket v) * (4 * L (bracket v) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    nlinarith only [log_D_le hr, hL]
  have h₃ := mul_le_mul_of_nonneg_right (logTime_le_two ht) (sq_nonneg (D (bracket v)))
  have h₀ : 0 ≤ bracket v ^ (-(1 / 2 : ℝ)) * D (bracket v) ^ 2 := by positivity
  unfold primitive fineWeight fineSpatialCost
  linarith only [h₁, h₂, h₃, h₀, show 0 ≤ Lambda (1 - t) ^ 4 by positivity,
    show 0 ≤ Lambda (1 - splitTime v) ^ 4 by positivity]

private theorem late (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hl : splitTime q.2 ≤ t) :
    |mixed I 1 (g t) q - mixed I 1 (g (splitTime q.2)) q| ≤
      4 * fineRhsConst C n * ε * P q.1 q.2 * fineWeight (1 - t) q.2 := by
  let a := splitTime q.2
  let A := fineRhsConst C n * ε * P q.1 q.2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (fineRhsConst_nonneg C n) hg.pos.le) (P_pos _ _).le
  have hsub : Icc a t ⊆ Ico (0 : ℝ) 1 :=
    fun _ hr => ⟨(splitTime_mem q.2).1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hq (r : ℝ) (hr : r ∈ Icc a t) : (1 - r) * D (bracket q.2) ≤ 1 := by
    have hd := D_pos (bracket_pos q.2)
    refine (mul_le_mul_of_nonneg_right (show 1 - r ≤ (D (bracket q.2))⁻¹ by
      dsimp only [a, splitTime] at hr; linarith [hr.1]) hd.le).trans_eq (inv_mul_cancel₀ hd.ne')
  have h := compare_increment hl (f := fun r => mixed I 1 (g r) q)
    (f' := fun r => mixed I 1 (movingRhs ε (1 - r) (g r)) q)
    (F := fun r => A * primitive q.2 r) (F' := fun r => A * fineRate (1 - r) q.2)
    (fun r hr => (hg.dt I 1 r (hsub hr) q).mono hsub)
    (fun _ hr => ((primitive_deriv q.2 (hsub hr).2).const_mul A).hasDerivWithinAt)
    (fun r hr => fine_rhs hg I hI (hsub hr) q (hq r hr))
  rw [← mul_sub] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (primitive_bound q.2 ht) hA).trans_eq ?_)
  unfold A
  ring

/-- A quantitative constant in the improved estimate. -/
def fineConst (C : ℕ → ℝ) (n : ℕ) : ℝ := 9 * crudeConst C n + 4 * fineRhsConst C n

/-- Nonnegativity of the improved constant. -/
theorem fineConst_nonneg (hg : Controlled ε C g) (n : ℕ) : 0 ≤ fineConst C n :=
  add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hg.const_pos n).le))
    (mul_nonneg (by norm_num) (fineRhsConst_nonneg C n))

/-- Improved estimate `eq:fine` for the second spatial derivatives of g − P,
including arbitrary mixed Z derivatives. -/
theorem fine (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q - mixed I 1 initial q| ≤
      fineConst C n * ε * P q.1 q.2 * fineWeight (1 - t) q.2 := by
  rcases le_total t (splitTime q.2) with he | hl
  · refine (early hg I hI ht q he (1 - t)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (fineRhsConst_nonneg C n))) hg.pos.le)
      (P_pos _ _).le) (fineWeight_nonneg _ _)
  · refine (abs_sub_le _ (mixed I 1 (g (splitTime q.2)) q) _).trans
      ((add_le_add (late hg I hI ht q hl)
        (early hg I hI (splitTime_mem _) q le_rfl (1 - t))).trans_eq ?_)
    unfold fineConst
    ring

end Landau.Singularity
