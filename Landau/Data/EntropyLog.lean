module

public import Landau.Data.EntropyPair
public import Landau.Conservation.Moving

/-!
# Logarithmic growth and the entropy test

Section 4.1 of Theorem 1 (`theo:main`). From the lower barrier P/2 we
derive a bound on |log g| linear in both brackets. On fixed spatial
slices the velocity score is bounded componentwise by a multiple of λ.
These estimates justify the local entropy test and yield an integrable
majorant for the derivative of entropy in moving variables.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory

namespace Landau

private theorem L_le_two_mul {r : ℝ} (hr : 1 ≤ r) : L r ≤ 2 * r := by
  have h₀ := zero_le_one.trans hr
  have h₁ := add_one_le_exp r
  have h₂ := add_one_le_exp 1
  have h₃ := mul_le_mul_of_nonneg_left h₁ (exp_pos 1).le
  rw [← exp_add] at h₃
  have h : exp 1 + r ≤ exp (1 + r) := by
    linarith only [h₃, le_mul_of_one_le_left h₀ (by linarith only [h₂] : 1 ≤ exp 1)]
  exact (log_le_log (by positivity) h).trans ((log_exp _).le.trans (by linarith only [hr]))

private theorem log_D_le_two_mul {r : ℝ} (hr : 1 ≤ r) : log (D r) ≤ 2 * r := by
  have h₀ := zero_lt_one.trans_le hr
  have hl := L_pos h₀.le
  rw [D, log_mul h₀.ne' (rpow_pos_of_pos hl _).ne', log_rpow hl]
  linarith only [log_le_self h₀.le, log_le_self hl.le, L_le_two_mul hr, h₀]

private theorem log_B_lower {r : ℝ} (hr : 1 ≤ r) : -4 * r ≤ log (B r) := by
  have h₀ := zero_lt_one.trans_le hr
  have hl := L_pos h₀.le
  rw [B, one_div, log_inv, log_mul (pow_pos h₀ _).ne' (rpow_pos_of_pos hl _).ne',
    log_pow, log_rpow hl]
  push_cast
  linarith only [log_le_self h₀.le, log_le_self hl.le, L_le_two_mul hr, h₀]

private theorem log_Phi_lower (y v : Vel) :
    -20 * bracket v - 10 * bracket y ≤ log (Phi (D (bracket v) • y)) := by
  have hd := D_pos (bracket_pos v)
  have hD := one_le_D (one_le_bracket v)
  have hy := bracket_pos y
  have h : 1 + ‖D (bracket v) • y‖ ^ 2 ≤ (D (bracket v) * bracket y) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow, mul_pow, bracket_sq, mul_add, mul_one]
    exact add_le_add_left (one_le_pow₀ hD) _
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul hd.ne' hy.ne'] at hl
  rw [Phi, one_div, log_inv, log_pow]
  push_cast at hl ⊢
  linarith only [hl, log_D_le_two_mul (one_le_bracket v), log_le_self hy.le]

/-- In moving coordinates the logarithm of the lower barrier grows
at most linearly in the two brackets. -/
theorem log_P_lower (y v : Vel) :
    -25 * (bracket y + bracket v) ≤ log (P y v) := by
  have hB := B_pos (bracket_pos v)
  have hP := Phi_pos (D (bracket v) • y)
  rw [P, log_mul (mul_pos hB hP).ne' (exp_pos _).ne', log_exp, log_mul hB.ne' hP.ne']
  linarith only [log_B_lower (one_le_bracket v), log_Phi_lower y v, bracket_pos y, bracket_pos v]

/-- The elementary polynomial upper bound on λ needed for fixed-position decay. -/
theorem lam_le_quadratic {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (y v : Vel) :
    lam s y v ≤ 4 * bracket v ^ 2 := by
  have hr := bracket_pos v
  have hD := one_le_D (one_le_bracket v)
  have hL := one_le_L hr.le
  have hpow := rpow_le_self_of_one_le hL (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h : D (bracket v) ≤ 2 * bracket v ^ 2 := by
    unfold D
    exact (mul_le_mul_of_nonneg_left (hpow.trans (L_le_two_mul (one_le_bracket v))) hr.le).trans_eq
      (by ring)
  have hz : zeta y v ≤ D (bracket v) := div_le_self (zero_le_one.trans hD) (one_le_bracket _)
  have h₁ := mul_le_of_le_one_left (zeta_pos y v).le hs.2
  unfold lam
  linarith only [h₁, hz, hD, h]

/-- Spatial growth at fixed x is at most linear in the velocity bracket. -/
theorem bracket_shear_le {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (x v : Vel) :
    bracket (x + s • v) + bracket v ≤ (3 + ‖x‖) * bracket v := by
  have hh := norm_add_le x (s • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hh
  have h := mul_le_of_le_one_left (norm_nonneg v) hs.2
  linarith only [hh, h, norm_le_bracket v, one_le_bracket v, bracket_le_one_add_norm (x + s • v),
    le_mul_of_one_le_right (norm_nonneg x) (one_le_bracket v)]

/-- Integrable majorant for the entropy test after factoring out the time rate. -/
def entropyWeight (q : Phase) : ℝ := (bracket q.1 + bracket q.2) * P q.1 q.2

/-- The entropy weight has a finite integral on the whole phase space. -/
theorem integrable_entropyWeight : Integrable entropyWeight (volume.prod volume) := by
  have hc : Continuous entropyWeight :=
    ((continuous_bracket.comp continuous_fst).add
      (continuous_bracket.comp continuous_snd)).mul continuous_P
  refine ((integrable_moving_weight 1).const_mul 2).mono'
    hc.aestronglyMeasurable (.of_forall fun q => ?_)
  have hv := bracket_pos q.2
  have hy := bracket_pos q.1
  have hp := P_pos q.1 q.2
  have h₁ := one_le_pow₀ (n := 2) (one_le_bracket q.2)
  have h₂ : bracket q.2 ≤ bracket q.2 ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hv.le (one_le_bracket _)
  have h₃ := le_mul_of_one_le_right (sq_nonneg (bracket q.2)) (one_le_bracket q.1)
  rw [entropyWeight, Real.norm_of_nonneg (by positivity), pow_one, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  linarith only [h₂, h₃, le_mul_of_one_le_left hy.le h₁]

/-- The amplitude enters the logarithmic comparison only through its logarithm. -/
def entropyLogConst (C : ℕ → ℝ) (α : ℝ) : ℝ := 28 + |log α| + C 0

namespace Controlled
open Conservation

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Positivity of the logarithmic comparison constant. -/
theorem entropyLogConst_pos (α : ℝ) : 0 < entropyLogConst C α := by
  have h := hg.const_pos 0
  unfold entropyLogConst
  positivity

/-- The moving density is positive even before multiplication by ε. -/
theorem moving_pos (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) : 0 < g t q :=
  (half_pos (P_pos _ _)).trans_le (hg.lower _ ht q)

/-- The moving density has a controlled logarithm, uniformly in time. -/
theorem abs_log_bound {α : ℝ} (hα : 0 < α) (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    1 + |log (α * g t q)| ≤ entropyLogConst C α * (bracket q.1 + bracket q.2) := by
  have hc := hg.const_pos 0
  have hp := P_pos q.1 q.2
  have hq : 1 ≤ bracket q.1 + bracket q.2 :=
    (one_le_bracket q.1).trans (le_add_of_nonneg_right (bracket_pos _).le)
  have h₀ := log_le_log (half_pos hp) (hg.lower t ht q)
  rw [log_div hp.ne' (by norm_num)] at h₀
  have h₁ := (log_le_self (hg.moving_pos ht q).le).trans
    ((le_abs_self _).trans ((hg.moving_value_le ht q).trans
      (mul_le_of_le_one_right hc.le ((P_le_B _ _).trans (B_le_one (one_le_bracket _))))))
  have hl : |log (g t q)| ≤ C 0 + 2 + 25 * (bracket q.1 + bracket q.2) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h₀, log_P_lower q.1 q.2, log_le_self (by norm_num : (0:ℝ) ≤ 2), hc]
    · linarith only [h₁, hq]
  rw [log_mul hα.ne' (hg.moving_pos ht q).ne', entropyLogConst]
  linarith only [abs_add_le (log α) (log (g t q)), hl, hq,
    le_mul_of_one_le_right (abs_nonneg (log α)) hq, le_mul_of_one_le_right hc.le hq]

/-- The sharper λ estimate for the velocity score in the manuscript. -/
theorem logVelocity_le (ht : t ∈ Ico (0:ℝ) 1) (x v : Vel) (i : Fin 3) :
    |logVelocity (physical ε g t x) v i| ≤
      4 * C 1 * lam (1-t) (x + (1-t) • v) v := by
  have he := hg.pos
  have hc := hg.const_pos 1
  have hl := zero_lt_one.trans_le (one_le_lam (sub_pos.mpr ht.2).le (x + (1-t) • v) v)
  rw [logVelocity_apply, abs_div, abs_of_pos (hg.positive ht x v),
    div_le_iff₀ (hg.positive ht x v)]
  have hb := mul_le_mul_of_nonneg_left (hg.lower t ht (x + (1-t) • v, v)) he.le
  refine (hg.first_le ht x v i).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  unfold weight
  simp only [pow_one]
  exact le_of_eq (by ring)

/-- The logarithmic test and its first derivatives obey the local decay
requirements on every physical slice. -/
theorem entropySlice (ht : t ∈ Ico (0:ℝ) 1) (x : Vel) :
    EntropySlice (physical ε g t x) := by
  have hs : 1 - t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hc := hg.entropyLogConst_pos ε
  have hc' := hg.const_pos 1
  refine ⟨hg.slice ht x, hg.positive ht x, ?_, ?_⟩
  · refine ⟨entropyLogConst C ε * (3 + ‖x‖), by positivity, fun v => ?_⟩
    have h := hg.abs_log_bound hg.pos ht (x + (1-t) • v, v)
    have hbr : bracket v ≤ bracket v ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right (bracket_pos _).le (one_le_bracket _)
    rw [mul_assoc]
    refine (le_add_of_nonneg_left zero_le_one).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_left ((bracket_shear_le hs x v).trans
      (mul_le_mul_of_nonneg_left hbr (by positivity))) hc.le
  · refine ⟨16 * C 1, by positivity, fun v i => ?_⟩
    exact (hg.logVelocity_le ht x v i).trans
      ((mul_le_mul_of_nonneg_left (lam_le_quadratic hs _ _) (by positivity)).trans_eq (by ring))

end Controlled
end Landau
