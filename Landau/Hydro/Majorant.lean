module

public import Landau.Hydro.Pointwise
public import Landau.Data.Localisation
public import Landau.Kernel.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrable majorant for the scaled moments

Section 4.2, equation (1.4) (`eq:hydro`). Concavity of the logarithm
gives the integrable power `‖z‖^(-11/4)` on the unit ball in place of
the logarithmic majorant in the paper. Outside the ball the radial
prefactor pays for two velocity powers, leaving the translated profile
`Phi (b + z)`. The theorem `rescaled_bound` uses both estimates.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology Metric

namespace Landau.Hydro

/-- Increasing the norm of the argument decreases the algebraic localisation. -/
theorem Phi_le_of_norm_le {x y : Vel} (h : ‖x‖ ≤ ‖y‖) : Phi y ≤ Phi x := by
  unfold Phi
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _) 5)

/-- Scaling the argument up cannot increase the localisation. -/
theorem Phi_smul_le {r : ℝ} (hr : 1 ≤ r) (x : Vel) : Phi (r • x) ≤ Phi x := by
  apply Phi_le_of_norm_le
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr)]
  exact le_mul_of_one_le_left (norm_nonneg _) hr

/-- Radial velocity majorant for the first factor of the rescaled distribution. -/
theorem rescaled_ratio_le {m : ℝ} (hm : 0 < m) {z : Vel} (hz : z ≠ 0) :
    m / bracket (m • z) ≤ 1 / ‖z‖ := by
  rw [div_le_div_iff₀ (bracket_pos _) (norm_pos_iff.mpr hz), one_mul]
  simpa only [norm_smul, Real.norm_of_nonneg hm.le] using norm_le_bracket (m • z)

/-- For small nonzero z the rescaled radial weight costs less than three powers. -/
theorem radial_le_near {m : ℝ} (hm : 0 < m) {z : Vel} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) :
    radial m z ≤ ‖z‖ ^ (-(11 / 4 : ℝ)) := by
  have hp := norm_pos_iff.mpr hz
  have hb := bracket_pos (m • z)
  have hzm : ‖z‖ * m ≤ bracket (m • z) := by
    rw [mul_comm]
    simpa only [norm_smul, Real.norm_of_nonneg hm.le] using norm_le_bracket (m • z)
  have hL : L m / L (bracket (m • z)) ≤ 1 / ‖z‖ := by
    rw [div_le_div_iff₀ (L_pos hb.le) hp, one_mul, mul_comm]
    exact (L_mul_lower hm.le hp.le hz').trans
      (L_strictMonoOn.monotoneOn (mul_pos hp hm).le hb.le hzm)
  calc
    radial m z ≤ (1 / ‖z‖) ^ 2 * (1 / ‖z‖) ^ (3 / 4 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (div_pos hm hb).le (rescaled_ratio_le hm hz) 2)
        (Real.rpow_le_rpow (div_pos (L_pos hm.le) (L_pos hb.le)).le hL (by norm_num))
        (Real.rpow_nonneg (div_pos (L_pos hm.le) (L_pos hb.le)).le _) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_natCast (1 / ‖z‖) 2, ← Real.rpow_add (one_div_pos.mpr hp), one_div,
        Real.rpow_neg_eq_inv_rpow]
      norm_num

/-- In the exterior region the bracket dominates the scale. -/
theorem le_bracket_smul {m : ℝ} (hm : 0 < m) {z : Vel} (hz : 1 ≤ ‖z‖) :
    m ≤ bracket (m • z) := by
  apply le_trans _ (norm_le_bracket _)
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  exact le_mul_of_one_le_right hm.le hz

/-- Outside the unit ball the scaled radial weight pays for two powers of z. -/
theorem radial_le_far {m : ℝ} (hm : 0 < m) {z : Vel} (hz : 1 ≤ ‖z‖) :
    radial m z ≤ 1 / ‖z‖ ^ 2 := by
  have hb := bracket_pos (m • z)
  have h := L_strictMonoOn.monotoneOn hm.le hb.le (le_bracket_smul hm hz)
  have hl := Real.rpow_le_one (div_pos (L_pos hm.le) (L_pos hb.le)).le
    ((div_le_one (L_pos hb.le)).mpr h) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hq := rescaled_ratio_le hm (norm_pos_iff.mp (zero_lt_one.trans_le hz))
  refine (mul_le_of_le_one_right (sq_nonneg _) hl).trans ?_
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ (div_pos hm hb).le hq 2

/-- One integrable function dominates the first three moments at every scale. -/
def majorant (b z : Vel) : ℝ :=
  2 * ((ball (0 : Vel) 1).indicator (fun u => ‖u‖ ^ (-(11 / 4 : ℝ))) z + Phi (b + z))

/-- Integrability of the moment majorant on Euclidean three-space. -/
theorem integrable_majorant (b : Vel) : Integrable (majorant b) := by
  have h : IntegrableOn (fun z : Vel => ‖z‖ ^ (-(11 / 4 : ℝ))) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 11 / 4) (by norm_num [Vel])
      (by norm_num [Vel]) (.of_forall fun z => ?_)
      (measurable_id.norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  exact ((h.integrable_indicator measurableSet_ball).add
    (integrable_Phi.comp_add_left b)).const_mul 2

/-- Uniform bound on the weighted rescaled profile before the exponential. -/
theorem weighted_radial_le {m : ℝ} (hm : 0 < m) (b : Vel) {z : Vel} (hz : z ≠ 0) :
    (1 + ‖z‖ ^ 2) * radial m z * Phi ((D (bracket (m • z)) / D m) • (b + z)) ≤
      majorant b z := by
  have hr := radial_pos hm z
  unfold majorant
  rcases lt_or_ge ‖z‖ 1 with h | h
  · rw [indicator_of_mem (mem_ball_zero_iff.mpr h)]
    have h2 : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
    refine (mul_le_of_le_one_right (by positivity) (Phi_le_one _)).trans ?_
    exact mul_le_mul h2 ((radial_le_near hm hz h.le).trans
      (le_add_of_nonneg_right (Phi_pos _).le)) hr.le (by norm_num)
  · rw [indicator_of_notMem (fun h' => h.not_gt (mem_ball_zero_iff.mp h')), zero_add]
    have hD : 1 ≤ D (bracket (m • z)) / D m :=
      (one_le_div (D_pos hm)).mpr (D_strictMonoOn.monotoneOn hm.le (bracket_pos _).le
        (le_bracket_smul hm h))
    refine mul_le_mul ?_ (Phi_smul_le hD _) (Phi_pos _).le (by norm_num)
    refine (mul_le_mul_of_nonneg_left (radial_le_far hm h) (by positivity)).trans ?_
    rw [← div_eq_mul_one_div, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)]
    nlinarith

/-- A uniform integrable bound through the second moment, for nonzero z. -/
theorem rescaled_bound {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (b : Vel) {z : Vel} (hz : z ≠ 0) :
    (1 + ‖z‖ ^ 2) * |rescaled ε f b t z| ≤ (1 + |C| * ε) * majorant b z := by
  let s := 1 - t
  let m := M s
  have hm : 0 < m := M_pos s
  have hE := Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr (one_le_bracket (ell s • (b + z))))
  have hr := radial_pos hm z
  have hp := Phi_pos ((D (bracket (m • z)) / D m) • (b + z))
  rw [rescaled_eq hε f b z ht.2]
  dsimp only
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hp, abs_of_pos (Real.exp_pos _)]
  apply le_trans (b := (1 + |C| * ε) *
    ((1 + ‖z‖ ^ 2) * radial m z * Phi ((D (bracket (m • z)) / D m) • (b + z))))
  · have hq := hf.ratio_le hε ht (ell s • b) (m • z)
    calc
      _ ≤ (1 + ‖z‖ ^ 2) * ((1 + |C| * ε) * radial m z *
          Phi ((D (bracket (m • z)) / D m) • (b + z)) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hq hr.le) hp.le) hE (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by positivity) hr.le) hp.le)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (weighted_radial_le hm b hz) (by positivity)

end Landau.Hydro
