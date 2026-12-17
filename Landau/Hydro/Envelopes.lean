module

public import Landau.Hydro.Slab

/-!
# Pointwise envelopes in the hydrodynamic argument

Section 4.2, following (1.4) (`eq:hydro`). These are the sharper
logarithmic estimate near zero, the bound by the limiting profile
outside the unit ball and the exponential estimate for weighted
physical slices. All constants are displayed explicitly.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Landau.Hydro

/-- Exact additive loss of the logarithm when the radius is shrunk. -/
theorem L_rescaled_le {m : ℝ} (hm : 0 < m) {z : Vel} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) :
    L m ≤ L (bracket (m • z)) + |log ‖z‖| := by
  have hp := norm_pos_iff.mpr hz
  have he : (exp 1 + m) * ‖z‖ ≤ exp 1 + bracket (m • z) := by
    rw [add_mul]
    refine add_le_add (mul_le_of_le_one_right (exp_pos _).le hz') ?_
    simpa only [norm_smul, Real.norm_of_nonneg hm.le] using norm_le_bracket (m • z)
  have h := log_le_log (by positivity) he
  rw [log_mul (by positivity) hp.ne'] at h
  rw [L, L, abs_of_nonpos (log_nonpos hp.le hz')]
  linarith only [h]

/-- The sharper near-origin estimate for the radial factor uses only a
logarithmic loss above the inverse square. -/
theorem radial_le_log {m : ℝ} (hm : 0 < m) {z : Vel} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) :
    radial m z ≤ (1 / ‖z‖ ^ 2) * (1 + |log ‖z‖|) ^ (3 / 4 : ℝ) := by
  have hb := bracket_pos (m • z)
  have hL := one_le_L hb.le
  have h : L m / L (bracket (m • z)) ≤ 1 + |log ‖z‖| := by
    rw [div_le_iff₀ (L_pos hb.le), add_mul, one_mul]
    exact (L_rescaled_le hm hz hz').trans
      (add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hL) _)
  refine mul_le_mul ?_ (Real.rpow_le_rpow (div_pos (L_pos hm.le) (L_pos hb.le)).le h
    (by norm_num : (0 : ℝ) ≤ 3 / 4))
    (Real.rpow_nonneg (div_pos (L_pos hm.le) (L_pos hb.le)).le _) (by positivity)
  simpa only [div_pow, one_pow] using
    pow_le_pow_left₀ (div_pos hm hb).le (rescaled_ratio_le hm hz) 2

/-- Outside the unit ball the ratio of reciprocal widths is at least
the norm of the rescaled velocity. -/
theorem norm_le_D_ratio {m : ℝ} (hm : 0 < m) {z : Vel} (hz : 1 ≤ ‖z‖) :
    ‖z‖ ≤ D (bracket (m • z)) / D m := by
  rw [le_div_iff₀ (D_pos hm), D, D, ← mul_assoc]
  have hr := bracket_pos (m • z)
  have hL := L_strictMonoOn.monotoneOn hm.le hr.le (le_bracket_smul hm hz)
  refine mul_le_mul ?_ (Real.rpow_le_rpow (L_pos hm.le).le hL (by norm_num))
    (Real.rpow_nonneg (L_pos hm.le).le _) hr.le
  simpa only [norm_smul, Real.norm_of_nonneg hm.le, mul_comm] using norm_le_bracket (m • z)

variable {ε C t : ℝ} {f : Gas}

private theorem rescaled_le_radial (hε : 0 < ε) (hf : ProfileBound ε C f)
    (ht : t ∈ Ico (0 : ℝ) 1) (b z : Vel) :
    |rescaled ε f b t z| ≤
      (1 + |C| * ε) * (radial (M (1 - t)) z *
        Phi ((D (bracket (M (1 - t) • z)) / D (M (1 - t))) • (b + z))) := by
  let s := 1 - t
  let m := M s
  have hm : 0 < m := M_pos _
  have hE := Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr (one_le_bracket (ell s • (b + z))))
  have hr := radial_pos hm z
  have hp := Phi_pos ((D (bracket (m • z)) / D m) • (b + z))
  rw [rescaled_eq hε f b z ht.2]
  dsimp only
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hp, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) hr.le) hp.le) hE).trans ?_
  rw [← mul_assoc (1 + |C| * ε)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf.ratio_le hε ht _ _) hr.le) hp.le

/-- The near-origin bound in §4.2, with the logarithm left explicit. -/
theorem rescaled_le_near (hε : 0 < ε) (hf : ProfileBound ε C f)
    (ht : t ∈ Ico (0 : ℝ) 1) (b : Vel) {z : Vel} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) :
    |rescaled ε f b t z| ≤
      (1 + |C| * ε) * ((1 / ‖z‖ ^ 2) * (1 + |log ‖z‖|) ^ (3 / 4 : ℝ)) := by
  refine (rescaled_le_radial hε hf ht b z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_of_le_one_right (radial_pos (M_pos _) z).le (Phi_le_one _)).trans
    (radial_le_log (M_pos _) hz hz')

/-- The bound in §4.2 by the limiting profile itself at large velocity. -/
theorem rescaled_le_far (hε : 0 < ε) (hf : ProfileBound ε C f)
    (ht : t ∈ Ico (0 : ℝ) 1) (b : Vel) {z : Vel} (hz : 1 ≤ ‖z‖) :
    |rescaled ε f b t z| ≤ (1 + |C| * ε) * H b z := by
  have h := norm_le_D_ratio (M_pos (1 - t)) hz
  refine (rescaled_le_radial hε hf ht b z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul (radial_le_far (M_pos _) hz) (Phi_le_of_norm_le ?_) (Phi_pos _).le
    (by positivity)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg ((norm_nonneg _).trans h)]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The exponential envelope for the mass and energy densities, uniform
in time before the focus and in position. -/
theorem weighted_le_exp (hε : 0 < ε) (hf : ProfileBound ε C f)
    (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    (1 + ‖v‖ ^ 2) * |f t x v| ≤ amplitude ε C * exp (1 - bracket (x + (1 - t) • v)) := by
  have hL := Real.one_le_rpow (one_le_L (bracket_pos v).le) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  let y := x + (1 - t) • v
  calc
    _ ≤ (1 + ‖v‖ ^ 2) * ((1 + |C| * ε) * free ε t x v) :=
      mul_le_mul_of_nonneg_left (hf.abs_le_free hε ht x v) (by positivity)
    _ = amplitude ε C * ((1 + ‖v‖ ^ 2) * P y v) := by unfold amplitude free y; ring
    _ ≤ _ := by
      rw [weighted_P]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (exp_pos _).le ?_)
        (amplitude_pos hε C).le
      exact (mul_le_of_le_one_left (Phi_pos _).le
        ((one_div_le_one_div_of_le zero_lt_one hL).trans_eq one_div_one)).trans (Phi_le_one _)

end Landau.Hydro
