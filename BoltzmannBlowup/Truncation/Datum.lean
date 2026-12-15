module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Data.Analytic

/-!
# The Gaussian truncations of the initial datum

Remark 3 (`rem:schwartz`, `eq:truncation`, (1.6)) and §2.9 (`sec:schwartz`).
The cutoff uses the full bracket V and preserves the original upper
envelope. On the ball of radius R, it costs at most a fixed factor
in the lower bound. No change of the initial profile is needed.

Main declarations `truncatedDatum`, `truncatedDatum_le_envelope`,
`truncatedDatum_focus_lower` and `tendsto_truncatedDatum`.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- The datum g_R of Remark 3, with the velocity cutoff from (1.6). -/
def truncatedDatum (k : Kernel) (d R : ℝ) (x v : Vel) : ℝ :=
  Real.exp (-(bracket v ^ 2) / R ^ 2) * datum k d x v

/-- The truncations are smooth on the full phase space. -/
theorem truncatedDatum_smooth (k : Kernel) (d R : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => truncatedDatum k d R z.1 z.2) := by
  have hv : ContDiff ℝ ∞ (fun z : Vel × Vel => bracket z.2) :=
    (bracket_contDiff.of_le le_top).comp contDiff_snd
  exact (((hv.pow 2).neg.div_const (R ^ 2)).exp).mul (datum_smooth k d)

/-- The cutoff never increases the datum. -/
theorem truncatedDatum_le (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) (x v : Vel) :
    truncatedDatum k d R x v ≤ datum k d x v :=
  mul_le_of_le_one_left (mul_nonneg (mul_nonneg hd (profile_pos k v).le) (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _)))

/-- Nonnegative amplitudes give nonnegative truncated data. -/
theorem truncatedDatum_nonneg (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) (x v : Vel) :
    0 ≤ truncatedDatum k d R x v :=
  mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hd (profile_pos k v).le) (Real.exp_pos _).le)

/-- The upper bound required of general data in Remark 3. -/
theorem truncatedDatum_le_envelope (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) (x v : Vel) :
    truncatedDatum k d R x v ≤ d * envelope k 0 x v := by
  refine (truncatedDatum_le k hd R x v).trans ?_
  simp only [datum, envelope, focusY, sub_zero, one_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _))))) (mul_nonneg hd (profile_pos _ _).le)

/-- Inside the truncation radius, the data on the focusing ray retain
a numerical fraction of the untruncated value. -/
theorem truncatedDatum_focus_lower (k : Kernel) {d R : ℝ} (hd : 0 ≤ d) (hR : 2 ≤ R)
    {v : Vel} (hv : ‖v‖ ≤ R) :
    Real.exp (-2) * (d * profile k v) ≤ truncatedDatum k d R (-v) v := by
  simp only [truncatedDatum, datum, neg_add_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, neg_zero, Real.exp_zero, mul_one]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_nonneg hd (profile_pos _ _).le)
  rw [bracket_sq, le_div_iff₀ (sq_pos_of_pos (by linarith only [hR]))]
  nlinarith only [hR, pow_le_pow_left₀ (norm_nonneg _) hv 2]

/-- Pointwise convergence of the data in the last paragraph of §2.9. -/
theorem tendsto_truncatedDatum (k : Kernel) (d : ℝ) (x v : Vel) :
    Tendsto (fun R => truncatedDatum k d R x v) atTop (𝓝 (datum k d x v)) := by
  have h : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  simpa only [Real.exp_zero, one_mul, truncatedDatum] using
    (h.const_div_atTop (-(bracket v ^ 2))).rexp.mul_const (datum k d x v)

end BoltzmannBlowup
