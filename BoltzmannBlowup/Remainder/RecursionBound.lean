module

public import BoltzmannBlowup.Remainder.Decay
public import BoltzmannBlowup.Parameters

/-!
# The gain supremum and the smallness condition in (2.8)

In §2.6, `eq:remainder`, `gainTailValues_eq` identifies the defining
set of values even for arbitrarily large cutoffs. The faster outgoing
bracket gives D(R/√2) in the first estimate. The comparison
`radial_width_doubling` gives the recurrence with D(R) and
`IsMildFixedPoint.gainTail_decay_of_small` isolates the condition on d
required for absorption, independently of the fixed point construction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Real Topology

namespace BoltzmannBlowup

/-- The apparent extra zero in the definition of H is already realised
at time zero for every cutoff. -/
theorem gainTailValues_eq (k : Kernel) (f : Gas) (R : ℝ) :
    gainTailValues k f R = {a | ∃ t ∈ Ici (0 : ℝ), ∃ x v : Vel, R ≤ bracket v ∧
      a = integratedGain k f t x v / envelope k t x v} := by
  ext a
  refine ⟨?_, Or.inr⟩
  rintro (rfl | ha)
  · let v : Vel := EuclideanSpace.single (0 : Fin 3) R
    refine ⟨0, le_rfl, 0, v, ?_, ?_⟩
    · have he : ‖v‖ = |R| := by simp [v, EuclideanSpace.single, Real.norm_eq_abs]
      exact (le_abs_self R).trans (he.ge.trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)))
    · simp [integratedGain]
  exact ha

variable {k : Kernel} {f : Gas} {d : ℝ}

/-- For every R, the ratio in the nonlinear remainder lies in [0, 2d]. -/
theorem IsMildFixedPoint.gainTail_le (hf : IsMildFixedPoint k d f) (R : ℝ) :
    gainTail k f R ≤ 2 * d := by
  apply csSup_le (gainTailValues_nonempty k f R)
  rw [gainTailValues_eq]
  rintro _ ⟨t, ht, x, v, _, rfl⟩
  apply (div_le_iff₀ (envelope_pos _ _ _ _)).mpr
  have h := hf.1.le t x v
  rw [hf.eq_global ht] at h
  have hd : 0 ≤ d := by linarith only [hf.1.radius_nonneg]
  have hn : 0 ≤ free k d t x v :=
    mul_nonneg (mul_nonneg hd (profile_pos _ _).le) (exp_pos _).le
  exact (le_add_of_nonneg_left (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hn)).trans h

/-- D can increase by at most four on a doubling of the radial argument,
with the same constant throughout 0 ≤ γ ≤ 1. -/
theorem radial_width_doubling (k : Kernel) {R S : ℝ} (hR : 0 < R)
    (hS : 0 < S) (h : R ≤ 2 * S) : radialWidth k R ≤ 4 * radialWidth k S := by
  have hlR : 0 < log (exp 1 + R) := log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hR.le)
  have hlS : 0 < log (exp 1 + S) := log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hS.le)
  have hl : log (exp 1 + R) ≤ 2 * log (exp 1 + S) := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
    have he := Real.one_lt_exp_iff.mpr zero_lt_one
    apply log_le_log (by positivity)
    nlinarith only [he,h,mul_le_mul_of_nonneg_right he.le hS.le,sq_nonneg S]
  have hp {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ 2 * y)
      (ha : 0 ≤ a) (hu : a ≤ 1) : x ^ a ≤ 2 * y ^ a := by
    refine (Real.rpow_le_rpow hx.le hxy ha).trans ?_
    rw [Real.mul_rpow (by norm_num) hy.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu
  have ha := width_range k
  unfold radialWidth
  refine (mul_le_mul (hp hR hS h (by linarith : 0 ≤ widthExponent k) (by linarith))
    (hp hlR hlS hl (by norm_num : (0 : ℝ) ≤ 1 / 24) (by norm_num))
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Uniform comparison between the incoming width and the lower bound
on the fast outgoing width used in (2.8). -/
theorem radial_width_shift (k : Kernel) {R : ℝ} (hR : 0 < R) :
    radialWidth k R ≤ 4 * radialWidth k (R / √2) := by
  apply radial_width_doubling k hR (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < √(2 : ℝ)), mul_comm R]
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hR.le

/-- The recursion for H exactly with D(R), as in the final paragraph of §2.6. -/
theorem IsMildFixedPoint.gainTail_full_recursion (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) : GainRecursion (gainTail k f) (radialWidth k) 8192 1048576 d := by
  intro δ hδ hu
  filter_upwards [hf.gainTail_recursion hd δ hδ hu, eventually_gt_atTop (0 : ℝ)] with R h hR
  have hD := fast_width_pos k hR
  have hr : 0 < radialWidth k R := by
    have hl : 0 < log (exp 1 + R) := log_pos
      (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hR.le)
    unfold radialWidth
    positivity
  refine h.trans (add_le_add ?_ ?_)
  · gcongr <;> norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := mul_le_mul_of_nonneg_left (radial_width_shift k hR)
    (by positivity : 0 ≤ 262144 * d ^ 2 * δ)
  linarith only [hx]

/-- Equation (2.8) for any existing fixed point satisfying just the
smallness condition C d < 1 from the tail recurrence. -/
theorem IsMildFixedPoint.gainTail_decay_of_small (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : 8192 * d < 1) : Tendsto (gainTail k f) atTop (𝓝 0) :=
  BoltzmannBlowup.gain_remainder k hf.gainTail_antitone hf.gainTail_nonneg hs (hf.gainTail_full_recursion hd)

end BoltzmannBlowup
