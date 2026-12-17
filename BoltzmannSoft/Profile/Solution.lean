module

public import BoltzmannSoft.Profile.Frequency
public import BoltzmannSoft.Mild.Equation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The nonlinear solution on moving slabs

Section 2.5. The fixed point satisfies the hypotheses of `eq:profile` (2.10) by
`eq:approx` (2.5). The lower barrier in (2.5) also gives an explicit
positive minimum proportional to the amplitude on the observing ball.
This fixes the amplitude dependence of the bound in `eq:diff` (2.11).

Main declarations `IsMildFixedPoint.uniform_frequency_profile` and
`IsMildFixedPoint.terminal_unit_lower`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace BoltzmannSoft

/-- The uniform damping factor for data up to the threshold. -/
def barrierFactor : ℝ := exp (-(1 / 8))

/-- The barrier retains a positive fraction of the free density. -/
theorem barrier_factor_pos : 0 < barrierFactor := exp_pos _

private theorem bracket_unit_le {v : Vel} (hv : ‖v‖ ≤ 1) : bracket v ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_pow_left₀ (norm_nonneg v) hv 2]⟩

/-- A common positive lower bound throughout the observing ball for
all soft exponents in Theorem 1. -/
theorem profile_unit_lower (k : Kernel) {v : Vel} (hv : ‖v‖ ≤ 1) : 1 / 32 ≤ profile k v := by
  have hU := bracket_pos v
  have hL := profile_log_pos v
  have hB := bracket_unit_le hv
  have hp : degree k ≤ 3 := by unfold degree; linarith only [k.neg]
  have h₁ : bracket v ^ degree k ≤ 8 :=
    (Real.rpow_le_rpow hU.le hB (degree_pos k).le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp).trans (by norm_num))
  have hl : log (exp 1 + bracket v) ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (add_pos (exp_pos 1) hU), exp_one_lt_three, hB]
  have h₂ : log (exp 1 + bracket v) ^ (9 / 10 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow hL.le hl (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
  unfold profile
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)

variable {k : Kernel} {f : Gas} {d t : ℝ}

/-- The lower estimate in (2.5) with an absolute numerical constant. -/
theorem IsMildFixedPoint.lower_barrier_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    barrierFactor * free k d t x v ≤ f t x v := by
  refine le_trans ?_ (hf.bounds_global ht x v hT).1
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    linarith only [SmallData.threshold_smallness hs])) (datum_pos hd k _ _).le

/-- Uniform lower barrier on the slab containing all moving samples. -/
theorem IsMildFixedPoint.lower_barrier (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    barrierFactor * free k d t x v ≤ f t x v :=
  hf.lower_barrier_global hd hs ht.1 x v ((inTime_two k).mono ht.2)

/-- The terminal value dominates the profile on the whole velocity space. -/
theorem IsMildFixedPoint.terminal_lower (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (v : Vel) :
    barrierFactor * d * profile k v ≤ f 1 0 v := by
  rw [mul_assoc, ← free_at_one]
  exact hf.lower_barrier hd hs (by norm_num) 0 v

/-- The lower bound on f(1,0,v) for the entire observing velocity ball. -/
theorem IsMildFixedPoint.terminal_unit_lower (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {v : Vel} (hv : ‖v‖ ≤ 1) :
    barrierFactor / 32 * d ≤ f 1 0 v := by
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
    (profile_unit_lower k hv) (mul_pos barrier_factor_pos hd).le).trans (hf.terminal_lower hd hs v))

/-- The high-speed approximation (2.5) used by the Gaussian cutoff. -/
theorem IsMildFixedPoint.profile_control (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : ProfileControl k d f :=
  ⟨hf.1, hf.approx hd hs⟩

/-- The uniform, exact frequency asymptotic (2.10) for the nonlinear solution. -/
theorem IsMildFixedPoint.uniform_frequency_profile (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : UniformFrequencyProfile k f d :=
  BoltzmannSoft.uniform_frequency_profile (hf.profile_control hd hs) hd

end BoltzmannSoft
