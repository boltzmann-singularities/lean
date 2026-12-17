module

public import Landau.Kernel.Transport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical evaluation of the Coulomb kernel constant

The explicit constants of §2 give a common majorant for the logarithmic
estimate and for the velocity gain. A coarse rational bound suffices
for the small-amplitude argument.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace Landau.Numeric

/-- A numerical upper bound for the common constant in (2.3). -/
theorem kernelConstant_le : kernelConstant ≤ 10 ^ 10 := by
  have he := Real.exp_one_lt_three
  have hp := Real.pi_lt_four
  have hs : √(L 1) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    unfold L
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 + 1 by positivity)]
  have ha := mul_le_mul hp.le (add_le_add_left he.le 1)
    (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
  have hb := mul_le_mul hs hp.le Real.pi_pos.le (by norm_num)
  unfold kernelConstant Kernel.logConstant Kernel.costConstant
  linarith

end Landau.Numeric
