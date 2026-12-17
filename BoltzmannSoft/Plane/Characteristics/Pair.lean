module

public import BoltzmannSoft.Characteristics.Uniform.Pair
public import BoltzmannSoft.Plane.Characteristics.Shift

/-!
# Comparison of the planar outgoing brackets

The pointwise contribution to `eq:shell` (2.2), §2.1. The faster
velocity provides decay relative to the incoming profile, including
its logarithmic factor. The same `weighted_pair` bound applies to
the outgoing pair for the gain and the incoming pair for the loss.
This is the two-dimensional case in Remark 4 (Dimension two).
The dimension-independent part is `Uniform.profile_pair`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft.Plane.LineEstimate

/-- The fast factor pays both the incoming profile and a power of the
relative radius. The cost 16 is independent of the exponent γ. -/
theorem larger_factor (k : Kernel) {v y : Vel} {M : ℝ}
    (hv : bracket v ≤ M) (hy : M ≤ 2 * bracket y) :
    profile k y ≤ 16 * (bracket v / M) ^ degree k * profile k v :=
  Uniform.larger_factor (uniformParameters k) hv hy

/-- The larger outgoing bracket controls both V and the relative radius. -/
theorem larger_bracket {v w y z : Vel}
    (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) (hy : bracket z ≤ bracket y) :
    max (bracket v) ‖v - w‖ ≤ 2 * bracket y :=
  Uniform.larger_bracket he hy

/-- Control the product of the two profiles using the larger bracket
and leave a sum of single profiles for angular integration. -/
theorem profile_pair (k : Kernel) (v w y z : Vel)
    (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    profile k y * profile k z ≤
      16 * (bracket v / max (bracket v) ‖v - w‖) ^ degree k * profile k v *
        (profile k y + profile k z) :=
  Uniform.profile_pair (uniformParameters k) v w y z he

/-- The product estimate after including the relative-speed power
from the kernel and the time integral. -/
theorem weighted_pair (k : Kernel) (δ : ℝ) (v w y z : Vel)
    (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    ‖v - w‖ ^ (k.γ - δ) * (profile k y * profile k z) ≤
      16 * profile k v *
        (radial (degree k - δ) δ (bracket v) ‖v - w‖ * profile k y +
          radial (degree k - δ) δ (bracket v) ‖v - w‖ * profile k z) := by
  refine (mul_le_mul_of_nonneg_left (profile_pair k v w y z he)
    (Real.rpow_nonneg (norm_nonneg (v - w)) (k.γ - δ))).trans_eq ?_
  rw [radial, sub_add_cancel, show degree k - δ - 2 = k.γ - δ by unfold degree; ring]
  ring

end BoltzmannSoft.Plane.LineEstimate
