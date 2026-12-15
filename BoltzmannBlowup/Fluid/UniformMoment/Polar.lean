module

public import BoltzmannBlowup.Fluid.UniformMoment.Basic
public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# An explicit phase estimate for one differentiated input

For Section 5 before `eq:integrated`, the equilibrium contributes its
mass and at most its full second moment. The remaining factor in
`polar` is the phase norm of the fluctuation. The same estimate works
at any moment order from zero to two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {j X Y A B : ℝ} {g f : Vel → Vel → ℝ}

/-- The equilibrium has unit mass. -/
theorem unit_mass : VBound 0 M 1 := by
  refine VBound.zero continuous_M.measurable integrable_M ?_
  simp only [abs_of_pos (M_pos _), integral_M, le_rfl]

/-- The weighted second moment of the normalized equilibrium is four. -/
theorem four_moments : VBound 2 M 4 := by
  refine equilibrium_moment.widen ?_
  simp only [moment, vWeight, Real.rpow_ofNat, bracket_sq, abs_of_pos (M_pos _),
    add_mul, one_mul]
  rw [integral_add integrable_M (integrable_norm_pow_mul_M 2), integral_M,
    Expansion.integral_norm_sq_mul_M]
  norm_num

/-- Local polar estimate. Only the fluctuation requires a higher
moment of the undifferentiated gas. -/
theorem polar_local {d u : Vel → ℝ} (hd : VBound j d X) (hb : VBound 0 d B)
    (hu : VBound j (u - M) Y) (ha : VBound 0 (u - M) A)
    (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    VBound j (Q d u) (2 * ((A + 5) * X + B * Y)) := by
  have hm : VBound 0 d (min B X) :=
    ⟨hb.measurable, hb.integrable, le_min hb.le (hd.lower h₀).le⟩
  have hf := hu.add (four_moments.lower h₂)
  have hg := ha.add unit_mass
  rw [sub_add_cancel] at hf hg
  refine (hd.collide hm hf hg h₀ h₂).widen ?_
  linarith only [mul_le_mul_of_nonneg_right (min_le_left B X) hu.nonneg, min_le_right B X]

/-- Bilinear weighted phase estimate with the Maxwellian removed from
the second input. The larger velocity weight is imposed on just one
factor in each of the two terms. -/
theorem polar (hg : Bound j g X) (hb : ∀ᵐ x, VBound 0 (g x) B)
    (hf : Bound j (f - equilibrium) Y) (ha : ∀ᵐ x, VBound 0 ((f - equilibrium) x) A)
    (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    Bound j (collision g f) (2 * ((A + 5) * X + B * Y)) := by
  have hu : Measurable (Function.uncurry f) := by
    have he : f = f - equilibrium + equilibrium := (sub_add_cancel f equilibrium).symm
    rw [he]
    exact hf.measurable.add equilibrium_meas
  have hi := hg.moment_int.const_mul (A + 5)
  have hj := hf.moment_int.const_mul B
  refine Bound.of_slices (measurable_collision hg.measurable hu)
    ((hi.add hj).const_mul 2) ?_ ?_
  · filter_upwards [hg.slices, hf.slices, hb, ha] with x hx hy hb' ha'
    exact polar_local hx hb' hy ha' h₀ h₂
  · rw [integral_const_mul, integral_add' hi hj, integral_const_mul, integral_const_mul,
      ← hg.phase_eq, ← hf.phase_eq]
    obtain ⟨_,ha'⟩ := ha.exists
    obtain ⟨_,hb'⟩ := hb.exists
    have hn := ha'.nonneg
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hg.le (by positivity))
        (mul_le_mul_of_nonneg_left hf.le hb'.nonneg)) zero_le_two

end BoltzmannBlowup.Fluid.UniformMoment
