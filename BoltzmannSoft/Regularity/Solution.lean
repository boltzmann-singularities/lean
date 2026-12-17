module

public import BoltzmannSoft.Regularity.Smooth
public import BoltzmannSoft.Mild.Equation

/-!
# Regularity of the positive fixed point

The §2.4 smoothness argument after `eq:product` (2.8) applies to the
same solution used for the continuation through time one in Theorem 1
(`theo:main`). The mixed difference estimates apply directly to this
solution via its undamped integral equation.
The main declarations are `regular_solution`, `moving_frechet_smooth`
and `moving_derivative_bound`.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas}

/-- The fixed point obeys the undamped equation on the whole pre-focus slab. -/
theorem preFocus_of_mild (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    PreFocus k d f := by
  have hi : Ico (0 : ℝ) 1 ⊆ Icc 0 2 := fun _ ht => ⟨ht.1,ht.2.le.trans (by norm_num)⟩
  exact ⟨hc.mono (prod_mono_left hi), ⟨2*d,hf.1.radius_nonneg,fun t _ => hf.1.abs_le t⟩,
    fun _ ht => hf.equation_initial (hi ht)⟩

/-- Joint smoothness up to the initial boundary, as asserted in Theorem 1. -/
theorem regular_solution (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) :=
  (preFocus_of_mild hf hc).regular_solution

/-- Joint continuity of every phase derivative and smoothness of each
slice in moving coordinates. -/
theorem moving_frechet_smooth (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) :
    (∀ i : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ i (moving f p.1) p.2)
      (Icc 0 T ×ˢ univ)) ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (moving f t) :=
  (preFocus_of_mild hf hc).moving_frechet_smooth hT

/-- Uniform phase derivative bound at every velocity for the Sobolev
estimate of §2.4. -/
theorem moving_derivative_bound (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (moving f t) z‖ ≤ C * (profile k z.2 * width k z.2 ^ j) :=
  (preFocus_of_mild hf hc).moving_derivative_bound hT j

end BoltzmannSoft.Regular
