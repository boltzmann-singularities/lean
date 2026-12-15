module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositivePhase
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Grönwall estimate for the obstacle defect

To prove positivity in §2 (`sec:regular`, `eq:approx`) we hold the
projection at the current time fixed. The resulting differentiable
quadratic majorant controls the upper right slope at contact. This
gives `defect_estimate` for continuous Duhamel trajectories.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Positive

variable {ε a b t K : ℝ} {w : ℝ → State} {w' : State}

/-- The right-slope estimate needs only the derivative of the state. -/
theorem slope_bound (hε : 0 < ε) (h : HasDerivWithinAt w w' (Ici t) t)
    {r : ℝ} (hr : 2 * ⟪residual hε (w t),w'⟫ < r) :
    ∃ᶠ z in 𝓝[>] t, (z-t)⁻¹ * (defect hε (w z) - defect hε (w t)) < r := by
  have hd := (h.sub_const (w t - residual hε (w t))).norm_sq
  rw [sub_sub_cancel] at hd
  refine (hd.liminf_right_slope_le hr).mp ?_
  filter_upwards [self_mem_nhdsWithin] with z hz hs
  rw [slope_def_field,sub_sub_cancel,div_eq_inv_mul] at hs
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub (defect_min hε (w z) (w t)) (le_refl (defect hε (w t))))
    (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hz)))) hs

private theorem gronwall (hε : 0 < ε) {q : ℝ → State}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt w (q t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, 2 * ⟪residual hε (w t),q t⟫ ≤ K * defect hε (w t))
    (t : ℝ) (ht : t ∈ Icc a b) :
    defect hε (w t) ≤ defect hε (w a) * Real.exp (K * (t-a)) := by
  have hc : ContinuousOn (fun t => defect hε (w t)) (Icc a b) :=
    (defect_continuous hε).comp_continuousOn (HasDerivWithinAt.continuousOn hd)
  rw [← gronwallBound_ε0]
  refine le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun s => 2 * ⟪residual hε (w s),q s⟫) hc ?_ le_rfl ?_ t ht
  · intro s hs r hr
    have hh := (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
    exact slope_bound hε hh hr
  · intro s hs
    rw [add_zero]
    exact hp s (Ico_subset_Icc_self hs)

/-- A quantitative bound on the squared physical negativity defect at
every time, for arbitrary initial signs. -/
theorem defect_estimate (hε : 0 < ε) {u : ℝ → X} (h : equation.Mild ε u (Icc a b))
    {B : ℝ} (hb : ∀ s ∈ Icc a b, pointConstant * ‖u s‖^2 ≤ B)
    (t : ℝ) (ht : t ∈ Icc a b) :
    defect hε (state (u t)) ≤ defect hε (state (u a)) *
      Real.exp (growth ε B * (t-a)) := by
  let w := state ∘ equation.material ε u
  let q := fun s => state (equation.vector ε s (equation.material ε u s))
  have hd (s) (hs : s ∈ Icc a b) : HasDerivWithinAt w (q s) (Icc a b) s :=
    state.hasFDerivAt.comp_hasDerivWithinAt s (h.solves.deriv s hs)
  have hrate := gronwall hε hd (fun s hs => material_reaction hε u s (hb s hs)) t ht
  simpa only [w,Function.comp_def,Dynamics.material,state_shift,defect_pull] using hrate

end Positive

end BoltzmannBlowup.Fluid.H2
