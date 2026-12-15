module

public import BoltzmannBlowup.Fluid.Expansion.Post

/-!
# Partner velocity averages

The polynomial collision calculation of §2 (`sec:regular`) integrates
the post-collisional angular averages against the partner Maxwellian.
We expand in the partner velocity and use the centred Gaussian moments.
The main results are `partner_stress`, `partner_heat`, `partner_cubic`
and `partner_quartic`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

private theorem shift_linear (a v : Vel) :
    Gaussian (fun w => ⟪v + w, a⟫) ⟪v, a⟫ := by
  simpa only [inner_add_left, add_zero] using
    (gaussian_const ⟪v, a⟫).add (gaussian_linear a)

private theorem shift_energy_linear (a v : Vel) :
    Gaussian (fun w => ‖w‖ ^ 2 * ⟪v + w, a⟫) (3 * ⟪v, a⟫) := by
  refine ((gaussian_energy.scale ⟪v, a⟫).add (gaussian_energy_linear a)).congr ?_ ?_
  · intro w
    rw [inner_add_left]
    ring
  · ring

private theorem shift_pair (a v : Vel) :
    Gaussian (fun w => ⟪v, w⟫ * ⟪v + w, a⟫) ⟪v, a⟫ := by
  refine (((gaussian_linear v).scale ⟪v, a⟫).add (gaussian_pair v a)).congr ?_ ?_
  · intro w
    rw [inner_add_left, real_inner_comm v w]
    ring
  · ring

private theorem shift_relative_linear (a v : Vel) :
    Gaussian (fun w => ‖v - w‖ ^ 2 * ⟪v + w, a⟫) ((‖v‖ ^ 2 + 1) * ⟪v, a⟫) := by
  have h := (((shift_linear a v).scale (‖v‖ ^ 2)).add
    (shift_energy_linear a v)).sub ((shift_pair a v).scale 2)
  refine h.congr ?_ ?_
  · intro w
    rw [norm_sub_sq_real]
    ring
  · ring

private theorem shift_stress (a b v : Vel) :
    Gaussian (fun w => stress a b (v + w)) (stress a b v) := by
  have h := ((((gaussian_const (stress a b v)).add (gaussian_stress a b)).add
    ((gaussian_linear a).scale ⟪v, b⟫)).add
    ((gaussian_linear b).scale ⟪v, a⟫)).sub ((gaussian_linear v).scale (2 * ⟪a, b⟫ / 3))
  refine h.congr ?_ ?_
  · intro w
    simp only [stress, inner_add_left, norm_add_sq_real, real_inner_comm v w]
    ring
  · ring

private theorem shift_energy_stress (a b v : Vel) :
    Gaussian (fun w => ‖w‖ ^ 2 * stress a b (v + w)) (3 * stress a b v) := by
  have h := ((((gaussian_energy.scale (stress a b v)).add (gaussian_energy_stress a b)).add
    ((gaussian_energy_linear a).scale ⟪v, b⟫)).add
    ((gaussian_energy_linear b).scale ⟪v, a⟫)).sub
    ((gaussian_energy_linear v).scale (2 * ⟪a, b⟫ / 3))
  refine h.congr ?_ ?_
  · intro w
    simp only [stress, inner_add_left, norm_add_sq_real, real_inner_comm v w]
    ring
  · ring

private theorem shift_linear_stress (a b v : Vel) :
    Gaussian (fun w => ⟪v, w⟫ * stress a b (v + w)) (2 * stress a b v) := by
  have h₀ : Gaussian (fun w => ⟪w, v⟫ * stress a b w) 0 := by
    refine gaussian_odd ((temperate_inner_right v).mul (temperate_stress a b)) ?_
    intro w
    simp only [stress, inner_neg_left, norm_neg]
    ring
  have h := (((((gaussian_linear v).scale (stress a b v)).add h₀).add
    ((gaussian_pair v a).scale ⟪v, b⟫)).add
    ((gaussian_pair v b).scale ⟪v, a⟫)).sub ((gaussian_pair v v).scale (2 * ⟪a, b⟫ / 3))
  refine h.congr ?_ ?_
  · intro w
    simp only [stress, inner_add_left, norm_add_sq_real, real_inner_comm v w]
    ring
  · rw [real_inner_self_eq_norm_sq, stress]
    ring

private theorem shift_cubic (a b c v : Vel) :
    Gaussian (fun w => cubic a b c (v + w)) (cubic a b c v + cubicTrace a b c v) := by
  have h₁ := ((((gaussian_const (cubic a b c v)).add (gaussian_triple a b c)).add
    ((gaussian_linear a).scale (⟪v, b⟫ * ⟪v, c⟫))).add
    ((gaussian_linear b).scale (⟪v, a⟫ * ⟪v, c⟫))).add
    ((gaussian_linear c).scale (⟪v, a⟫ * ⟪v, b⟫))
  have h := ((h₁.add ((gaussian_pair a b).scale ⟪v, c⟫)).add
    ((gaussian_pair b c).scale ⟪v, a⟫)).add ((gaussian_pair a c).scale ⟪v, b⟫)
  refine h.congr ?_ ?_
  · intro w
    simp only [cubic, inner_add_left]
    ring
  · unfold cubicTrace
    ring

/-- Partner average of the outgoing stress. -/
theorem partner_stress (a b v : Vel) :
    Gaussian (fun w => stress a b (v + w) / 2) (stress a b v / 2) := by
  refine ((shift_stress a b v).scale (1 / 2)).congr ?_ ?_
  · intro w
    ring
  · ring

/-- Partner average of the outgoing thermal flux. -/
theorem partner_heat (a v : Vel) :
    Gaussian (fun w => ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 3 - ⟪v, w⟫ / 6 - 5 / 2) * ⟪v + w, a⟫)
      (2 / 3 * heat a v) := by
  have h := (((shift_linear a v).scale (‖v‖ ^ 2 / 3 - 5 / 2)).add
    ((shift_energy_linear a v).scale (1 / 3))).sub ((shift_pair a v).scale (1 / 6))
  refine h.congr ?_ ?_
  · intro w
    ring
  · unfold heat C
    ring

/-- Partner average of the outgoing cubic. The trace terms account for
the thermal component of a cubic polynomial. -/
theorem partner_cubic (a b c v : Vel) :
    Gaussian (fun w => cubic a b c (v + w) / 4 +
      ‖v - w‖ ^ 2 * cubicTrace a b c (v + w) / 12)
      (cubic a b c v / 4 + (‖v‖ ^ 2 + 4) * cubicTrace a b c v / 12) := by
  have h := ((shift_cubic a b c v).scale (1 / 4)).add
    (((((shift_relative_linear c v).scale ⟪a, b⟫).add
    ((shift_relative_linear a v).scale ⟪b, c⟫)).add
    ((shift_relative_linear b v).scale ⟪a, c⟫)).scale (1 / 12))
  refine h.congr ?_ ?_
  · intro w
    unfold cubicTrace
    ring
  · unfold cubicTrace
    ring

/-- The outgoing fourth-order mode retains five twelfths of its value. -/
theorem partner_quartic (a b v : Vel) :
    Gaussian (fun w => (5 * (‖v‖ ^ 2 + ‖w‖ ^ 2) / 24 - ⟪v, w⟫ / 6 - 7 / 4) *
      stress a b (v + w)) (5 / 12 * quartic a b v) := by
  have h := (((shift_stress a b v).scale (5 * ‖v‖ ^ 2 / 24 - 7 / 4)).add
    ((shift_energy_stress a b v).scale (5 / 24))).sub
    ((shift_linear_stress a b v).scale (1 / 6))
  refine h.congr ?_ ?_
  · intro w
    ring
  · unfold quartic C
    ring

end BoltzmannBlowup.Fluid.Expansion
