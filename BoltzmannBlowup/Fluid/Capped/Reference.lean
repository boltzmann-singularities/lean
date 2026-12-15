module

public import BoltzmannBlowup.Fluid.Capped.Iteration
public import BoltzmannBlowup.Fluid.Moments.Background

/-!
# The equilibrium and the deviation in the capped iteration

The homogeneous Maxwellian is a fixed point of the damped formula for
`eq:BE` with itself as initial value. The deviation from this spatially
homogeneous state is propagated in integrable phase-space norms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Moments (equilibrium)

variable {ε n A B U t : ℝ} {F : Gas} {d : Vel → Vel → ℝ}

/-- Maxwellian with no time or position dependence. -/
def reference : Gas := fun _ => equilibrium

/-- The reference solution is in the same bounded class as the iterates. -/
theorem Setup.reference_slab (h : Setup ε n A d) (U : ℝ) :
    Slab U (major A (growth ε n) U) reference := h.slab U 0

/-- The collision operator vanishes identically at equilibrium. -/
theorem equilibrium_zero (v : Vel) : Q M M v = 0 :=
  congrFun (congrFun Moments.collision_equilibrium 0) v

/-- The jump term acts on the Maxwellian by multiplication with the
constant frequency. -/
theorem jump_M (hm : Slice B M) (ε : ℝ) (hn : 0 < n) (v : Vel) :
    jump ε n M v = frequency ε n * M v := by
  rw [hm.jump_eq ε hn, equilibrium_zero, mul_zero, add_zero]

/-- The Maxwellian is a fixed point for the damped equation. -/
theorem respond_M (hm : Slice B M) (ε : ℝ) (hn : 0 < n) (ht : 0 ≤ t) :
    respond ε n equilibrium reference t = equilibrium := by
  funext x v
  simp only [respond, Mild.transportIntegral, forcing, reference, show ∀ x, equilibrium x = M from fun _ => rfl, jump_M hm ε hn]
  rw [← exp_primitive _ _ ht, exp_reverse]

/-- Damped formula for the deviation from the Maxwellian. -/
theorem Slab.respond_deviation (h : Slab U B F) (hm : Slab U B reference)
    (hε : 0 < ε) (hn : 0 < n) (ht : t ∈ Icc 0 U) (d : Vel → Vel → ℝ) :
    respond ε n d F t - equilibrium =
      fun x v => Real.exp (-(frequency ε n*t)) *
        ((d - equilibrium) (freeX ε (-t) x v) v +
        Mild.transportIntegral ε (forcing ε n F - forcing ε n reference) t x v) := by
  rw [Moments.transport_sub (h.forcing_source hε hn) (hm.forcing_source hε hn) ht]
  funext x v
  conv_lhs => rw [Pi.sub_apply, ← respond_M (hm.slice t ht 0) ε hn ht.1]
  simp only [respond, Pi.sub_apply]
  ring

/-- Magnitude of the damped jump deviation before integration. -/
theorem forcing_abs (ε n : ℝ) (F G : Gas) (t : ℝ) (x v : Vel) :
    |(forcing ε n F - forcing ε n G) t x v| = Real.exp (frequency ε n*t) *
      |jump ε n (F t x) v - jump ε n (G t x) v| := by
  simp only [Pi.sub_apply, forcing, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- The cap factor decreases the absolute collision deviation.
This comparison uses no spatial assumptions. -/
theorem Slice.jump_deviation {x : Vel} (h : Slice B (F t x)) (hm : Slice B M)
    (ε : ℝ) (hn : 0 < n) (v : Vel) :
    |jump ε n (F t x) v - jump ε n M v| ≤
      |frequency ε n * (F t x v - M v)| +
      |Mild.signed ε F t x v - Mild.signed ε reference t x v| := by
  rw [h.jump_eq ε hn, jump_M hm ε hn, add_sub_right_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  change _ ≤ |(ε ^ 2)⁻¹ * Q (F t x) (F t x) v - (ε ^ 2)⁻¹ * Q M M v|
  rw [equilibrium_zero, mul_zero, sub_zero, mul_comm _ (factor _ _), mul_assoc, abs_mul,
    abs_of_pos (factor_pos hn h.mass_nonneg)]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor_le hn h.mass_nonneg)

end BoltzmannBlowup.Fluid.Capped
