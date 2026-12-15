module

public import BoltzmannBlowup.Fluid.Classical.Exterior

/-!
# Backward flights in the inner cone

In §5 (`eq:control`) the loss of a spatial power per derivative is
compatible with the backward flight precisely on the complementary
region to the exterior estimate. The same geometry localises the two
velocity moments to bounded spatial sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S t s c : ℝ} {x v : Vel}

/-- At any time before `S`, the transported position controls the flight
speed, modulo a term depending on the current position. -/
theorem speed (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hc : 0 < c) (hgap : 2 * c ≤ (T-S)/ε)
    (x v : Vel) :
    2 * c * bracket v ≤ 2 * c + ‖Y ε T t x v‖ + ‖x‖ := by
  have hl : 2 * c ≤ (T-t)/ε := hgap.trans
    (div_le_div_of_nonneg_right (sub_le_sub_left ht.2 T) hε.le)
  have hn := norm_sub_le (Y ε T t x v) x
  have he : Y ε T t x v - x = ((T-t)/ε) • v := add_sub_cancel_left ..
  rw [he,norm_smul,Real.norm_of_nonneg ((by positivity : 0 ≤ 2*c).trans hl)] at hn
  linarith only [hn, mul_le_mul_of_nonneg_right hl (norm_nonneg v),
    mul_le_mul_of_nonneg_left (bracket_le v) (by positivity : 0 ≤ 2*c)]

/-- In the interior, one velocity bracket costs one spatial bracket. -/
theorem inside_velocity (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hc : 0 < c)
    (hgap : 2 * c ≤ (T-S)/ε) (hy : ‖Y ε T t x v‖ ≤ c * bracket v) :
    bracket v ≤ ((2 * c + 1) / c) * bracket x := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,add_mul,one_mul]
  linarith only [speed hε ht hc hgap x v,hy,norm_le_bracket x,
    le_mul_of_one_le_right (by positivity : 0 ≤ 2*c) (one_le_bracket x)]

/-- A common factor for propagation of spatial weights on backward flights. -/
def interiorFactor (ε S c : ℝ) := 1 + (S / ε) * ((2 * c + 1) / c)

/-- In the interior every point on the backward flight has comparable
spatial weight. -/
theorem inside_flight (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hc : 0 < c)
    (hgap : 2 * c ≤ (T-S)/ε) (hy : ‖Y ε T t x v‖ ≤ c * bracket v)
    (hs : s ∈ Icc 0 t) :
    bracket (freeX ε (s-t) x v) ≤ interiorFactor ε S c * bracket x := by
  have hv := (norm_le_bracket v).trans (inside_velocity hε ht hc hgap hy)
  have hS := ht.1.trans ht.2
  refine (Gain.bracket_triangle _ x).trans ?_
  rw [norm_sub_rev,freeX,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_nonpos (sub_nonpos.mpr hs.2),abs_of_pos hε]
  have hd := div_le_div_of_nonneg_right (show -(s-t) ≤ S by linarith [ht.2,hs.1]) hε.le
  exact (add_le_add (mul_le_mul hd hv (norm_nonneg _) (by positivity))
    le_rfl).trans_eq (by unfold interiorFactor; ring)

/-- At bounded positions, the transported bracket controls all velocities. -/
theorem local_velocity (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hc : 0 < c)
    (hgap : 2 * c ≤ (T-S)/ε) {R : ℝ} (hx : ‖x‖ ≤ R) (v : Vel) :
    bracket v ≤ ((2*c + 1 + |R|) / (2*c)) * bracket (Y ε T t x v) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),add_mul,add_mul,one_mul]
  have h := one_le_bracket (Y ε T t x v)
  linarith only [speed hε ht hc hgap x v, norm_le_bracket (Y ε T t x v),
    le_mul_of_one_le_right (by positivity : 0 ≤ 2*c) h,
    le_mul_of_one_le_right (abs_nonneg R) h, hx.trans (le_abs_self _)]

end BoltzmannBlowup.Fluid.Classical
