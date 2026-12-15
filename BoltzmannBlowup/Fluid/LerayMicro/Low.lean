module

public import BoltzmannBlowup.Fluid.LerayMicro.Jump
public import BoltzmannBlowup.Fluid.LerayMicro.Projection

/-!
# The low part of the microscopic energy

In Remark 4 (`sec:conclude`) the spectral gap controls the local
microscopic energy by ε² times the collision production and ε² times
the square of the local density. Keeping the low fraction absorbs
one factor in the latter product into the small threshold τ.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- The velocity spectral estimate with a specified constant. -/
def Gap (K : ℝ) : Prop := ∀ {f : Vel → ℝ}, Measurable f → MemLp f 2 volume →
  (∫ v, (f v - Spectral.P f v)^2) ≤ K * ∫ p, Spectral.jump f p ^ 2 ∂collisionVolume

variable {ε τ U K C : ℝ} {F : Gas}

/-- The low microscopic estimate at a time and position. -/
theorem low_fibre (hk : Gap K) (hK : 0 < K) (hε : 0 < ε) (hτ : 0 < τ)
    {z : ST} (hn : ∀ᵐ v, 0 ≤ F z.1 z.2 v)
    (hh : SquareBound volume (fluct ε F z.1 z.2) (density (fluct ε F) z))
    (hr : Integrable (fun p => collisionMass ε F (z,p)) collisionVolume) :
    (∫ v, low ε τ (fluct ε F) (z,v)) ≤
      (K*2) * (ε^2 * production ε F z + (4*τ) * density (fluct ε F) z) := by
  let H := fluct ε F
  let d := density H z
  let r := production ε F z
  let a := 1 - fraction ε τ H z
  have ha : 0 ≤ a := sub_nonneg.mpr (fraction_bounds hτ ε H z).2.1
  have ha' : a ≤ 1 := sub_le_self _ (fraction_bounds hτ ε H z).1
  have hd : 0 ≤ d := density_nonneg H z
  have h₁ : a * (ε^2 * r) ≤ ε^2 * r :=
    mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (production_nonneg ..)) ha'
  have h₂ : a * (ε^2 * d) * d ≤ τ * d :=
    mul_le_mul_of_nonneg_right (low_density hτ ε H z) hd
  have hb : density (residual H) z ≤ K * (ε^2 * (2 * (r + 4 * d^2))) :=
    (hk hh.meas hh.memLp).trans
      (mul_le_mul_of_nonneg_left (jump_estimate hε hn hh hr) hK.le)
  simp only [low,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb ha).trans ?_
  calc
    _ = (K*2) * (a * (ε^2*r) + 4 * (a * (ε^2*d) * d)) := by ring
    _ ≤ (K*2) * (ε^2*r + (4*τ)*d) := by
      rw [mul_assoc (4:ℝ) τ d]
      exact mul_le_mul_of_nonneg_left
        (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by positivity)

/-- Global quantitative estimate for the part where the local energy
does not concentrate. -/
theorem Data.low_estimate (h : Data ε U C F) (hk : Gap K) (hK : 0 < K)
    (hτ : 0 < τ) :
    (∫ p, low ε τ (fluct ε F) p ∂full U) ≤
      (K*2) * (ε^2*C + (4*τ)*(U*C)) := by
  have hi := h.control.low_int h.ordered hτ ε
  obtain ⟨hj,hd⟩ := h.control.density_slab h.ordered
  obtain ⟨hl,hr⟩ := h.production_int
  have hm := (hl.const_mul (ε^2)).add (hj.const_mul (4*τ))
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (hm.const_mul (K*2)) ?_).trans ?_
  · filter_upwards [Measure.ae_ae_of_ae_prod h.nonnegative,h.control.fibres h.ordered,
      h.collision.1.prod_right_ae] with z hn hh hc
    exact low_fibre hk hK h.positive hτ hn hh hc
  · rw [integral_const_mul,integral_add' (hl.const_mul _) (hj.const_mul _),
      integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity)

end BoltzmannBlowup.Fluid.LerayMicro
