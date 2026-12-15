module

public import BoltzmannBlowup.Fluid.Classical.Rapid

/-!
# Differentiation of the collision integrals

Section 5, `eq:control`. Rapid velocity decay gives a local majorant
for derivatives of each pullback to arbitrary order. The formula at the
identity is estimated separately, to use bounds uniform in the truncation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Pair integrand with a moving frame parameter. -/
def View.product (a : View) (d : Bool) (f : Phase → ℝ) (v : Vel) (p : CollisionSpace)
    (q : Phase) : ℝ := term d (fun w => a.pull f w q) v p

/-- Pair integral with the same parameter. -/
def View.average (a : View) (d : Bool) (f : Phase → ℝ) (v : Vel) (q : Phase) : ℝ :=
  pair d (fun w => a.pull f w q) v

/-- Smoothness of the product at each collision. -/
theorem View.product_smooth (a : View) (d : Bool) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Vel) (p : CollisionSpace) : ContDiff ℝ ∞ (a.product d f v p) :=
  (a.smooth_pull hf _).mul (a.smooth_pull hf _)

/-- Leibniz estimate for the product, with a majorant for the input jets. -/
theorem View.product_bound (a : View) (d : Bool) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Vel) (p : CollisionSpace) (m k : ℕ) (q : Phase) {C : ℝ}
    (h : ∀ i ≤ m, ∀ w, ‖iteratedFDeriv ℝ i (a.pull f w) q‖ ≤ C * (bracket w ^ (k+4))⁻¹) :
    ‖iteratedFDeriv ℝ m (a.product d f v p) q‖ ≤
      2 ^ m * C ^ 2 * (bracket v ^ k)⁻¹ * tail p := by
  refine (product_bound' (a.smooth_pull hf (first d v p)) (a.smooth_pull hf (second d v p))
    m q (fun i hi => h i hi _) (fun i hi => h i hi _)).trans ?_
  rw [mul_mul_mul_comm C _ C, ← sq, ← mul_assoc, mul_assoc _ _ (tail p)]
  exact mul_le_mul_of_nonneg_left (inverse_product d v p k) (by positivity)

namespace Slab

variable {S t : ℝ} {F : Gas} (h : Slab S F)
include h

/-- Every moving pair integral for a fixed smooth approximation can be
differentiated to all orders. -/
theorem dominated (ht : t ∈ Icc 0 S) (a : View) (d : Bool) (v : Vel) :
    Dominated collisionMeasure (a.product d (Function.uncurry (F t)) v) := by
  have hd := ae_of_all collisionMeasure (a.product_smooth d (h.smooth t ht) v)
  refine ⟨hd, jet_measurable hd (fun q =>
    (continuous_term (a.continuous_pull (h.smooth t ht).continuous q) d v).aestronglyMeasurable),
    fun m q => ?_⟩
  obtain ⟨C,_,hc⟩ := h.pull_decay a (isCompact_closedBall q 1) m 4
  refine ⟨Metric.closedBall q 1, Metric.closedBall_mem_nhds q one_pos,
    fun p => 2 ^ m * C ^ 2 * tail p, tail_integrable.const_mul _, ae_of_all _ fun p y hy => ?_⟩
  simpa only [pow_zero, inv_one, mul_one] using
    a.product_bound d (h.smooth t ht) v p m 0 y (C := C) (fun i hi => hc i hi t ht y hy)

/-- Smoothness of each moving pair integral. -/
theorem average_smooth (ht : t ∈ Icc 0 S) (a : View) (d : Bool) (v : Vel) :
    ContDiff ℝ ∞ (a.average d (Function.uncurry (F t)) v) :=
  (h.dominated ht a d v).contDiff

/-- Differentiation under the collision integral in a moving frame. -/
theorem average_formula (ht : t ∈ Icc 0 S) (a : View) (d : Bool) (v : Vel)
    (m : ℕ) (q : Phase) :
    iteratedFDeriv ℝ m (a.average d (Function.uncurry (F t)) v) q =
      ∫ p, iteratedFDeriv ℝ m (a.product d (Function.uncurry (F t)) v p) q ∂collisionMeasure :=
  congrFun ((h.dominated ht a d v).formula m) q

/-- Estimate of the norm of the derivative by an integrable majorant. -/
theorem average_bound (ht : t ∈ Icc 0 S) (a : View) (d : Bool) (v : Vel)
    (m : ℕ) {b : CollisionSpace → ℝ} (hb : Integrable b collisionMeasure)
    (he : ∀ p, ‖iteratedFDeriv ℝ m (a.product d (Function.uncurry (F t)) v p) 0‖ ≤ b p) :
    ‖iteratedFDeriv ℝ m (a.average d (Function.uncurry (F t)) v) 0‖ ≤
      ∫ p, b p ∂collisionMeasure :=
  (h.dominated ht a d v).bound m 0 hb (ae_of_all _ he)

end Slab
end BoltzmannBlowup.Fluid.Classical
