module

public import BoltzmannBlowup.Fluid.Classical.Terms
public import BoltzmannBlowup.Fluid.Classical.Slab

/-!
# Rapid decay after applying the collision operator

The first step in §5, `eq:control`, justifying arbitrary phase
differentiation at every finite stage. The proof never differentiates the
norm at zero relative velocity. Instead both inputs undergo the same
translation, with a fixed relative collision configuration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- The diagonal collision operator on gases. -/
def source (F : Gas) : Gas := fun t x => Q (F t x) (F t x)

namespace Slab

variable {S t : ℝ} {F : Gas} (h : Slab S F)
include h

private theorem bound_product (d : Bool) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ x v p,
      ‖iteratedFDeriv ℝ m ((ordinary x).product d (Function.uncurry (F t)) v p) 0‖ ≤
        C * (bracket v ^ k)⁻¹ * tail p := by
  obtain ⟨A,hA,ha⟩ := h.finite_bound m (k+4)
  refine ⟨2 ^ m * A ^ 2, by positivity, fun t ht x v p => ?_⟩
  apply (ordinary x).product_bound d (h.smooth t ht)
  intro i hi w
  rw [ordinary_jet, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (bracket_pos w) _), mul_comm]
  exact ha i hi t ht (x,w)

private theorem pair_continuous (d : Bool) :
    ContinuousOn (fun z : ℝ × Phase => pair d (F z.1 z.2.1) z.2.2) (Icc 0 S ×ˢ univ) := by
  obtain ⟨C,_,hc⟩ := h.bound_product d 0 0
  refine continuousOn_of_dominated
    (F := fun z : ℝ × Phase => term d (F z.1 z.2.1) z.2.2)
    (μ := collisionMeasure) (bound := fun p => C * tail p)
    (fun z hz => ?_) (fun z hz => ?_) (tail_integrable.const_mul _) (ae_of_all _ fun p => ?_)
  · have hf : Continuous (F z.1 z.2.1) :=
      (h.smooth z.1 hz.1).continuous.comp (continuous_const.prodMk continuous_id)
    exact (continuous_term hf d _).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    have he := hc z.1 hz.1 z.2.1 z.2.2 p
    simpa only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one,
      View.product, View.pull_zero, ordinary, Prod.fst_zero, add_zero, Function.uncurry] using he
  · have hu : Continuous (fun z : ℝ × Phase => first d z.2.2 p) :=
      (continuous_first d).comp (continuous_snd.snd.prodMk continuous_const)
    have hw : Continuous (fun z : ℝ × Phase => second d z.2.2 p) :=
      (continuous_second d).comp (continuous_snd.snd.prodMk continuous_const)
    have hj {u : ℝ × Phase → Vel} (hu' : Continuous u) :
        ContinuousOn (fun z : ℝ × Phase => F z.1 z.2.1 (u z)) (Icc 0 S ×ˢ univ) :=
      h.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk hu')).continuousOn
        (fun _ hz => ⟨hz.1,mem_univ _⟩)
    exact (hj hu).mul (hj hw)

/-- Smoothness and all velocity bounds for a single pair integral. -/
theorem paired (d : Bool) : Slab S (fun t x => pair d (F t x)) := by
  refine ⟨fun t ht => ?_, fun m k => ?_, h.pair_continuous d⟩
  · have hs := h.average_smooth ht (ordinary 0) d 0
    have he : (ordinary 0).average d (Function.uncurry (F t)) 0 =
        Function.uncurry (fun x => pair d (F t x)) := by
      refine ((ordinary 0).pull_pair d (Function.uncurry (F t)) 0).symm.trans ?_
      rw [ordinary_pull]
      funext z
      rw [show ((0 : Vel), (0 : Vel)) = (0 : Phase) by rfl, zero_add]
      rfl
    rwa [he] at hs
  obtain ⟨C,hC,hc⟩ := h.bound_product d m k
  let J := ∫ p, tail p ∂collisionMeasure
  have hJ : 0 ≤ J := integral_nonneg (fun p => inv_nonneg.mpr (by positivity))
  refine ⟨C * J, by positivity, fun t ht z => ?_⟩
  have he := h.average_bound ht (ordinary z.1) d z.2 m
    (tail_integrable.const_mul (C * (bracket z.2 ^ k)⁻¹)) (hc t ht z.1 z.2)
  have hp := bracket_pos z.2
  change bracket z.2 ^ k * ‖iteratedFDeriv ℝ m
    (fun y : Phase => pair d (fun w => Function.uncurry (F t) (y.1,w)) y.2) (z.1,z.2)‖ ≤ _
  rw [← ordinary_jet, View.pull_pair]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le _)).trans_eq ?_
  rw [integral_const_mul]
  unfold J
  field_simp

/-- The collision operator preserves rapid, smooth families. -/
theorem collision : Slab S (source F) := by
  have he : source F = (fun t x => pair true (F t x)) - (fun t x => pair false (F t x)) := by
    funext t x v
    exact Classical.collision _ _
  rw [he]
  exact (h.paired true).sub (h.paired false)

end Slab
end BoltzmannBlowup.Fluid.Classical
