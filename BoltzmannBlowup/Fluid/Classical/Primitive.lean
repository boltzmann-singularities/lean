module

public import BoltzmannBlowup.Fluid.Classical.Collision
public import BoltzmannBlowup.Fluid.Mild.Transport

/-!
# Primitive of a rapid family

Section 5, `eq:control`. Pullback in any time-independent moving frame
commutes with the time integral. In particular this gives a formula for
all phase derivatives of the primitive.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Integration in time at a fixed phase point. -/
def primitive (F : Gas) : Gas := fun t x v => ∫ s in Icc 0 t, F s x v

/-- The pullback commutes with time integration. -/
theorem View.pull_primitive (a : View) (F : Gas) (t : ℝ) (v : Vel) :
    a.pull (Function.uncurry (primitive F t)) v =
      fun p => ∫ s in Icc 0 t, a.pull (Function.uncurry (F s)) v p := by
  funext p
  simp only [pull, Function.uncurry, primitive, integral_const_mul]

namespace Slab

variable {S t : ℝ} {F : Gas} (h : Slab S F)
include h

/-- Domination of all derivatives for time integration at fixed moving frame. -/
theorem time_dominated (ht : t ∈ Icc 0 S) (a : View) (v : Vel) :
    Dominated (volume.restrict (Icc 0 t))
      (fun s => a.pull (Function.uncurry (F s)) v) := by
  have hs : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ContDiff ℝ ∞ (a.pull (Function.uncurry (F s)) v) :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hst => a.smooth_pull (h.smooth s (hs hst)) v
  refine ⟨hd, jet_measurable hd (fun p => ?_), fun m p => ?_⟩
  · have hc : ContinuousOn (fun s => F s (a.point v p).1 (a.point v p).2) (Icc 0 t) :=
      h.continuous.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hst => ⟨hs hst,mem_univ _⟩)
    exact (continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Icc
  · obtain ⟨C,_,hc⟩ := h.pull_decay a (isCompact_closedBall p 1) m 0
    refine ⟨Metric.closedBall p 1, Metric.closedBall_mem_nhds p one_pos,
      fun _ => C, integrableOn_const measure_Icc_lt_top.ne, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hst
    intro y hy
    simpa only [pow_zero, inv_one, mul_one] using hc m le_rfl s (hs hst) y hy v

/-- Integrating a majorant controls the moving-frame derivatives of the primitive. -/
theorem time_bound (ht : t ∈ Icc 0 S) (a : View) (v : Vel) (m : ℕ)
    {b : ℝ → ℝ} (hb : IntegrableOn b (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, ‖iteratedFDeriv ℝ m (a.pull (Function.uncurry (F s)) v) 0‖ ≤ b s) :
    ‖iteratedFDeriv ℝ m (a.pull (Function.uncurry (primitive F t)) v) 0‖ ≤
      ∫ s in Icc 0 t, b s := by
  rw [View.pull_primitive]
  exact (h.time_dominated ht a v).bound m 0 hb
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => he s hs)

/-- Integration of a majorant for ordinary phase derivatives. -/
theorem time_jet_bound (ht : t ∈ Icc 0 S) (z : Phase) (m : ℕ)
    {b : ℝ → ℝ} (hb : IntegrableOn b (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, ‖jet m F s z‖ ≤ b s) :
    ‖jet m (primitive F) t z‖ ≤ ∫ s in Icc 0 t, b s := by
  have hh := h.time_bound ht (ordinary z.1) z.2 m hb (by
    intro s hs
    rw [ordinary_jet]
    exact he s hs)
  rw [ordinary_jet] at hh
  exact hh

/-- Time integration preserves rapid families. -/
theorem time_primitive : Slab S (primitive F) := by
  refine ⟨fun t ht => ?_, fun m k => ?_, ?_⟩
  · have hh := (h.time_dominated ht (ordinary 0) 0).contDiff
    rw [← View.pull_primitive, ordinary_pull] at hh
    simpa only [show ((0 : Vel), (0 : Vel)) = (0 : Phase) by rfl, zero_add] using hh
  · obtain ⟨A,hA,ha⟩ := h.bound m k
    refine ⟨A * |S|,by positivity,fun t ht z => ?_⟩
    have hp := pow_pos (bracket_pos z.2) k
    have he := h.time_jet_bound ht z m
      (integrableOn_const (C := A / bracket z.2 ^ k) measure_Icc_lt_top.ne) (by
        intro s hs
        rw [le_div_iff₀ hp, mul_comm]
        exact ha s ⟨hs.1,hs.2.trans ht.2⟩ z)
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left ht.1, smul_eq_mul] at he
    refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self _)) hA
  · obtain ⟨C,_,hc⟩ := h.bound 0 0
    refine Mild.continuousOn_primitive (T := S) (U := S)
      (f := fun p : ℝ × Phase => fun s => F s p.2.1 p.2.2)
      continuousOn_fst (fun _ hp => hp.1) ?_ (integrableOn_const (C := C) measure_Icc_lt_top.ne) ?_
    · exact h.continuous.comp (continuousOn_snd.prodMk continuousOn_fst.snd)
        (fun _ hp => ⟨hp.2.1,mem_univ _⟩)
    · intro p _ s hs
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        Function.uncurry] using hc s hs.1 p.2

end Slab
end BoltzmannBlowup.Fluid.Classical
