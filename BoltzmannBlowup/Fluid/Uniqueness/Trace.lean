module

public import BoltzmannBlowup.Fluid.Uniqueness.Basic

/-!
# From the strong trace to the uniqueness class

Sections 5–6, `eq:integrated` and the local continuation remark.
Joint measurability follows from the trace's characteristic identity
itself. In the initial position variable each trajectory is continuous,
and in phase space each slice is measurable. Two velocity moments
imply the required order-zero continuity.
The main declarations are `density_of_weighted` and `of_perturbation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Moments

namespace BoltzmannBlowup.Fluid.Uniqueness

variable {ε T U A B c δ : ℝ} {F G H : Gas} {bounded : Bool}

/-- A strong trace controls every fluctuation at order two. -/
theorem trace_bound (h : Trace ε U F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Bound 2 (F t - equilibrium) (phaseNorm 2 (F t - equilibrium)) := by
  obtain ⟨_,_,hb⟩ := h.bounded
  exact (hb t ht).exact_norm

/-- Each time slice of a strong trace is measurable. -/
theorem trace_slice (h : Trace ε U F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Measurable (Function.uncurry (F t)) := by
  have hm : Measurable (Function.uncurry equilibrium) := by
    unfold Function.uncurry equilibrium M
    fun_prop
  rw [← sub_add_cancel (F t) equilibrium]
  exact (trace_bound h ht).measurable.add hm

/-- The characteristic identity guarantees continuity of the trajectory
for every initial position and velocity. -/
theorem trace_line (hU : 0 ≤ U) (h : Trace ε U F) (y v : Vel) :
    ContinuousOn (fun t => F t (freeX ε t y v) v) (Icc 0 U) :=
  (continuousOn_const.add (Mild.primitive_continuous hU (h.flight y v))).congr
    (fun t ht => h.mild t ht y v)

/-- A strong trace admits a jointly measurable representative on the closed slab.
This argument requires no continuity assumption in the phase variables. -/
theorem trace_measurable (hU : 0 ≤ U) (h : Trace ε U F) : Joint (extend U F) := by
  let τ := fun t : ℝ => max 0 (min U t)
  have hc : Continuous τ := by unfold τ; fun_prop
  have hτ (t) : τ t ∈ Icc 0 U := ⟨le_max_left _ _,max_le hU (min_le_left _ _)⟩
  let Y := fun (t : ℝ) (z : Phase) => F (τ t) (freeX ε (τ t) z.1 z.2) z.2
  have hm : Measurable (Function.uncurry Y) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · exact fun z => (trace_line hU h z.1 z.2).comp_continuous hc hτ
    · intro t
      exact (trace_slice h (hτ t)).comp
        (show Measurable (fun z : Phase => (freeX ε (τ t) z.1 z.2,z.2)) by
          unfold freeX
          fun_prop)
  let p := fun z : ℝ × Phase => (z.1,freeX ε (-(τ z.1)) z.2.1 z.2.2,z.2.2)
  have hp : Measurable p := by unfold p freeX τ; fun_prop
  have he : (fun z : ℝ × Phase => extend U F z.1 z.2.1 z.2.2) = Function.uncurry Y ∘ p := by
    ext z
    simp only [Function.comp_apply,Function.uncurry,Y,p,Mild.freeX_add,add_neg_cancel,
      Mild.freeX_zero]
    rfl
  rw [Joint,he]
  exact hm.comp hp

/-- The trace fluctuation has finite unweighted phase mass. -/
theorem trace_fluctuation (h : Trace ε U F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Integrable (Function.uncurry (F t - equilibrium)) (volume.prod volume) := by
  have hb := (trace_bound h ht).lower (by norm_num : (0 : ℝ) ≤ 2)
  refine hb.integrable.mono' hb.measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by rw [phaseWeight_zero,Real.norm_eq_abs]; exact le_rfl

/-- Order-zero continuity is a direct consequence of the order-two trace. -/
theorem trace_continuous (h : Trace ε U F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    Tendsto (fun s => phaseNorm 0 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => phaseNorm_nonneg _ _) ?_ (h.continuous t ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := (trace_bound h hs).sub (trace_bound h ht)
  rw [sub_sub_sub_cancel_right] at hd
  exact (hd.exact_norm.lower (by norm_num : (0 : ℝ) ≤ 2)).le

/-- A nonnegative strong trace with any integrable density bound belongs
to the broad uniqueness class. -/
theorem of_trace {a : ℝ → ℝ} (hU : 0 ≤ U) (h : Trace ε U F)
    (hp : Nonnegative U F) (ha : DensityBound U F a) : Admissible ε U F :=
  ⟨trace_measurable hU h,hp,⟨a,ha⟩,fun _ ht => trace_fluctuation h ht,
    fun _ ht => trace_continuous h ht,
    ae_of_all _ fun z => h.flight z.1 z.2,
    fun t ht => ae_of_all _ fun z => h.mild t ht z.1 z.2⟩

/-- The envelope gives an integrable density bound even across the focusing time. -/
theorem density_of_weighted (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (h : Mild.Weighted ε T U B F) :
    ∃ a, DensityBound U F a := by
  obtain ⟨C,k⟩ := Mild.kernel_bounds hε hT hU
  refine ⟨fun t => B * (C * timeWeight T t),
    ((Gain.integrableOn_timeWeight T 0 U).const_mul C).const_mul B,?_⟩
  filter_upwards [Mild.ae_regularTimes T U] with t ht
  exact ae_of_all _ fun x => (le_abs_self _).trans (k.number hB h ht x).abs_le

/-- The constructed perturbation with its strong trace is admissible
for uniqueness, without an additional density hypothesis. -/
theorem of_perturbation (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U)
    (hU : U ≤ T + 1) (hB : 0 ≤ B)
    (hf : Mild.Perturbation ε T U B c δ bounded G H F) (h : Trace ε U F) :
    Admissible ε U F := by
  obtain ⟨a,ha⟩ := density_of_weighted hε hT hU hB hf.toSolution.weighted
  refine of_trace (hT.trans hTU) h ?_ ha
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ae_of_all _ fun x => ae_of_all _ fun v => (hf.positive t ht x v).le

end BoltzmannBlowup.Fluid.Uniqueness
