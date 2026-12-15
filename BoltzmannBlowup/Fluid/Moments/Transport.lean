module

public import BoltzmannBlowup.Fluid.Moments.Difference
public import BoltzmannBlowup.Fluid.Mild.Source

/-!
# Free transport and time integrals of moment bounds

We use the full closed slab in §5 (`eq:integrated`). A source is
continuous away from the focusing time. An arbitrary value there
does not affect the spacetime integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U t s A B C j : ℝ} {F G S R : Gas}

/-- Free flights preserve the phase norm with any velocity weight. -/
theorem Bound.flight {f : Vel → Vel → ℝ} (hf : Bound j f A) (ε s : ℝ) :
    Bound j (fun x v => f (freeX ε s x v) v) A :=
  hf.pull (p := fun z => freeX ε s z.1 z.2) (measurePreserving_flight_shear (s / ε))

/-- Extend a source continuously on the regular times to a measurable
representative on spacetime. -/
theorem source_rep (hS : Mild.Source T U S) :
    ∃ R : Gas, Joint R ∧ ∀ t ∈ Mild.regularTimes T U, R t = S t := by
  classical
  let E := Mild.regularTimes T U ×ˢ (univ : Set Phase)
  have hE : MeasurableSet E :=
    (measurableSet_Icc.inter (measurableSet_singleton T).compl).prod MeasurableSet.univ
  let r := E.piecewise (fun z : ℝ × Phase => S z.1 z.2.1 z.2.2) (fun _ => 0)
  have hr : Measurable r :=
    ContinuousOn.measurable_piecewise hS.joint continuousOn_const hE
  refine ⟨fun t x v => r (t,x,v), hr, fun t ht => ?_⟩
  funext x v
  exact piecewise_eq_of_mem _ _ _ (show (t,x,v) ∈ E from ⟨ht,trivial⟩)

/-- The spacetime representative of a source is measurable almost everywhere. -/
theorem source_meas (hS : Mild.Source T U S) :
    AEStronglyMeasurable (fun p : ℝ × Phase => S p.1 p.2.1 p.2.2)
      ((volume.restrict (Icc 0 U)).prod (volume.prod volume)) := by
  obtain ⟨R,hR,he⟩ := source_rep hS
  refine (Measurable.aestronglyMeasurable hR).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Mild.ae_regularTimes T U)] with z hz
  exact congrFun (congrFun (he z.1 hz) z.2.1) z.2.2

/-- Integration along characteristics costs only the integral of the
phase estimate at each time. -/
theorem Bound.transport {M : ℝ → ℝ} (hS : Mild.Source T U S)
    (ht : t ∈ Icc 0 U) (hi : IntegrableOn M (Icc 0 t))
    (hb : ∀ s ∈ Mild.regularTimes T t, Bound j (S s) (M s)) (ε : ℝ) :
    Bound j (Mild.transportIntegral ε S t) (∫ s in Icc 0 t, M s) := by
  obtain ⟨R,hR,he⟩ := source_rep hS
  let f (s : ℝ) (x v : Vel) := R s (freeX ε (s-t) x v) v
  have hm : Measurable (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) :=
    hR.eval measurable_fst (by unfold freeX; fun_prop) measurable_snd.snd
  have he' (s) (hs : s ∈ Mild.regularTimes T t) : R s = S s :=
    he s ⟨Icc_subset_Icc le_rfl ht.2 hs.1, hs.2⟩
  have h : Mild.transportIntegral ε S t = fun x v => ∫ s in Icc 0 t, f s x v := by
    funext x v
    refine integral_congr_ae ?_
    filter_upwards [Mild.ae_regularTimes T t] with s hs
    simp only [f, he' s hs]
  rw [h]
  apply average hm hi
  filter_upwards [Mild.ae_regularTimes T t] with s hs
  unfold f
  rw [he' s hs]
  exact (hb s hs).flight ε (s-t)

/-- Subtract two sources before or after integration along trajectories. -/
theorem transport_sub (hS : Mild.Source T U S) (hR : Mild.Source T U R)
    (ht : t ∈ Icc 0 U) (ε : ℝ) :
    Mild.transportIntegral ε (S - R) t =
      Mild.transportIntegral ε S t - Mild.transportIntegral ε R t := by
  funext x v
  have hi (X : Gas) (hX : Mild.Source T U X) :
      IntegrableOn (fun s => X s (freeX ε (s - t) x v) v) (Icc 0 t) := by
    have h := (hX.integrable ε (freeX ε (-t) x v) v).mono_set (Icc_subset_Icc le_rfl ht.2)
    simpa only [Mild.freeX_add, sub_eq_add_neg] using h
  exact integral_sub (hi S hS) (hi R hR)

/-- Evaluation of the mild equation from a terminal phase point. -/
theorem solution_backward (hF : Mild.Solution ε T U B F) (ht : t ∈ Icc 0 U) (x v : Vel) :
    F t x v = F 0 (freeX ε (-t) x v) v +
      Mild.transportIntegral ε (Mild.signed ε F) t x v := by
  have h := hF.mild t ht (freeX ε (-t) x v) v
  simpa only [Mild.freeX_add, add_neg_cancel, Mild.freeX_zero, Mild.transportIntegral,
    Mild.signed, sub_eq_add_neg] using h

/-- The difference of two mild solutions satisfies its own signed
integral equation, with all terms at the same spatial point. -/
theorem solution_sub (hK : Mild.KernelBounds ε T U C) (hε : 0 < ε) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : Mild.Solution ε T U A F) (hG : Mild.Solution ε T U B G)
    (ht : t ∈ Icc 0 U) (x v : Vel) :
    (F - G) t x v = (F - G) 0 (freeX ε (-t) x v) v +
      Mild.transportIntegral ε (Mild.signed ε F - Mild.signed ε G) t x v := by
  rw [transport_sub (hK.signed_source hε hA hF.weighted)
    (hK.signed_source hε hB hG.weighted) ht]
  simp only [Pi.sub_apply]
  rw [solution_backward hF ht, solution_backward hG ht]
  ring

/-- Uniform local mass of any gas with the transported envelope. -/
theorem weighted_mass (hK : Mild.KernelBounds ε T U C)
    (hA : 0 ≤ A) (hF : Mild.Weighted ε T U A F)
    (ht : t ∈ Mild.regularTimes T U) (x : Vel) :
    VBound 0 (F t x) (A * (C * timeWeight T t)) := by
  have h := hK.number hA hF ht x
  have hm := hF.joint.measurable ht.1 x
  exact VBound.zero hm (h.integrable hm) h.integral_abs_le

/-- Moment estimate on a difference of signed sources in transport time. -/
theorem signed_difference (hK : Mild.KernelBounds ε T U C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : Mild.Weighted ε T U A F) (hG : Mild.Joint (Icc 0 U) G)
    (ht : t ∈ Mild.regularTimes T U) (hg : ∀ x, VBound 2 (G t x) B)
    {D : ℝ} (hL : Bound 2 (F t - G t) D) :
    Bound 2 ((Mild.signed ε F - Mild.signed ε G) t)
      (((ε ^ 2)⁻¹ * (4 * (A * C + 2 * B))) * timeWeight T t * D) := by
  have h := hL.perturb (hF.joint.phase ht.1).measurable (hG.phase ht.1).measurable
    (weighted_mass hK hA hF ht) hg zero_le_two le_rfl
  have he : (Mild.signed ε F - Mild.signed ε G) t =
      fun x v => (ε ^ 2)⁻¹ * (collision (F t) (F t) - collision (G t) (G t)) x v := by
    funext x v
    simp only [Pi.sub_apply, Mild.signed, collision, mul_sub]
  rw [he]
  refine (h.scale _).widen ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
  have hl := mul_le_mul_of_nonneg_left (Gain.timeWeight_one ht.2) hB
  have hp := hL.nonneg
  have hl' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hp)
    (inv_nonneg.mpr (sq_nonneg ε))
  linarith only [hl']

end BoltzmannBlowup.Fluid.Moments
