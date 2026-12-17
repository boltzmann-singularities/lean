module

public import BoltzmannSoft.Plane.Conservation.Limit

/-!
# Integration of the weighted equation in §2.2

The gain moment bound derived from (2.4), `eq:map`, justifies integrating
(1.1), `eq:be`, separately for both signs of the source. Testing
the integrated equation against a freely transported collision invariant
yields an equality at every time in the interval.
This extends the argument to the dimension-two remark.

Main declarations `IsMildFixedPoint.test_gain_integrable`, `IsMildFixedPoint.test_equation`
and `IsMildFixedPoint.conserve_invariant`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

variable {k : Kernel} {d t C : ℝ} {f W : Gas}

/-- A dominated nonnegative test function has a finite initial integral. -/
theorem TransportInvariant.datum_integrable (hW : TransportInvariant W) (k : Kernel)
    (hd : 0 < d) (hb : ∀ x v, W 0 x v ≤ C * momentWeight 0 x v) :
    Integrable (fun z : Vel × Vel => W 0 z.1 z.2 * datum k d z.1 z.2) (volume.prod volume) := by
  have hw := hW.measurable
  unfold BorelGas at hw
  have hm : Measurable (fun z : Vel × Vel => W 0 z.1 z.2 * datum k d z.1 z.2) :=
    (hw.comp (show Measurable (fun z : Vel × Vel => ((0 : ℝ),z)) by fun_prop)).mul
      (show Measurable (fun z : Vel × Vel => datum k d z.1 z.2) by
        unfold datum width profile bracket; fun_prop)
  refine ((weightedDatum_integrable k hd).const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW.nonneg _ _ _) (datum_pos hd k _ _).le)]
  exact (mul_le_mul_of_nonneg_right (hb _ _) (datum_pos hd k _ _).le).trans_eq (mul_assoc _ _ _)

/-- Any dominated transported invariant has finite integrated gain,
over any subset of the forward time interval. -/
theorem IsMildFixedPoint.test_gain_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    {I : Set ℝ} (hI : I ⊆ solutionTimes k) (hW : TransportInvariant W)
    (hb : ∀ x v, W 0 x v ≤ C * momentWeight 0 x v) :
    Integrable (lineMoment W I (gain k f f)) (volume.prod volume) := by
  have hm := lineMoment_measurable hW I hf.1.gain_measurable
  refine ((hf.gain_moment hd hs).1.const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lineMoment_nonneg hW I hf.1.gain_nonneg z)]
  have hle : lineAccumulation I (gain k f f) z ≤ lineAccumulation (solutionTimes k) (gain k f f) z :=
    setIntegral_mono_set (hf.1.gain_line_integrable_solutionTimes 0 z.1 z.2)
      (ae_of_all _ (fun u => hf.1.gain_nonneg u _ _))
      (ae_of_all _ hI)
  have hw := hb z.1 z.2
  exact (mul_le_mul hw hle (lineAccumulation_nonneg I hf.1.gain_nonneg z)
    ((hW.nonneg _ _ _).trans hw)).trans_eq (mul_assoc _ _ _)

/-- Multiply the integrated equation by a constant-on-lines weight,
splitting the two source integrals using their absolute integrability. -/
theorem IsMildFixedPoint.test_equation (hf : IsMildFixedPoint k d f)
    (ht : 0 ≤ t) (hT : inTime k t) (hW : TransportInvariant W) (z : Vel × Vel) :
    W t (z.1 + t • z.2) z.2 * f t (z.1 + t • z.2) z.2 =
      W 0 z.1 z.2 * datum k d z.1 z.2 +
      (lineMoment W (Icc 0 t) (gain k f f) z - lineMoment W (Icc 0 t) (quadraticLoss k f) z) := by
  rw [hW.transported, hf.equation_initial_global ht z.1 z.2 hT,
    integral_sub (hf.gain_integrable_on t z.1 z.2)
      (hf.loss_integrable_on t z.1 z.2), mul_add, mul_sub]
  simp only [lineMoment, lineAccumulation, flight_from_zero, quadraticLoss]

/-- The fixed point preserves any nonnegative freely transported
collision invariant with a quadratic bound at time zero. -/
theorem IsMildFixedPoint.conserve_invariant (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t)
    (hW : TransportInvariant W) (hb : ∀ x v, W 0 x v ≤ C * momentWeight 0 x v) :
    Integrable (fun z : Vel × Vel => W t z.1 z.2 * f t z.1 z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, W t z.1 z.2 * f t z.1 z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, W 0 z.1 z.2 * datum k d z.1 z.2 ∂volume.prod volume := by
  have hi := hW.datum_integrable k hd hb
  have hg := hf.test_gain_integrable hd hs (I := Icc 0 t) hT.subset hW hb
  obtain ⟨hl,he⟩ := hf.1.line_loss_of_gain hW hT.subset hg
  let F := fun z : Vel × Vel => W t z.1 z.2 * f t z.1 z.2
  constructor
  · apply ((measurePreserving_flight_shear t).integrable_comp_emb
      (flightShear t).measurableEmbedding (g := F)).mp
    exact (hi.add (hg.sub hl)).congr (Eventually.of_forall fun z => (hf.test_equation ht hT hW z).symm)
  · change (∫ z, F z ∂volume.prod volume) = _
    rw [← integral_flight_shear t F]
    simp only [F, hf.test_equation ht hT hW]
    rw [integral_add hi (hg.sub' hl), integral_sub hg hl, he, sub_self, add_zero]

end BoltzmannSoft.Plane
