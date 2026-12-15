module

public import BoltzmannBlowup.Conservation.Limit
public import BoltzmannBlowup.Mild.Continuity

/-!
# The maximal moment on free characteristics

Section 2.3 defines `A_n` by taking the supremum over all nonnegative times before
integrating over the initial phase point. We recover this exact quantity
from the undamped gain bound for (2.5), `eq:map`. The supremum is Borel
by lower semicontinuity in the initial point. `picard_supremum_moment`
bounds all the iterates and `IsMildFixedPoint.supremum_moment` gives the
same estimate for their limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannBlowup

/-- Supremum over all nonnegative times on a free line, as a function of its initial point. -/
def lineSupremum (g : Gas) (z : Vel × Vel) : ℝ :=
  ⨆ t : Ici (0 : ℝ), g t (z.1 + (t : ℝ) • z.2) z.2

/-- Integrand defining `A_n` in §2.3, for an arbitrary gas. -/
def lineSupMoment (g : Gas) (z : Vel × Vel) : ℝ :=
  momentWeight 0 z.1 z.2 * lineSupremum g z

variable {k : Kernel} {d R : ℝ} {f : Gas}

private theorem lineSupremum_bdd (hf : GasBall k R f) (z : Vel × Vel) :
    BddAbove (range (fun t : Ici (0 : ℝ) => f t (z.1 + (t : ℝ) • z.2) z.2)) := by
  refine ⟨R, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact hf.le_radius _ _ _

/-- Every value along the free line is bounded by its supremum. -/
theorem GasBall.le_lineSupremum (hf : GasBall k R f) (z : Vel × Vel)
    {t : ℝ} (ht : 0 ≤ t) :
    f t (flight 0 t z.1 z.2) z.2 ≤ lineSupremum f z := by
  rw [flight_from_zero]
  exact le_ciSup (lineSupremum_bdd hf z) ⟨t,ht⟩

/-- Nonnegativity along the entire line implies a nonnegative supremum. -/
theorem GasBall.lineSupremum_nonneg (hf : GasBall k R f) (z : Vel × Vel) :
    0 ≤ lineSupremum f z :=
  (hf.nonneg 0 _ _).trans (hf.le_lineSupremum z le_rfl)

/-- Borel measurability of the integrand defining `A_n`. For each fixed
time the evaluation on free lines is continuous in the initial point. -/
theorem GasBall.lineSupMoment_measurable (hf : GasBall k R f) (hc : FutureContinuous f) :
    Measurable (lineSupMoment f) := by
  have hi (t : Ici (0 : ℝ)) :
      Continuous (fun z : Vel × Vel => f t (z.1 + (t : ℝ) • z.2) z.2) := by
    unfold FutureContinuous at hc
    exact hc.comp_continuous (show Continuous (fun z : Vel × Vel =>
      ((t : ℝ), z.1 + (t : ℝ) • z.2, z.2)) by fun_prop) (fun _ => ⟨t.2,mem_univ _⟩)
  have hm : Measurable (lineSupremum f) :=
    (lowerSemicontinuous_ciSup (lineSupremum_bdd hf)
      (fun t => (hi t).lowerSemicontinuous)).measurable
  have hw : Measurable (fun z : Vel × Vel => momentWeight 0 z.1 z.2) := by
    unfold momentWeight bracket
    fun_prop
  exact hw.mul hm

/-- Dropping the damping gives the first inequality of the moment
recurrence, before the integrated gain is rewritten as a loss. -/
theorem BoundedGainMoment.supremum_step (hb : BoundedGainMoment k d f)
    (hf : GasBall k (2 * d) f) (hc : FutureContinuous (mildMap k d f)) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    Integrable (lineSupMoment (mildMap k d f)) (volume.prod volume) ∧
      (∫ z, lineSupMoment (mildMap k d f) z ∂volume.prod volume) ≤
        (∫ z, weightedDatum k d z ∂volume.prod volume) +
        ∫ z, lineMoment momentWeight (Ici 0) (gain k f f) z ∂volume.prod volume := by
  have hg := mildMap_ball k hd hs f hf
  have hi := (weightedDatum_integrable k hd).add hb.1
  have hp (z : Vel × Vel) : lineSupMoment (mildMap k d f) z ≤
      weightedDatum k d z + lineMoment momentWeight (Ici 0) (gain k f f) z := by
    unfold lineSupMoment lineSupremum weightedDatum lineMoment
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (ciSup_le fun t => ?_) (momentWeight_transport.nonneg _ _ _)
    simpa only [flight_from_zero] using hf.mildMap_line_bound hd z t.2
  have hj : Integrable (lineSupMoment (mildMap k d f)) (volume.prod volume) := by
    refine hi.mono' (hg.lineSupMoment_measurable hc).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [lineSupMoment, Real.norm_of_nonneg (mul_nonneg (momentWeight_transport.nonneg _ _ _)
      (hg.lineSupremum_nonneg z))]
    exact hp z
  refine ⟨hj, (integral_mono hj hi hp).trans_eq ?_⟩
  exact integral_add (weightedDatum_integrable k hd) hb.1

/-- The loss integrated on a line costs at most the line constant
times the ball radius and the corresponding maximal moment. -/
theorem GasBall.line_loss_le_supremum (hf : GasBall k R f) (z : Vel × Vel) :
    lineMoment momentWeight (Ici 0) (quadraticLoss k f) z ≤
      SmallData.lineConstant * R * lineSupMoment f z := by
  have hl := hf.loss_line_bound_Ici 0 z.1 z.2
  have h : lineAccumulation (Ici 0) (quadraticLoss k f) z ≤
      lineSupremum f z * lineAccumulation (Ici 0) (loss k f) z := by
    unfold lineAccumulation
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf.loss_product_integrable_Ici 0 z.1 z.2)
      ((hf.loss_line_integrable_Ici 0 z.1 z.2).integrable.const_mul _) measurableSet_Ici
      (fun u hu => mul_le_mul_of_nonneg_right (hf.le_lineSupremum z hu) (hf.loss_nonneg _ _ _))
  have hu := h.trans (mul_le_mul_of_nonneg_left hl (hf.lineSupremum_nonneg z))
  refine (mul_le_mul_of_nonneg_left hu (momentWeight_transport.nonneg 0 z.1 z.2)).trans_eq ?_
  unfold lineSupMoment
  ring

private theorem lineSupMoment_zero (k : Kernel) (d : ℝ) :
    lineSupMoment (picard (mildMap k d) 0) = 0 := by
  funext z
  simp [picard, lineSupMoment, lineSupremum]

/-- The integrals defining `A_n` exist for all Picard iterates. -/
theorem picard_supremum_integrable (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (n : ℕ) :
    Integrable (lineSupMoment (picard (mildMap k d) n)) (volume.prod volume) := by
  cases n with
  | zero => rw [lineSupMoment_zero]; exact integrable_zero _ _ _
  | succ n => exact ((picard_gain_moment k hd hs n).supremum_step (mildMap_picard_ball k hd hs n)
      (mildMap_picard_continuous_global k hd hs (n + 1)) hd hs).1

/-- Both inequalities for `A_n` in §2.3. The middle integral is the
weighted spacetime loss in free coordinates, as in `lintegral_lineMoment`. -/
theorem picard_supremum_recurrence (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (n : ℕ) :
    let g := picard (mildMap k d) n
    let M := ∫ z, weightedDatum k d z ∂volume.prod volume
    let L := ∫ z, lineMoment momentWeight (Ici 0) (quadraticLoss k g) z ∂volume.prod volume
    (∫ z, lineSupMoment (mildMap k d g) z ∂volume.prod volume) ≤ M + L ∧
      M + L ≤ M + 2 * SmallData.lineConstant * d * ∫ z, lineSupMoment g z ∂volume.prod volume := by
  intro g M L
  have hg := mildMap_picard_ball k hd hs n
  have hb := picard_gain_moment k hd hs n
  have hj := (hb.supremum_step hg (mildMap_picard_continuous_global k hd hs (n + 1)) hd hs).2
  obtain ⟨hl,he⟩ := hg.line_loss_of_gain momentWeight_transport Subset.rfl hb.1
  have hi := (picard_supremum_integrable k hd hs n).const_mul (SmallData.lineConstant * (2 * d))
  refine ⟨hj.trans_eq (congrArg (M + ·) he.symm), add_le_add le_rfl ?_⟩
  refine (integral_mono hl hi hg.line_loss_le_supremum).trans_eq ?_
  rw [integral_const_mul, show SmallData.lineConstant * (2 * d) =
    2 * SmallData.lineConstant * d by ring]

/-- Uniform bound for the maximal moments `A_n` of all the iterates. -/
theorem picard_supremum_moment (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (n : ℕ) :
    (∫ z, lineSupMoment (picard (mildMap k d) n) z ∂volume.prod volume) ≤
      2 * ∫ z, weightedDatum k d z ∂volume.prod volume := by
  let A := fun i => ∫ z, lineSupMoment (picard (mildMap k d) i) z ∂volume.prod volume
  have hM : 0 ≤ ∫ z, weightedDatum k d z ∂volume.prod volume :=
    integral_nonneg fun _ => mul_nonneg (momentWeight_transport.nonneg _ _ _)
      (datum_pos hd k _ _).le
  refine SmallData.uniform_moments hd hs hM A ?_ ?_ n
  · simp [A, lineSupMoment_zero]
  · intro i
    obtain ⟨h₁,h₂⟩ := picard_supremum_recurrence k hd hs i
    exact h₁.trans h₂

/-- The same maximal-moment estimate holds for the limit on the full
interval of continuation, using Fatou's bound on its undamped gain. -/
theorem IsMildFixedPoint.supremum_moment (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    Integrable (lineSupMoment f) (volume.prod volume) ∧
      (∫ z, lineSupMoment f z ∂volume.prod volume) ≤
        2 * ∫ z, weightedDatum k d z ∂volume.prod volume := by
  have hb := hf.gain_moment hd hs
  have hc : FutureContinuous (mildMap k d f) := by
    rw [hf.2]
    exact hf.continuousOn_global hd hs
  have he := hb.supremum_step hf.1 hc hd hs
  rw [hf.2] at he
  exact ⟨he.1, he.2.trans (by rw [two_mul]; exact add_le_add le_rfl hb.2)⟩

end BoltzmannBlowup
