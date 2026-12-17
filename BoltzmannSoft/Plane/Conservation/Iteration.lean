module

public import BoltzmannSoft.Plane.Conservation.Source
public import BoltzmannSoft.Plane.Data.Moments
public import BoltzmannSoft.Plane.Mild.Equation

/-!
# Uniform second moments of the Picard iterates

In §2.2 the paper takes the supremum along each free line. Here we
bound it by the datum plus the gain integrated over the interval, dropping
the damping in (2.4), `eq:map`. We iterate the integral of this latter
source, so no measurability of an uncountable supremum is needed.
This extends the argument to the dimension-two remark.

Main declarations `GasBall.mildMap_loss_moment_bound`, `BoundedGainMoment.step` and
`picard_gain_moment`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

/-- Initial density weighted by `P₀`. -/
def weightedDatum (k : Kernel) (d : ℝ) (z : Vel × Vel) : ℝ :=
  momentWeight 0 z.1 z.2 * datum k d z.1 z.2

/-- Absolute integrability of the initial term in the recurrence. -/
theorem weightedDatum_integrable (k : Kernel) {d : ℝ} (hd : 0 < d) :
    Integrable (weightedDatum k d) (volume.prod volume) := by
  unfold weightedDatum
  simpa only [momentWeight, zero_smul, sub_zero] using initial_moments_integrable k hd

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- The integral of the frequency on a complete free line is at most
one half for the numerical smallness threshold. -/
theorem GasBall.loss_line_half (hf : GasBall k (2 * d) f) (hs : d ≤ SmallData.threshold k)
    (z : Vel × Vel) : lineAccumulation (solutionTimes k) (loss k f) z ≤ 1 / 2 := by
  have hb := hf.loss_line_bound_solutionTimes 0 z.1 z.2
  exact hb.trans (by linarith only [SmallData.threshold_smallness hs])

/-- Every point of the new iterate on a free line is bounded by a
single function of the initial point of the line. -/
theorem GasBall.mildMap_line_bound (hf : GasBall k (2 * d) f) (hd : 0 < d)
    (z : Vel × Vel) {t : ℝ} (ht : t ∈ solutionTimes k) :
    mildMap k d f t (flight 0 t z.1 z.2) z.2 ≤
      datum k d z.1 z.2 + lineAccumulation (solutionTimes k) (gain k f f) z := by
  rw [flight_from_zero, mildMap, ite_eq_left (show 0 ≤ t ∧ inTime k t from ht), free, add_sub_cancel_right]
  refine add_le_add (mul_le_of_le_one_left (datum_pos hd k _ _).le
    (hf.attenuation_le_global le_rfl _ _)) ?_
  have hp := hf.integratedGain_le_on t le_rfl (z.1 + t • z.2) z.2
  simp only [flight_characteristic] at hp
  refine hp.trans ?_
  simp only [lineAccumulation, flight_from_zero]
  have hi := hf.gain_line_integrable_solutionTimes 0 z.1 z.2
  simp only [flight_from_zero] at hi
  exact setIntegral_mono_set hi (ae_of_all _ (fun u => hf.gain_nonneg u _ _))
    (ae_of_all _ ht.2.subset)

/-- One step of the recurrence, before integration over initial
phase points. The line integral is small for the new iterate. -/
theorem GasBall.mildMap_loss_moment_bound (hf : GasBall k (2 * d) f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (z : Vel × Vel) :
    lineMoment momentWeight (solutionTimes k) (quadraticLoss k (mildMap k d f)) z ≤
      (1 / 2) * (weightedDatum k d z + lineMoment momentWeight (solutionTimes k) (gain k f f) z) := by
  let g := mildMap k d f
  let A := datum k d z.1 z.2 + lineAccumulation (solutionTimes k) (gain k f f) z
  have hn : 0 ≤ A :=
    add_nonneg (datum_pos hd k _ _).le (lineAccumulation_nonneg (solutionTimes k) hf.gain_nonneg z)
  have hg : GasBall k (2 * d) g := mildMap_ball k hd hs f hf
  have he : lineAccumulation (solutionTimes k) (quadraticLoss k g) z ≤
      A * lineAccumulation (solutionTimes k) (loss k g) z := by
    unfold lineAccumulation
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hg.loss_product_integrable_solutionTimes 0 z.1 z.2)
      ((hg.loss_line_integrable_solutionTimes 0 z.1 z.2).integrable.const_mul A) (solutionTimes_measurable k)
      (fun u hu => mul_le_mul_of_nonneg_right (hf.mildMap_line_bound hd z hu)
        (hg.loss_nonneg _ _ _))
  have hb := he.trans (mul_le_mul_of_nonneg_left (hg.loss_line_half hs z) hn)
  refine (mul_le_mul_of_nonneg_left hb (momentWeight_transport.nonneg 0 z.1 z.2)).trans_eq ?_
  unfold lineMoment weightedDatum A
  ring

/-- A uniform bound for the undamped, integrated gain suffices to
control every time on every characteristic of the next iterate. -/
def BoundedGainMoment (k : Kernel) (d : ℝ) (g : Gas) : Prop :=
  Integrable (lineMoment momentWeight (solutionTimes k) (gain k g g)) (volume.prod volume) ∧
    (∫ z, lineMoment momentWeight (solutionTimes k) (gain k g g) z ∂volume.prod volume) ≤
      ∫ z, weightedDatum k d z ∂volume.prod volume

/-- The weighted collision identity closes the moment bound from one
iteration to the next. -/
theorem BoundedGainMoment.step (hb : BoundedGainMoment k d f) (hf : GasBall k (2 * d) f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : BoundedGainMoment k d (mildMap k d f) := by
  have hg := mildMap_ball k hd hs f hf
  have hm := lineMoment_measurable momentWeight_transport (solutionTimes k) hg.quadraticLoss_measurable
  have hi := weightedDatum_integrable k hd
  have hj := (hi.add hb.1).const_mul (1 / 2 : ℝ)
  have hL : Integrable (lineMoment momentWeight (solutionTimes k) (quadraticLoss k (mildMap k d f)))
      (volume.prod volume) := by
    refine hj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (lineMoment_nonneg momentWeight_transport (solutionTimes k) hg.quadraticLoss_nonneg z)]
    exact hf.mildMap_loss_moment_bound hd hs z
  obtain ⟨hG,he⟩ := hg.line_gain_of_loss momentWeight_transport Subset.rfl hL
  refine ⟨hG, he.trans_le ((integral_mono hL hj (hf.mildMap_loss_moment_bound hd hs)).trans ?_)⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hi hb.1]
  linarith only [hb.2]

/-- The gain moment is bounded uniformly for all Picard iterates. -/
theorem picard_gain_moment (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) : BoundedGainMoment k d (picard (mildMap k d) n) := by
  induction n with
  | zero =>
    have hn : 0 ≤ ∫ z, weightedDatum k d z ∂volume.prod volume :=
      integral_nonneg fun _ => mul_nonneg (momentWeight_transport.nonneg _ _ _)
        (datum_pos hd k _ _).le
    unfold BoundedGainMoment lineMoment lineAccumulation
    simpa [picard, gain, gainTerm] using hn
  | succ n ih => exact ih.step (mildMap_picard_ball k hd hs n) hd hs

end BoltzmannSoft.Plane
