module

public import BoltzmannSoft.Plane.Conservation.Iteration
public import BoltzmannSoft.Plane.Mild.General
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The gain moment at the fixed point

For §2.2, the contraction underlying (2.4), `eq:map`, gives pointwise
convergence of the gain accumulated over the continuation interval.
We apply Fatou to the undamped gain moment, which also gives an
integrable majorant for the supremum in (2.7), `eq:sup`.
This extends the argument to the dimension-two remark.

Main declarations `IsMildFixedPoint.picard_gain_limit`,
`IsMildFixedPoint.gain_moment` and `IsMildFixedPoint.supremum_majorant`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannSoft.Plane

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- The integrated undamped gain converges on every forward characteristic. -/
theorem IsMildFixedPoint.picard_gain_limit (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (z : Vel × Vel) :
    Tendsto (fun n => lineAccumulation (solutionTimes k)
      (gain k (picard (mildMap k d) n) (picard (mildMap k d) n)) z)
      atTop (𝓝 (lineAccumulation (solutionTimes k) (gain k f f) z)) := by
  let D := fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n
  let F := fun n : ℕ => picard (mildMap k d) n
  let C := SmallData.lineConstant k * (2 * d + 2 * d)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 * d)
  have hC : Tendsto (fun n => C * D n * envelope k 0 z.1 z.2) atTop (𝓝 0) := by
    simpa using (hD.const_mul C).mul_const (envelope k 0 z.1 z.2)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hC)
  intro n
  have hn : GasBall k (2 * d) (F n) := mildMap_picard_ball k hd hs n
  have hi := hn.gain_line_integrable_solutionTimes 0 z.1 z.2
  have hj := hf.1.gain_line_integrable_solutionTimes 0 z.1 z.2
  rw [Real.dist_eq, lineAccumulation, lineAccumulation, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hint := (hi.integrable.sub hj.integrable).abs
  refine (solutionTimes_integral_of_Icc k (fun u => abs_nonneg
    (gain k (F n) (F n) u (flight 0 u z.1 z.2) z.2 -
      gain k f f u (flight 0 u z.1 z.2) z.2)) ?_).2
  intro T hT
  refine ⟨IntegrableOn.mono_set hint hT.subset, ?_⟩
  have he := integrated_gain_diff_on T k hn.1 hf.1.1 (hn.bound_on T) (hf.1.bound_on T)
    (fun s _ => hf.picard_gap hd hs n s) hn.radius_nonneg hf.1.radius_nonneg
    (by positivity) (u := 0) (t := T) le_rfl le_rfl (flight 0 T z.1 z.2) z.2 hT
  simpa only [flight_comp, envelope, focus_on_line] using he

/-- Fatou transfers the uniform bound for the undamped gain to the
constructed gas. The time integral is already known to exist on every
line, independently of the phase-space integral being estimated. -/
theorem IsMildFixedPoint.gain_moment (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : BoundedGainMoment k d f := by
  let F := fun n : ℕ => picard (mildMap k d) n
  let H := fun g : Gas => lineMoment momentWeight (solutionTimes k) (gain k g g)
  let M := ∫ z, weightedDatum k d z ∂volume.prod volume
  have hm {g : Gas} (hg : GasBall k (2 * d) g) : Measurable (H g) :=
    lineMoment_measurable momentWeight_transport (solutionTimes k) hg.gain_measurable
  have hn {g : Gas} (hg : GasBall k (2 * d) g) : 0 ≤ᵐ[volume.prod volume] H g :=
    ae_of_all _ (lineMoment_nonneg momentWeight_transport (solutionTimes k) hg.gain_nonneg)
  have hb (n : ℕ) : (∫⁻ z, ENNReal.ofReal (H (F n) z) ∂volume.prod volume) ≤
      ENNReal.ofReal M := by
    have hi := picard_gain_moment k hd hs n
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (hn (mildMap_picard_ball k hd hs n))]
    exact ENNReal.ofReal_le_ofReal hi.2
  have hfat := lintegral_liminf_le (u := atTop) (μ := volume.prod volume)
    (f := fun n z => ENNReal.ofReal (H (F n) z))
    (fun n => (hm (mildMap_picard_ball k hd hs n)).ennreal_ofReal)
  have he : (fun z => liminf (fun n => ENNReal.ofReal (H (F n) z)) atTop) =
      (fun z => ENNReal.ofReal (H f z)) := by
    funext z
    exact (ENNReal.tendsto_ofReal ((hf.picard_gain_limit hd hs z).const_mul
      (momentWeight 0 z.1 z.2))).liminf_eq
  rw [he] at hfat
  have hu := hfat.trans (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hi : Integrable (H f) (volume.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable (hm hf.1).aestronglyMeasurable (hn hf.1)).mp
      (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have hM : 0 ≤ M := integral_nonneg fun _ => mul_nonneg
    (momentWeight_transport.nonneg _ _ _) (datum_pos hd k _ _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hn hf.1),
    ENNReal.ofReal_le_ofReal_iff hM] at hu
  exact ⟨hi,hu⟩

/-- An integrable envelope for the weighted supremum in (2.7),
`eq:sup`, over all times through the focus. -/
theorem IsMildFixedPoint.supremum_majorant (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ∃ A : Vel × Vel → ℝ, Integrable A (volume.prod volume) ∧
      ∀ z : Vel × Vel, ∀ t ∈ Icc (0 : ℝ) 1,
        momentWeight 0 z.1 z.2 * f t (z.1 + t • z.2) z.2 ≤ A z := by
  refine ⟨_, (weightedDatum_integrable k hd).add (hf.gain_moment hd hs).1, ?_⟩
  intro z t ht
  have h := hf.1.mildMap_line_bound hd z ((inTime_one k).subset ht)
  rw [hf.2, flight_from_zero] at h
  simp only [Pi.add_apply, weightedDatum, lineMoment, ← mul_add]
  exact mul_le_mul_of_nonneg_left h (momentWeight_transport.nonneg _ _ _)

end BoltzmannSoft.Plane
