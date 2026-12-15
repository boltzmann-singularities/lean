module

public import BoltzmannBlowup.Conservation.Iteration
public import BoltzmannBlowup.Conservation.Rate
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The gain moment at the fixed point

For §2.3, the contraction underlying (2.5), `eq:map`, gives pointwise
convergence of the gain accumulated over the whole future of each line.
Fatou then passes the uniform moment bound to the fixed point.

Main declarations `IsMildFixedPoint.picard_gain_limit` and `IsMildFixedPoint.gain_moment`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- The integrated undamped gain converges on every forward characteristic. -/
theorem IsMildFixedPoint.picard_gain_limit (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (z : Vel × Vel) :
    Tendsto (fun n => lineAccumulation (Ici 0)
      (gain k (picard (mildMap k d) n) (picard (mildMap k d) n)) z)
      atTop (𝓝 (lineAccumulation (Ici 0) (gain k f f) z)) := by
  let D := fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n
  let F := fun n : ℕ => picard (mildMap k d) n
  let C := SmallData.lineConstant * (2 * d + 2 * d)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 * d)
  have hC : Tendsto (fun n => C * D n * envelope k 0 z.1 z.2) atTop (𝓝 0) := by
    simpa using (hD.const_mul C).mul_const (envelope k 0 z.1 z.2)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hC)
  intro n
  have hn : GasBall k (2 * d) (F n) := mildMap_picard_ball k hd hs n
  have hi := hn.gain_line_integrable_Ici 0 z.1 z.2
  have hj := hf.1.gain_line_integrable_Ici 0 z.1 z.2
  rw [Real.dist_eq, lineAccumulation, lineAccumulation, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hint := (hi.integrable.sub hj.integrable).abs
  refine (line_integral_Ici_of_Icc (fun u => abs_nonneg
    (gain k (F n) (F n) u (flight 0 u z.1 z.2) z.2 -
      gain k f f u (flight 0 u z.1 z.2) z.2)) ?_).2
  intro T _
  refine ⟨IntegrableOn.mono_set hint Icc_subset_Ici_self, ?_⟩
  have he := integrated_gain_diff_on T k hn.1 hf.1.1 (hn.bound_on T) (hf.1.bound_on T)
    (fun s _ => hf.picard_gap hd hs n s) hn.radius_nonneg hf.1.radius_nonneg
    (by positivity) (u := 0) (t := T) le_rfl le_rfl (flight 0 T z.1 z.2) z.2
  simpa only [flight_comp, envelope, focus_on_line] using he

/-- Fatou transfers the uniform bound for the undamped gain to the
constructed gas. The time integral is already known to exist on every
line, independently of the phase-space integral being estimated. -/
theorem IsMildFixedPoint.gain_moment (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) : BoundedGainMoment k d f := by
  let F := fun n : ℕ => picard (mildMap k d) n
  let H := fun g : Gas => lineMoment momentWeight (Ici 0) (gain k g g)
  let M := ∫ z, weightedDatum k d z ∂volume.prod volume
  have hm {g : Gas} (hg : GasBall k (2 * d) g) : Measurable (H g) :=
    lineMoment_measurable momentWeight_transport (Ici 0) hg.gain_measurable
  have hn {g : Gas} (hg : GasBall k (2 * d) g) : 0 ≤ᵐ[volume.prod volume] H g :=
    ae_of_all _ (lineMoment_nonneg momentWeight_transport (Ici 0) hg.gain_nonneg)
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

end BoltzmannBlowup
