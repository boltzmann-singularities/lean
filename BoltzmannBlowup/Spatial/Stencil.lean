module

public import BoltzmannBlowup.Profile.Frequency
public import BoltzmannBlowup.Spatial.LogDifference
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

/-!
# Uniform estimates at the bounded observation velocities

For `eq:difference` (2.10), the moving sample values approach f(1,0,v)
uniformly in the closed ball ‖v‖ ≤ 1 by compactness. The minimum there
is positive. The instantaneous bound from (2.2) is uniform on the same
ball and `CharacteristicEquation.moving` supplies the derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannBlowup

/-- The pointwise equation along all characteristics strictly before
the focusing time. -/
def CharacteristicEquation (k : Kernel) (f : Gas) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y v : Vel, HasDerivAt (fun s => f s (y + s • v) v)
    (gain k f f t (y + t • v) v - f t (y + t • v) v * loss k f t (y + t • v) v) t

/-- Slopes along the parallel lines. -/
def movingSlope (k : Kernel) (f : Gas) (b τ : ℝ) (v : Vel) (j : ℕ) (s : ℝ) : ℝ :=
  gain k f f s (parallelPoint b j τ s v) v -
    movingSamples f b τ v j s * loss k f s (parallelPoint b j τ s v) v

/-- The parallel lines are genuine characteristics. -/
theorem CharacteristicEquation.moving {k : Kernel} {f : Gas} (he : CharacteristicEquation k f)
    (b τ : ℝ) (v : Vel) (j : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (movingSamples f b τ v j) (movingSlope k f b τ v j s) s := by
  let y := EuclideanSpace.single (0 : Fin 3) (j * τ ^ b) - (1 - τ) • v
  have hx (t : ℝ) : y + t • v = parallelPoint b j τ t v := by
    unfold y parallelPoint
    module
  unfold movingSlope movingSamples
  simpa only [hx] using he s hs y v

/-- Restricting to v = 0 gives the stationary line equation at all
first-axis positions. -/
theorem CharacteristicEquation.axis {k : Kernel} {f : Gas} (he : CharacteristicEquation k f) :
    AxisEquation k f := by
  intro t ht r
  simpa only [firstAxisTrace, axisShift, zero_add, smul_zero, add_zero, originGain, gain,
    gainTerm, gainIntegrand, frequency, speed, loss, zero_sub, norm_neg] using
      he t ht (EuclideanSpace.single (0 : Fin 3) r) 0

/-- The first-axis trace is continuous at its central sample. -/
theorem ContinuousAtFocus.axis {f : Gas} (hc : ContinuousAtFocus f) :
    ContinuousAt (fun z : ℝ × ℝ => firstAxisTrace f z.1 z.2) (1, 0) := by
  let P := fun z : ℝ × ℝ => (z.1, EuclideanSpace.single (0 : Fin 3) z.2, (0 : Vel))
  have hp : Continuous P := by
    have he : (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) =
        (fun r : ℝ => r • (EuclideanSpace.single (0 : Fin 3) 1 : Vel)) := by
      ext r i
      simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      split <;> simp
    have hs : Continuous (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) := by
      rw [he]
      fun_prop
    exact continuous_fst.prodMk ((hs.comp continuous_snd).prodMk continuous_const)
  have hP : P (1, 0) = (1, (0 : Vel), (0 : Vel)) := by simp [P]
  have hc' : ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (P (1, 0)) := by
    rw [hP]
    exact hc 0 0
  exact hc'.tendsto.comp (hp.tendsto (1, 0))

/-- Compactness gives a common positive lower bound on the terminal
values for the entire velocity ball. -/
theorem terminal_lower {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ v : Vel, ‖v‖ ≤ 1 → F₀ ≤ f 1 0 v := by
  have hcont : Continuous (f 1 0) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (hc 0 v).tendsto.comp
      (show Tendsto (fun w : Vel => ((1 : ℝ), (0 : Vel), w)) (𝓝 v) (𝓝 (1, 0, v)) from
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))
  obtain ⟨a, ha, hb⟩ := (isCompact_closedBall (0 : Vel) 1).exists_forall_le'
    hcont.continuousOn (a := 0) (fun v _ => hf.pos hd (by norm_num) 0 v)
  exact ⟨a, ha, fun v hv => hb v (by simpa only [Metric.mem_closedBall, dist_zero_right])⟩

/-- Uniform convergence of the sampled values, with no derivative
or modulus of continuity assumed at the terminal time. -/
theorem moving_samples_uniform {f : Gas} (hc : ContinuousAtFocus f) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) (m : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 → |movingSamples f b τ v j t - f 1 0 v| ≤ η := by
  let P := fun v : Vel => ((1 : ℝ), (0 : Vel), v)
  let U := fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2
  have hK := (isCompact_closedBall (0 : Vel) 1).image
    (show Continuous P by unfold P; fun_prop)
  have hU : ∀ z ∈ P '' Metric.closedBall 0 1, ContinuousAt U z := by
    rintro _ ⟨v, _, rfl⟩
    exact hc 0 v
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt U hU (Metric.dist_mem_uniformity hη))
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm := ((profile_power_zero hb).const_mul (m : ℝ)).add hi
  rw [mul_zero, add_zero] at hm
  filter_upwards [hi.eventually (gt_mem_nhds hδ), hm.eventually (gt_mem_nhds hδ),
    eventually_mem_nhdsWithin] with τ hs hX hp
  change 0 < τ at hp
  intro j hj t ht v hv
  have hz : dist (P v) (t, parallelPoint b j τ t v, v) < δ := by
    simp only [P, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_left, dist_self]
    exact ⟨abs_lt.mpr ⟨by linarith only [hδ, hp, ht.2], by linarith only [hs, ht.1]⟩,
      (parallelPoint_bound hp ht hv hj).trans_lt hX, hδ⟩
  have hP : P v ∈ P '' Metric.closedBall 0 1 :=
    ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right], rfl⟩
  have hval : dist (f 1 0 v) (movingSamples f b τ v j t) < η := h hz hP
  rw [dist_comm, Real.dist_eq] at hval
  exact hval.le

/-- Uniform gain bound at the observing velocities in (2.10). -/
theorem unit_gain_bound {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f) :
    ∃ M : ℝ, ∀ t : ℝ, ∀ x v : Vel, ‖v‖ ≤ 1 → |gain k f f t x v| ≤ M := by
  refine ⟨D * D * (12 * 2 * ∫ w : Vel, 1 / bracket w ^ 4), ?_⟩
  intro t x v hv
  have hV : bracket v ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [pow_le_pow_left₀ (norm_nonneg v) hv 2]⟩
  have hi : 0 ≤ ∫ w : Vel, 1 / bracket w ^ 4 := integral_nonneg fun _ => by positivity
  rw [abs_of_nonneg (hf.gain_nonneg _ _ _)]
  refine (hf.gain_bound t x v).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hV (by norm_num)) hi) (mul_self_nonneg D)

end BoltzmannBlowup
