module

public import BoltzmannSoft.Profile.Geometry
public import BoltzmannSoft.Collision.Operator
public import BoltzmannSoft.Spatial.LogDifference
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

/-!
# Uniform estimates at bounded observation velocities

Section 2.6. For `eq:diff` (2.11), the moving sample values approach f(1,0,v)
uniformly in the closed ball ‖v‖ ≤ 1 by compactness. The minimum there
is positive. `CharacteristicEquation.moving` supplies the derivatives
along these characteristics, with the gain satisfying `eq:gain` (2.9).

Main declarations `moving_samples_uniform` and `NegligibleLocalGain.samples`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannSoft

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

/-- Compactness gives a common positive lower bound on the terminal
values for the entire velocity ball. -/
theorem terminal_lower {f : Gas}
    (hp : ∀ v : Vel, 0 < f 1 0 v) (hc : ContinuousAtFocus f) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ v : Vel, ‖v‖ ≤ 1 → F₀ ≤ f 1 0 v := by
  have hcont : Continuous (f 1 0) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (hc 0 v).tendsto.comp
      (show Tendsto (fun w : Vel => ((1 : ℝ), (0 : Vel), w)) (𝓝 v) (𝓝 (1, 0, v)) from
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))
  obtain ⟨a, ha, hb⟩ := (isCompact_closedBall (0 : Vel) 1).exists_forall_le'
    hcont.continuousOn (a := 0) (fun v _ => hp v)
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

/-- The fixed-kernel gain estimate (2.9) on the compact observing region.
The tolerance can depend on the fixed positive amplitude. -/
def NegligibleLocalGain (k : Kernel) (f : Gas) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
    ∀ x v : Vel, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 →
      |gain k f f t x v| ≤ η * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)

/-- On the shrinking slabs, the gain can be made as small as any
fixed multiple of the leading logarithmic scale. -/
theorem NegligibleLocalGain.samples {k : Kernel} {f : Gas} {b η C : ℝ}
    (hg : NegligibleLocalGain k f) (hb : 0 < b) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |gain k f f t (parallelPoint b j τ t v) v| ≤ η * profileScale C τ := by
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := ((profile_power_zero hb).const_mul (differenceOrder k : ℝ)).add hi
  rw [mul_zero, add_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds zero_lt_one), eventually_mem_nhdsWithin,
    hg _ (mul_pos hη hC)] with τ hx hp h
  intro j hj t ht v hv
  rw [profileScale, ← mul_assoc]
  exact h t ht _ v ((parallelPoint_bound hp ht hv hj).trans hx.le) hv

end BoltzmannSoft
