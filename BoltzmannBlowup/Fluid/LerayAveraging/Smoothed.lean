module

public import BoltzmannBlowup.Fluid.LerayAveraging.Measured

/-!
# Strong convergence of the smoothed velocities

In the compactness step for Remark 4 of `sec:conclude`, choose the
time test to be the measured discrepancy itself. Its weak convergence
then combines with harmonicity of the profile limit to give strong
convergence at each center. The estimate is uniform in the center,
so dominated convergence gives strong convergence on a spatial ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight
open LerayEntropy.Korn (spatial)

variable {U R : ℝ} {u : ℕ → Field} {v : Field} {k : Potential}
  {e : ℕ → ℝ} {p : ℕ → Scalar}

private theorem difference_obs (h : VelocityData U u v)
    {φ : Potential} (hφ : Good φ) (n : ℕ) (i : Fin 3) :
    observation φ (discrepancy U (u n) v i) =ᵐ[times U]
      fun t => observation φ (trim U (u n) i) t - observation φ (trim U v i) t := by
  have hv := h.weak i
  filter_upwards [phase_slice (hv.seq n), phase_slice hv.limit] with t ht ht'
  simp only [observation, discrepancy, sub_mul]
  exact integral_sub (ht.integrable_mul hφ.sq.memLp) (ht'.integrable_mul hφ.sq.memLp)

/-- Strong convergence of each scalar spatial measurement as a function of time. -/
theorem Measured.strong_at (hm : Measured U u k) (h : VelocityData U u v)
    (ha : Acoustic e p u) (y : Vel) (i : Fin 3) :
    Tendsto (fun n => ∫ t, spatial k (discrepancy U (u n) v i) (t,y) ^ 2 ∂times U)
      atTop (𝓝 0) := by
  let φ := reflected k y
  have hφ : Good φ := reflected_good hm.kernel y
  let g (n) := observation φ (discrepancy U (u n) v i)
  have hg : WeakNull U g := h.null i hφ
  obtain ⟨_,_,hb⟩ := hg.bounded
  obtain ⟨_,_,hu⟩ := h.bounded
  obtain ⟨_,hv⟩ := h.limit i
  have h₁ := hm.pair_limit h ha hg y i
  have hi {f : ST → ℝ} {C : ℝ} (hf : SquareBound volume f C) :
      MemLp (observation φ f) 2 (times U) :=
    (observation_bound hf U (add_pos_of_nonneg_of_pos hφ.sq.nonneg zero_lt_one)
      (hφ.sq.widen (le_add_of_nonneg_right zero_le_one))).memLp
  have h₂ := hg.test _ (hi hv)
  have ht := h₁.sub h₂
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  change (∫ x, profile U (g n) (trim U (u n) i) x * φ x) -
    (∫ t, g n t * observation φ (trim U v i) t ∂times U) =
    ∫ t, g n t ^ 2 ∂times U
  rw [profile_pairing ((h.weak i).seq n) (hb n).memLp hφ.sq.memLp,
    ← integral_sub (f := fun t => g n t * observation φ (trim U (u n) i) t)
      (g := fun t => g n t * observation φ (trim U v i) t)
      ((hb n).memLp.integrable_mul (hi (hu n i)))
      ((hb n).memLp.integrable_mul (hi hv))]
  refine integral_congr_ae ?_
  filter_upwards [difference_obs h hφ n i] with t ht
  rw [← mul_sub, ← ht]
  exact (sq _).symm

/-- The squared norm of a translated measurement has a common bound independent
of the center. -/
theorem measurement_bound (hk : Korn.Kernel k) (h : VelocityData U u v) (i : Fin 3) :
    ∃ C : ℝ, ∀ n y,
      SquareBound (times U) (fun t => spatial k (discrepancy U (u n) v i) (t,y)) C := by
  obtain ⟨A,_,hb⟩ := h.difference i
  have hm : 0 < (∫ x, k x ^ 2) + 1 := by positivity
  refine ⟨_, fun n y => observation_bound (φ := reflected k y) (hb n) U hm ?_⟩
  refine (reflected_good hk y).sq.widen ?_
  unfold reflected
  rw [integral_sub_left_eq_self (fun x => k x ^ 2)]
  exact le_add_of_nonneg_right zero_le_one

/-- Strong convergence in each testing box for a fixed smoothing scale. -/
theorem Measured.strong_box (hm : Measured U u k) (h : VelocityData U u v)
    (ha : Acoustic e p u) (R : ℝ) (i : Fin 3) :
    Tendsto (fun n => ∫ z, spatial k (discrepancy U (u n) v i) z ^ 2 ∂box U R)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := measurement_bound hm.kernel h i
  obtain ⟨_,_,hb⟩ := h.difference i
  let w (n) (z : ST) := spatial k (discrepancy U (u n) v i) z ^ 2
  have hi (n) : Integrable (w n) (box U R) := by
    have hk := hm.kernel.slab_mem (hb n).meas (reduce (hb n) (slab_le U)).memLp
    exact hk.integrable_sq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have ht : Tendsto (fun n => ∫ x, ∫ t, w n (t,x) ∂times U ∂BV R)
      atTop (𝓝 (∫ _ : Vel, (0:ℝ) ∂BV R)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hi n).integral_prod_right.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun y => ?_)
      (.of_forall fun y => hm.strong_at h ha y i)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hC n y).le
  rw [integral_zero] at ht
  exact ht.congr fun n => (integral_prod_symm _ (hi n)).symm

end BoltzmannBlowup.Fluid.LerayAveraging
