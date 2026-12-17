module

public import Landau.Limit.Algebra

/-!
# Convergence of the singular collision term

We pass to the limit in (3.3) at every point and spatial order. First
we apply dominated convergence to the differentiated, untruncated
Coulomb matrix. Its majorant is a multiple of exp(−s|u|)/|u| with
s fixed and positive. The cut-off is identically one on a full
neighbourhood for large indices, so none of its derivatives survive.
This also transfers the estimate (3.2) without changing the constants.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Limit.Convergent

variable {ε t : ℝ} {C : ℕ → ℝ} (X : Convergent ε C)

/-- The earlier slices entering the convolution and the reaction term. -/
def previous (t : ℝ) (r : ℕ) : Phase → ℝ := X.f r (delay (X.index r) t)

/-- Current slices attain the expected limit at every order. -/
theorem current_limit (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    MixedLimit (1 - t) q (fun r => X.f r t) (X.solution t) :=
  ⟨X.smooth ht, (X.covers ht.2).mono fun r hr => (X.valid r).smooth.smooth _ ⟨ht.1, hr⟩,
    fun I => X.tendsto_mixed ht I _ q⟩

/-- Mixed derivatives of the delayed input tend to the same limits. -/
theorem previous_limit (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    MixedLimit (1 - t) q (X.previous t) (X.solution t) := by
  refine ⟨X.smooth ht, (X.covers ht.2).mono fun r hr => (X.valid r).delay_smooth ⟨ht.1, hr⟩, ?_⟩
  intro k I
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phase) ℝ (dir (1 - t) ∘ I)).continuous
    |>.continuousAt.tendsto.comp (X.tendsto_delayed_jet ht k q)

/-- Dominated convergence for the full Fréchet derivatives of the Coulomb matrix. -/
theorem tendsto_diffusion (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) (q : Phase) (i j : Fin 3) :
    Tendsto (fun r => iteratedFDeriv ℝ k (fun p => diffusion (1 - t) (X.previous t r) p i j) q)
      atTop (𝓝 (iteratedFDeriv ℝ k (fun p => diffusion (1 - t) (X.solution t) p i j) q)) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  rw [iteratedFDeriv_diffusion hs (X.smooth ht) (fun k => ⟨C k, X.norm k ht⟩)]
  let F := fun r u => matrixSeries (1 - t) (X.previous t r) i j q u k
  have h : Tendsto (fun r => ∫ u, F r u) atTop
      (𝓝 (∫ u, matrixSeries (1 - t) (X.solution t) i j q u k)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => jetBound k t ‖q‖ (C k) * coulombTail (1 - t) u)
    · filter_upwards [X.covers ht.2] with r hr
      exact aestronglyMeasurable_matrixSeries ((X.valid r).delay_smooth ⟨ht.1, hr⟩) _ _ _ _ _
    · filter_upwards [X.covers ht.2] with r hr
      exact .of_forall fun u => norm_matrixSeries_le hs hs.1 le_rfl
        ((X.valid r).delay_norm k ⟨ht.1, hr⟩) i j le_rfl u
    · exact (integrable_coulombTail hs.1).const_mul _
    · exact .of_forall fun u => (X.tendsto_delayed_jet ht k (shift (1 - t) q u)).const_smul (K u i j)
  apply h.congr'
  filter_upwards [X.covers ht.2] with r hr
  exact (iteratedFDeriv_diffusion hs ((X.valid r).delay_smooth ⟨ht.1, hr⟩)
    (fun k => ⟨C k, (X.valid r).delay_norm k ⟨ht.1, hr⟩⟩) k q i j).symm

/-- The matrix entries converge with every mixed derivative. -/
theorem diffusion_limit (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (i j : Fin 3) :
    MixedLimit (1 - t) q (fun r p => diffusion (1 - t) (X.previous t r) p i j)
      (fun p => diffusion (1 - t) (X.solution t) p i j) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨diffusion_smooth hs (X.smooth ht) (fun k => ⟨C k, X.norm k ht⟩) i j, ?_, ?_⟩
  · filter_upwards [X.covers ht.2] with r hr
    exact diffusion_smooth hs ((X.valid r).delay_smooth ⟨ht.1, hr⟩)
      (fun k => ⟨C k, (X.valid r).delay_norm k ⟨ht.1, hr⟩⟩) i j
  intro k I
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phase) ℝ (dir (1 - t) ∘ I)).continuous
    |>.continuousAt.tendsto.comp (X.tendsto_diffusion ht k q i j)

/-- The delayed equation after suppressing the cut-off locally. -/
def uncut (t : ℝ) (r : ℕ) (p : Phase) : ℝ :=
  ε * (diffuse (1 - t) (diffusion (1 - t) (X.previous t r) p) (X.f r t) p +
    8 * Real.pi * (X.previous t r p) ^ 2)

/-- Convergence of all mixed derivatives of the two nonlinear terms together. -/
theorem uncut_limit (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    MixedLimit (1 - t) q (X.uncut t) (movingRhs ε (1 - t) (X.solution t)) :=
  (MixedLimit.const _ _ ε).mul
    ((MixedLimit.sum fun i => MixedLimit.sum fun j =>
      (X.diffusion_limit ht q i j).mul ((X.current_limit ht q).hessian i j)).add
        ((MixedLimit.const _ _ (8 * Real.pi)).mul (X.previous_limit ht q).sq))

/-- The actual approximate right-hand side. -/
def rhs (r : ℕ) : ℝ → Phase → ℝ := delayedRhs ε (X.index r) (X.f r)

/-- The cut-off eventually disappears on an entire neighbourhood of q. -/
theorem eventually_uncut (t : ℝ) (q : Phase) :
    ∀ᶠ r in atTop, X.rhs r t =ᶠ[𝓝 q] X.uncut t r := by
  have hn : ∀ᶠ r in atTop, ‖q‖ < (X.index r : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp X.growth).eventually (eventually_gt_atTop _)
  filter_upwards [hn] with r hr
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hr)] with p hp
  simp only [rhs, delayedRhs, cutMatrix, cutoff_eq_one (X.valid r).index_pos
    (show ‖p‖ ≤ (X.index r : ℝ) from hp.le), one_pow, one_smul, mul_one, uncut, previous]

/-- Pointwise convergence of the differentiated delayed equation. -/
theorem tendsto_rhs (ht : t ∈ Ico (0 : ℝ) 1) {n : ℕ} (I : Word n) (q : Phase) :
    Tendsto (fun r => mixed I (1 - t) (X.rhs r t) q) atTop
      (𝓝 (mixed I (1 - t) (movingRhs ε (1 - t) (X.solution t)) q)) := by
  apply ((X.uncut_limit ht q).tends I).congr'
  filter_upwards [X.eventually_uncut t q] with r hr
  exact Bernstein.mixed_congr I _ hr.symm

/-- The full rate of (3.2) holds at each order, uniformly in small amplitudes. -/
theorem rhs_bound (ht : t ∈ Ico (0 : ℝ) 1) {n : ℕ} (I : Word n) (q : Phase) :
    |mixed I (1 - t) (movingRhs ε (1 - t) (X.solution t)) q| ≤
      C n * ε * weight (wCount I) (1 - t) q.1 q.2 * Rate (1 - t) q.2 := by
  apply le_of_tendsto (X.tendsto_rhs ht I q).abs
  filter_upwards [X.covers ht.2] with r hr
  exact (X.valid r).rhs I _ ⟨ht.1, hr⟩ q

end Landau.Limit.Convergent
