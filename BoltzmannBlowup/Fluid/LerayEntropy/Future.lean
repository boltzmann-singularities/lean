module

public import BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy

/-!
# Uniform bounds through arbitrary time horizons

The stress dissipation in Remark 4 of `sec:conclude` is uniformly
bounded over all time intervals. The global square-integrability
argument below also applies to the approximating velocity gradients.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging

/-- Space-time measure on the entire positive time axis. -/
abbrev future : Measure ST := (volume.restrict (Ici 0)).prod volume

/-- Restrict the positive time axis to an arbitrary finite horizon. -/
theorem slab_eq_future (U : ℝ) :
    slab U = future.restrict (Icc 0 U ×ˢ univ) := by
  rw [slab, future, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self]

/-- Restriction of a weak limit on the positive time axis. -/
theorem Weak.slab {f : ℕ → ST → ℝ} {g : ST → ℝ} (h : Weak future f g) (U : ℝ) :
    Weak (LerayAveraging.slab U) f g := by
  rw [slab_eq_future]
  exact h.restrict (measurableSet_Icc.prod MeasurableSet.univ)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U : ℝ}

/-- A uniform L² bound on finite horizons controls the global L² norm. -/
theorem future_bound {f : ST → ℝ} (h : ∀ U ≥ 0, MemLp f 2 (slab U) ∧
    (∫ z, f z ^ 2 ∂slab U) ≤ C) :
    MemLp f 2 future ∧ (∫ z, f z ^ 2 ∂future) ≤ C := by
  let s (n : ℕ) : Set ST := Icc 0 (n:ℝ) ×ˢ univ
  have hs (n) : MeasurableSet (s n) := measurableSet_Icc.prod MeasurableSet.univ
  let v (n : ℕ) := (s n).indicator f
  have hi (n) : MemLp (v n) 2 future := by
    apply (memLp_indicator_iff_restrict (hs n).nullMeasurableSet).mpr
    unfold s
    rw [← slab_eq_future]
    exact (h n (by positivity)).1
  have hb (n) : (∫ z, v n z ^ 2 ∂future) ≤ C := by
    have he (z : ST) : v n z ^ 2 = (s n).indicator (fun y => f y ^ 2) z := by
      by_cases hz : z ∈ s n <;> simp [v,hz]
    simp_rw [he]
    rw [integral_indicator (hs _)]
    unfold s
    rw [← slab_eq_future]
    exact (h n (by positivity)).2
  refine square_limit hi hb ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ici)] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.1)] with i hi'
  exact (indicator_of_mem (show z ∈ s i from ⟨⟨hz,hi'⟩,mem_univ _⟩) f).symm

/-- The collision dissipation of the limit inherits the uniform initial entropy bound. -/
theorem Convergence.cumulative_bound (hc : Convergence e F h q) (ha : Family e F C)
    (hU : 0 ≤ U) : cumulative q U ≤ C := by
  apply le_of_tendsto' (hc.cumulative_test hU)
  intro i
  exact (hc.test_before hU le_rfl i).trans (ha.rate_window i hU).2

/-- Uniform control of the integrated stress in terms of initial entropy. -/
theorem Convergence.stress_uniform (hc : Convergence e F h q) (ha : Family e F C)
    (hU : 0 ≤ U) : (∫ z, matrixSq (stressField q) z ∂slab U) ≤ 4 * C :=
  (hc.stress_bound hU).2.trans <| mul_le_mul_of_nonneg_left
    (hc.cumulative_bound ha hU) (by norm_num)

/-- The whole future stress is square integrable. -/
theorem Convergence.stress_global (hc : Convergence e F h q) (ha : Family e F C)
    (i j : Fin 3) : MemLp (stressField q i j) 2 future := by
  refine (future_bound (C := 4*C) (fun U hU => ?_)).1
  have hi := hc.stress_mem hU i j
  exact ⟨hi,(integral_mono hi.integrable_sq (hc.stress_bound hU).1
    (entry_sq_le _ i j)).trans (hc.stress_uniform ha hU)⟩

end BoltzmannBlowup.Fluid.LerayEntropy
