module

public import BoltzmannBlowup.Fluid.LerayEntropy.Macro

/-!
# Fluid energy after projection in velocity and collision space

Remark 4 of `sec:conclude`. Theorems `Convergence.stress_bound` and
`Convergence.fluid_energy` give the global-in-space quadratic bound on
the limiting velocity and collision stress before using the weak
equation to identify the velocity gradient.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Averaging LerayAveraging

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {t U C E : ℝ}

/-- Pointwise velocity bound in terms of the energy in each microscopic velocity fiber. -/
theorem velocity_sq_le {x : Vel} (hh : MemLp (h t x) 2 volume) :
    ‖velocity h t x‖ ^ 2 ≤ 4 * ∫ v, h t x v ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,velocity_apply]
  linarith only [momentum_lower hh]

/-- The velocity belongs to L² on every bounded time interval. -/
theorem Convergence.velocity_mem (hc : Convergence e F h q) (hU : 0 ≤ U) :
    MemLp (Function.uncurry (velocity h)) 2 (slab U) := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hh := (hc.phase U hU).limit.comp_measurePreserving hp
  refine (memLp_two_iff_integrable_sq_norm hc.velocity_meas.aestronglyMeasurable).mpr ?_
  exact (integrate_projection (K := 4) hh (hc.hmeas.comp hp.measurable)
    (hc.velocity_meas.norm.pow_const 2) (fun _ => sq_nonneg _)
    (fun _ hu => velocity_sq_le hu)).1

/-- The velocity is square integrable almost everywhere in time and its half-energy
is bounded by the entropy limit. -/
theorem Convergence.velocity_slice (hc : Convergence e F h q) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), MemLp (velocity h t) 2 volume ∧
      (1/2:ℝ) * (∫ x, ‖velocity h t x‖ ^ 2) ≤ sliceEnergy h t := by
  filter_upwards [hc.mem_slice hU] with t ht
  have hm : Measurable (Function.uncurry (h t)) :=
    hc.hmeas.comp (f := fun z => (t,z)) (by fun_prop)
  have hu : Measurable (velocity h t) :=
    hc.velocity_meas.comp (f := fun x => (t,x)) (by fun_prop)
  have hi := integrate_projection (K := 4) ht hm (hu.norm.pow_const 2)
    (fun _ => sq_nonneg _) (fun _ hh => velocity_sq_le hh)
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr hi.1, ?_⟩
  unfold sliceEnergy
  simp only [Function.uncurry] at hi
  linarith only [hi.2]

/-- Full collision-space dissipation controls the time integral of the squared stress. -/
theorem Convergence.stress_bound (hc : Convergence e F h q) (hU : 0 ≤ U) :
    Integrable (matrixSq (stressField q)) (slab U) ∧
      (∫ z, matrixSq (stressField q) z ∂slab U) ≤ 4 * cumulative q U := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) collisionVolume
  have hh := (hc.pair U hU).limit.comp_measurePreserving hp
  have h₁ := integrate_projection (K := 4) hh (hc.qmeas.comp hp.measurable)
    hc.stress_sq_meas (matrixSq_nonneg _) (fun z hz => by
      have hs := stress_lower (r := q z.1 z.2) hz
      change (∑ i, ∑ j, flux (q z.1 z.2) i j ^ 2) ≤
        4 * ∫ p, q z.1 z.2 p ^ 2 ∂collisionVolume
      linarith only [hs])
  refine ⟨h₁.1,h₁.2.trans_eq ?_⟩
  unfold cumulative window
  rw [← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable
    (hc.qmeas.pow_const 2).stronglyMeasurable]
  rfl

/-- Each stress component is in L² on every bounded time interval. -/
theorem Convergence.stress_mem (hc : Convergence e F h q) (hU : 0 ≤ U) (i j : Fin 3) :
    MemLp (stressField q i j) 2 (slab U) := by
  have hm : AEStronglyMeasurable (stressField q i j) (slab U) :=
    (hc.stress_meas i j).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr <|
    (hc.stress_bound hU).1.mono' ((hc.stress_meas i j).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_sq]
  exact entry_sq_le _ _ _ _

/-- Energy inequality in macroscopic variables on the nonnegative time axis.
This retains the symmetric traceless stress prior to the Korn estimate. -/
theorem Convergence.fluid_energy (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) :
    ∀ᵐ t ∂volume.restrict (Ici 0), MemLp (velocity h t) 2 volume ∧
      (1/2:ℝ) * (∫ x, ‖velocity h t x‖ ^ 2) +
        (1/4:ℝ) * (∫ z, matrixSq (stressField q) z ∂slab t) ≤ E := by
  have hh (n : ℕ) := (ae_restrict_iff' measurableSet_Icc).mp
    (hc.velocity_slice (Nat.cast_nonneg (α := ℝ) n))
  filter_upwards [hc.energy ha he, ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae (ae_all_iff.mpr hh)] with t ht ht₀ hv
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨hm,hu⟩ := hv n ⟨ht₀,hn⟩
  refine ⟨hm, (add_le_add hu ?_).trans ht⟩
  linarith only [(hc.stress_bound ht₀).2]

end BoltzmannBlowup.Fluid.LerayEntropy
