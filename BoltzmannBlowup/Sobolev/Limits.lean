module

public import BoltzmannBlowup.Sobolev.Complex
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Limits in Remark 2

In `eq:sobolev` (1.4), arbitrarily large values in every left neighbourhood
of time one give an infinite upper limit in the extended nonnegative reals.
The same argument applies to real and complex cutoffs. For the initial
datum `eq:datum` (1.2), the phase norm of order sγ tends to zero with the
positive amplitude. At the hard-sphere endpoint this is the H⁹ norm.

Main declarations `MixedBlowup.limsup_eq_top`, `ComplexMixedBlowup.limsup_eq_top`,
`datum_phase_norm_tendsto` and `hard_sphere_small`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannBlowup

private theorem limsup_eq_top_of_unbounded_left (u : ℝ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧ M < u t) :
    limsup (fun t => ENNReal.ofReal (u t)) (𝓝[<] (1 : ℝ)) = ⊤ := by
  rw [← top_le_iff, ← forall_lt_iff_le]
  intro y hy
  obtain ⟨z, hyz, hz⟩ := exists_between hy
  refine hyz.trans_le (le_limsup_of_frequently_le' ?_)
  refine (nhdsLT_basis (1 : ℝ)).frequently_iff.mpr ?_
  intro a ha
  obtain ⟨t, ht, -, hu⟩ := h (1 - a) (sub_pos.mpr ha) z.toReal
  rw [sub_sub_cancel] at ht
  exact ⟨t, ht, ((ENNReal.lt_ofReal_iff_toReal_lt hz.ne).mpr hu).le⟩

/-- The infinite upper limit in (1.4), also for the uncut norm when χ = 1. -/
theorem MixedBlowup.limsup_eq_top {f : Gas} {s : ℝ} {χ : Vel × Vel → ℝ}
    (h : MixedBlowup f s χ) :
    limsup (fun t => ENNReal.ofReal (mixedNorm s (fun p => χ p * f t p.1 p.2)))
      (𝓝[<] (1 : ℝ)) = ⊤ :=
  limsup_eq_top_of_unbounded_left (fun t => mixedNorm s (fun p => χ p * f t p.1 p.2)) h.2

/-- The infinite upper limit in (1.4) for a complex-valued cutoff. -/
theorem ComplexMixedBlowup.limsup_eq_top {f : Gas} {s : ℝ} {χ : Vel × Vel → ℂ}
    (h : ComplexMixedBlowup f s χ) :
    limsup (fun t => ENNReal.ofReal
      (complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ)))) (𝓝[<] (1 : ℝ)) = ⊤ :=
  limsup_eq_top_of_unbounded_left
    (fun t => complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ))) h.2

/-- For every kernel, the initial H^sγ norm vanishes as the amplitude decreases to zero. -/
theorem datum_phase_norm_tendsto (k : Kernel) :
    Tendsto (fun d => phaseSobolevNorm (sobolevIndex k) (fun z => datum k d z.1 z.2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let N := phaseSobolevNorm (sobolevIndex k) (fun z => datum k 1 z.1 z.2)
  have hc : Continuous (fun d : ℝ => d * N) := continuous_id.mul continuous_const
  have ht : Tendsto (fun d : ℝ => d * N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with d hd
  change 0 < d at hd
  have he : (fun z : Vel × Vel => datum k d z.1 z.2) = fun z => d * datum k 1 z.1 z.2 := by
    funext z
    simp only [datum, one_mul, mul_assoc]
  rw [he]
  exact (phase_sobolev_scale (datum_phase_sobolev k 1) hd.le).2.symm

/-- Hard-sphere data belong to H⁹ at every amplitude, with norm tending to zero
as the amplitude tends to zero from above. -/
theorem hard_sphere_small {k : Kernel} (hk : k.γ = 1) :
    (∀ d : ℝ, IntegrablePhaseSobolev 9 (fun z => datum k d z.1 z.2)) ∧
    Tendsto (fun d => phaseSobolevNorm 9 (fun z => datum k d z.1 z.2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs : sobolevIndex k = 9 := by norm_num [sobolevIndex, widthExponent, hk]
  rw [← hs]
  exact ⟨datum_phase_sobolev k, datum_phase_norm_tendsto k⟩

end BoltzmannBlowup
