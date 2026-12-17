module

public import BoltzmannSoft.Phase.Weighted
public import BoltzmannSoft.Regularity.Smooth

/-!
# Sobolev regularity along the characteristics

Theorem 1 (`theo:main`), §2.4. The majorant for the supremum in
`eq:sup` (2.7) gives a common integrable bound in moving coordinates.
`phase_sobolev_slab` combines the derivative bounds in §2.4 with this
majorant and returns to physical coordinates. This gives
`Regular.PreFocus.sobolev_before` on the half-open interval. No Gaussian factor is
required in the final step.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannSoft

/-- A continuous curve on every closed initial slab before time one
is continuous on the half-open time interval. -/
theorem PhaseContinuousOn.of_Icc {s : ℝ} {F : ℝ → Vel × Vel → ℝ}
    (h : ∀ T < (1 : ℝ), PhaseContinuousOn s F (Icc 0 T)) :
    PhaseContinuousOn s F (Ico 0 1) := by
  refine ⟨fun t ht => (h t ht.2).1 t ⟨ht.1, le_rfl⟩, ?_⟩
  intro t ht
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  apply ((h T hT).2 t ⟨ht.1, htT.le⟩).mono_left
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)] with u hu huT
  exact ⟨hu.1, le_of_lt huT⟩

open Regular PhaseDifference

/-- Continuity in full six-dimensional H^s* on a closed slab from
the moving-coordinate derivative bounds and the uniform moment. -/
theorem phase_sobolev_slab {k : Kernel} {T : ℝ} {f : Gas} (hT : T < 1)
    (hn : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ))
    (hA : ∃ A : Phase → ℝ, Integrable A (volume.prod volume) ∧
      ∀ z : Phase, ∀ t ∈ Icc (0 : ℝ) 1, momentWeight 0 z.1 z.2 * moving f t z ≤ A z)
    (hsm : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (moving f t))
    (hd : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (moving f t) z‖ ≤ C * (profile k z.2 * width k z.2 ^ j)) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Icc 0 T) := by
  obtain ⟨A,hi,hbound⟩ := hA
  obtain ⟨B,hB,h₀⟩ := hd 0
  obtain ⟨C,hC,h₁⟩ := hd 10
  have hmass (t : ℝ) (ht : t ∈ Icc 0 T) (z : Phase) : weightedMass (moving f t) z ≤ A z := by
    have hpos : 0 ≤ moving f t z := hn t ⟨ht.1,ht.2.trans_lt hT⟩ _ _
    rw [weightedMass, abs_of_nonneg hpos, mul_comm]
    refine le_trans ?_ (hbound z t ⟨ht.1, ht.2.trans hT.le⟩)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hpos
  have hcont (z : Phase) : ContinuousOn (fun t => moving f t z) (Icc 0 T) := by
    apply hc.comp (f := fun t : ℝ => (t, z.1 + t • z.2, z.2)) (by fun_prop)
    intro t ht
    exact ⟨⟨ht.1, ht.2.trans_lt hT⟩, mem_univ _⟩
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : DerivativeControl k (B+C) (moving f t) := by
    refine ⟨by positivity, hsm t ht, fun z => ?_, fun z => ?_⟩
    · have h := h₀ t ht z
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) (profile_pos ..).le)
    · exact (h₁ t ht z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
        (mul_nonneg (profile_pos ..).le (pow_nonneg (width_pos ..).le _)))
  have h := (phaseContinuous_of_energy hi hmass hcont hder).shear
    (by linarith only [(sobolev_index_bounds k).1]) fun t ht => (hsm t ht).continuous.measurable
  simpa only [moving, sub_add_cancel] using h

/-- The critical Sobolev assertion of Theorem 1 using only the
pre-focus equation, continuity, the envelope and the moment majorant. -/
theorem Regular.PreFocus.sobolev_before {k : Kernel} {d : ℝ} {f : Gas}
    (hf : PreFocus k d f) (hn : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v)
    (hA : ∃ A : Phase → ℝ, Integrable A (volume.prod volume) ∧
      ∀ z : Phase, ∀ t ∈ Icc (0 : ℝ) 1, momentWeight 0 z.1 z.2 * moving f t z ≤ A z) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1) :=
  PhaseContinuousOn.of_Icc fun _ hT =>
    phase_sobolev_slab hT hn hf.continuous hA (hf.moving_frechet_smooth hT).2
      (hf.moving_derivative_bound hT)

end BoltzmannSoft
