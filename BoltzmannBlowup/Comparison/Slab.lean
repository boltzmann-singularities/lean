module

public import BoltzmannBlowup.Comparison.Representative
public import BoltzmannBlowup.Conservation.Vector

/-!
# Uniqueness on one closed slab

In Theorem 1 (`theo:main`, §2.4), a competitor can be given only up to a time
`T < 1`. Its mass, vector momentum and energy may be specified relative
to its own time-zero slice. The mild equation identifies that slice
with (1.2) almost everywhere. The argument covers both Borel and
completed-Lebesgue representatives.

Main declarations `conserved_iff_from_zero`, `unique_on_slab_ae_slice` and
`IsMildFixedPoint.unique_on_slab_from_zero`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- Conservation at time `t` relative to the initial slice of the same
gas. The mass and energy bounds also give absolute integrability of
the vector momentum by `momentum_integrable_of_moments`. -/
structure ConservedFromZero (g : Gas) (t : ℝ) : Prop where
  /-- Absolute integrability of mass and kinetic energy. -/
  finite : Integrable (fun z : Vel × Vel => g t z.1 z.2) (volume.prod volume) ∧
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * g t z.1 z.2) (volume.prod volume)
  /-- Mass agrees with its initial value. -/
  mass : (∫ z : Vel × Vel, g t z.1 z.2 ∂volume.prod volume) =
    ∫ z : Vel × Vel, g 0 z.1 z.2 ∂volume.prod volume
  /-- Momentum agrees as a vector in Euclidean three-space. -/
  momentum : (∫ z : Vel × Vel, g t z.1 z.2 • z.2 ∂volume.prod volume) =
    ∫ z : Vel × Vel, g 0 z.1 z.2 • z.2 ∂volume.prod volume
  /-- Kinetic energy agrees with its initial value. -/
  energy : (∫ z : Vel × Vel, ‖z.2‖ ^ 2 * g t z.1 z.2 ∂volume.prod volume) =
    ∫ z : Vel × Vel, ‖z.2‖ ^ 2 * g 0 z.1 z.2 ∂volume.prod volume

variable {k : Kernel} {d t T : ℝ} {f g : Gas}

/-- Evaluating the integrated equation at its left endpoint identifies
the initial slice on a full set of phase points. -/
theorem mild_initial_ae
    (hl : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildLineAE k d T g z) (hT : 0 ≤ T) :
    (fun z : Vel × Vel => g 0 z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => datum k d z.1 z.2) := by
  filter_upwards [hl] with z hz
  simpa using hz.equation 0 ⟨le_rfl, hT⟩

/-- Given the initial trace, coordinate conservation against the datum
and vector conservation against the initial slice are equivalent. -/
theorem conserved_iff_from_zero
    (h₀ : (fun z : Vel × Vel => g 0 z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => datum k d z.1 z.2)) :
    Conserved k d g t ↔ ConservedFromZero g t := by
  have hm : (∫ z : Vel × Vel, g 0 z.1 z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 ∂volume.prod volume :=
    integral_congr_ae h₀
  have hp : (∫ z : Vel × Vel, g 0 z.1 z.2 • z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume := by
    apply integral_congr_ae
    filter_upwards [h₀] with z hz
    exact congrArg (fun r : ℝ => r • z.2) hz
  have he : (∫ z : Vel × Vel, ‖z.2‖ ^ 2 * g 0 z.1 z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, ‖z.2‖ ^ 2 * datum k d z.1 z.2 ∂volume.prod volume := by
    apply integral_congr_ae
    filter_upwards [h₀] with z hz
    exact congrArg (‖z.2‖ ^ 2 * ·) hz
  constructor
  · intro h
    have ha := h.1
    simp only [ConservesMoment, one_mul] at ha
    exact ⟨⟨ha.1, h.2.2.1⟩, ha.2.trans hm.symm,
      h.vector_momentum.2.trans hp.symm, h.2.2.2.trans he.symm⟩
  · intro h
    refine ⟨?_, ?_, ⟨h.finite.2, h.energy.trans he⟩⟩
    · simp only [ConservesMoment, one_mul]
      exact ⟨h.finite.1, h.mass.trans hm⟩
    · exact (momentum_coordinates_iff (k := k) (d := d) (f := g) (t := t)
        h.finite.1 h.finite.2).mpr
        ⟨momentum_integrable_of_moments h.finite.1 h.finite.2, h.momentum.trans hp⟩

/-- The comparison class accepts conservation relative to time zero
without any joint measurability assumption on the competitor. -/
theorem ConservativeMildAEOn.of_initial_slice
    (hn : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ g t z.1 z.2)
    (hc : ∀ t ∈ Icc 0 T, ConservedFromZero g t)
    (hl : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildLineAE k d T g z) :
    ConservativeMildAEOn k d T g := by
  refine ⟨hn, ?_, hl⟩
  intro s hs
  exact (conserved_iff_from_zero (t := s) (mild_initial_ae hl (hs.1.trans hs.2))).mpr (hc s hs)

/-- A competitor defined on one slab agrees with the reference solution
almost everywhere on every phase slice of that slab. -/
theorem unique_on_slab_ae_slice {R : ℝ} (hd : 0 < d)
    (hf : ConservativeMildOn k d T f) (hball : GasBall k R f)
    (hg : ConservativeMildAEOn k d T g) (hT : T < 1) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) := by
  intro s hs
  obtain ⟨r, hr, he⟩ := hg.representative (hs.1.trans hs.2)
  exact (comparison_unique_of_conservative hd hf hr hball hT s hs).trans (he.slice hs).symm

/-- Uniqueness of the fixed point against a competitor conserving mass,
vector momentum and energy relative to its own initial trace. -/
theorem IsMildFixedPoint.unique_on_slab_from_zero (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hT : T < 1)
    (hn : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ g t z.1 z.2)
    (hc : ∀ t ∈ Icc 0 T, ConservedFromZero g t)
    (hl : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildLineAE k d T g z) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) :=
  unique_on_slab_ae_slice hd (hf.conservativeMildOn hd hs (hT.le.trans (by norm_num)))
    hf.1 (ConservativeMildAEOn.of_initial_slice hn hc hl) hT

end BoltzmannBlowup
