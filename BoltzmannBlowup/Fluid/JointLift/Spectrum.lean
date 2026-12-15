module

public import BoltzmannBlowup.Fluid.JointLift.Projection

/-!
# Compact transverse spectra on joint time-space frequency

The only spectral restrictions in §3, `sec:inverse`, are smoothness,
compact support away from k=0, and transversality. The temporal and
spatial frequencies here are unrestricted apart from these conditions.
The real part is taken after synthesis so conjugate pairs do not
require a separate bookkeeping convention.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- One frequency function per vector component. -/
abbrev Modes := Fin 3 → Mode

/-- The divergence constraint on the joint transform. -/
def Transverse (g : Modes) : Prop :=
  ∀ p : Space, ∑ i, (p.2 i : ℂ) * g i p = 0

/-- Spectral data in the right-inverse assertion of §3. -/
structure Spectrum where
  /-- The three scalar joint transforms. -/
  modes : Modes
  /-- Compactness in all four variables. -/
  compact : ∀ i, HasCompactSupport (modes i)
  /-- The closed support does not meet the time-frequency axis. -/
  away : ∀ i p, p ∈ tsupport (modes i) → p.2 ≠ 0
  /-- Solenoidality in spectral coordinates. -/
  transverse : Transverse modes

/-- A common shell threshold exists for all three components, including
empty supports. -/
theorem Spectrum.has_threshold (u : Spectrum) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ K ≥ A, ∀ i, Central K (u.modes i) := by
  let S := ⋃ i, tsupport (u.modes i)
  have hc : IsCompact S := isCompact_iUnion fun i => (u.compact i).isCompact
  have hn : ∀ p ∈ S, ‖p.2‖ ≠ 0 := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact norm_ne_zero_iff.mpr (u.away i p hi)
  have ht : ContinuousOn (fun p : Space => |p.1| / ‖p.2‖) S :=
    continuous_fst.abs.continuousOn.div continuous_snd.norm.continuousOn hn
  obtain ⟨B,hB⟩ := hc.bddAbove_image ht
  refine ⟨max 1 B,le_max_left _ _,fun K hK i ξ k hk => ?_⟩
  have hm : (ξ,k) ∈ S :=
    mem_iUnion.mpr ⟨i,subset_closure (Function.mem_support.mpr hk)⟩
  have hp : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (hn _ hm).symm
  exact ⟨hp,(div_le_iff₀ hp).mp ((hB ⟨_,hm,rfl⟩).trans ((le_max_right _ _).trans hK))⟩

/-- Admissible minimum shell scale. -/
def Spectrum.threshold (u : Spectrum) := u.has_threshold.choose

/-- The minimum scale is at least one. -/
theorem Spectrum.one_le (u : Spectrum) : 1 ≤ u.threshold := u.has_threshold.choose_spec.1

/-- The frequency support lies in the central slab for all larger scales. -/
theorem Spectrum.central (u : Spectrum) {K : ℝ} (hK : u.threshold ≤ K) (i : Fin 3) :
    Central K (u.modes i) := u.has_threshold.choose_spec.2 K hK i

/-- Smoothness of the multiplier used to compensate the plane Jacobian. -/
theorem Spectrum.smooth_weight (u : Spectrum) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : Space => ‖p.2‖ • u.modes i p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport (u.modes i)
  · exact (contDiffAt_snd.norm ℝ (u.away i p hp)).smul ((u.modes i).smooth ⊤).contDiffAt
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (u.modes i)).isOpen_compl.mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport (f := u.modes i) hq,smul_zero]

/-- Weighted joint spectrum. -/
def Spectrum.weighted (u : Spectrum) : Modes := fun i =>
  ((u.compact i).smul_left (f := fun p : Space => ‖p.2‖)).toSchwartzMap (u.smooth_weight i)

/-- Formula for the spatial multiplier on each time-frequency slice. -/
theorem Spectrum.weighted_apply (u : Spectrum) (i : Fin 3) (p : Space) :
    u.weighted i p = ‖p.2‖ • u.modes i p := rfl

/-- The multiplier preserves compact support. -/
theorem Spectrum.weighted_compact (u : Spectrum) (i : Fin 3) :
    HasCompactSupport (u.weighted i) :=
  (u.compact i).smul_left (f := fun p : Space => ‖p.2‖)

/-- The multiplier preserves the Fourier constraint. -/
theorem Spectrum.weighted_transverse (u : Spectrum) : Transverse u.weighted := by
  intro p
  simp only [u.weighted_apply, mul_smul_comm, ← Finset.smul_sum, u.transverse p, smul_zero]

/-- The three scalar inverse transforms at a fixed time. -/
def components (g : Modes) (t : ℝ) : Coordinates :=
  fun i => realPart (slice (inverse (g i)) t)

/-- The field with the given joint spectrum, taking the real part after synthesis. -/
def field (g : Modes) : Field := fun t => asVector (components g t)

/-- Explicit coordinates of the synthesised field. -/
theorem field_apply (g : Modes) (t : ℝ) (x : Vel) (i : Fin 3) :
    field g t x i = (inverse (g i) (t,x)).re := asVector_apply _ _ _

/-- Each spatial field belongs to the required homogeneous Sobolev space. -/
theorem field_mem (g : Modes) (t : ℝ) : MemX (field g t) := schwartz_memX _

/-- The partial inverse in time commutes with contraction by k. -/
theorem Transverse.mixed {g : Modes} (hg : Transverse g) (t : ℝ) (k : Vel) :
    contraction (fun i => JointLift.mixed (inverse (g i)) t) k = 0 := by
  have hi (i : Fin 3) : Integrable (fun ξ : ℝ => (k i : ℂ) * (wave (t*ξ) * g i (ξ,k))) := by
    apply Integrable.const_mul
    refine (frequencyLine (g i) k).integrable.norm.mono' (by fun_prop)
      (.of_forall fun ξ => ?_)
    rw [norm_mul,wave_norm,one_mul]
    exact le_rfl
  simp only [contraction,mixed_inverse,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hz (ξ : ℝ) :
      (∑ i, (k i : ℂ) * (wave (t*ξ) * g i (ξ,k))) = 0 := by
    simp only [mul_left_comm (k _ : ℂ) (wave _),← Finset.mul_sum,hg (ξ,k),mul_zero]
  simp_rw [hz,integral_zero]

/-- The inverse is divergence free on every spatial time slice. -/
theorem Transverse.incompressible {g : Modes} (hg : Transverse g) (t : ℝ) :
    Incompressible (components g t) := by
  have he (i : Fin 3) : 𝓕⁻ (JointLift.mixed (inverse (g i)) t) = slice (inverse (g i)) t := by
    rw [JointLift.mixed,FourierTransform.fourierInv_fourier_eq]
  have h : components g t = reconstruct (fun i => JointLift.mixed (inverse (g i)) t) := by
    funext i
    exact congrArg Lift.realPart (he i).symm
  rw [h]
  exact reconstruct_incompressible (hg.mixed t)

/-- The synthesised vector field is solenoidal. -/
theorem Transverse.solenoidal {g : Modes} (hg : Transverse g) (t : ℝ) :
    Fluid.solenoidal (field g t) := by
  intro x
  simp_rw [field,spatialDerivative_component (asVector _).differentiable,asVector_apply]
  exact hg.incompressible t x

end BoltzmannBlowup.Fluid.JointLift
