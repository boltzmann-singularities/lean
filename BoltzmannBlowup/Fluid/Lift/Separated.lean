module

public import BoltzmannBlowup.Fluid.Lift.Vector

/-!
# Separated Fourier packets

Section §3, `sec:inverse`, `eq:lift` and `eq:liftdecay`. The construction
`separated` gives the exact right inverse for a band-limited time factor
times a transverse band-limited spatial factor away from frequency zero.
The velocity dependence is through the derivative of the radial shell
primitive, which permits the stronger joint linear derivative estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

/-- The Fourier support avoids a ball about zero and has compact closure. -/
structure Spectrum where
  /-- Frequency coordinates. -/
  modes : Triple
  /-- Radius of the excluded ball. -/
  radius : ℝ
  /-- Nondegeneracy of the low frequency cut-off. -/
  pos : 0 < radius
  /-- Lower bound on frequencies where the amplitude is nonzero. -/
  lower : ∀ i k, modes i k ≠ 0 → radius ≤ ‖k‖
  /-- Compact spatial frequency support. -/
  compact : ∀ i, HasCompactSupport (modes i)
  /-- Solenoidal Fourier constraint. -/
  orthogonal : ∀ k, contraction modes k = 0

/-- A Schwartz time factor with compact temporal frequency support. -/
structure TimeProfile where
  /-- Physical time factor. -/
  value : 𝓢(ℝ, ℝ)
  /-- Upper frequency threshold. -/
  radius : ℝ
  /-- Frequency cut-off property. -/
  band : TimeBand value radius

/-- Spatial vector field synthesised from the transverse spectrum. -/
def Spectrum.field (u : Spectrum) : Vel → Vel := synthesis u.modes

/-- The synthesised field is in the required space. -/
theorem Spectrum.mem (u : Spectrum) : MemX u.field := schwartz_memX _

/-- The synthesised field is solenoidal. -/
theorem Spectrum.solenoidal (u : Spectrum) : Fluid.solenoidal u.field :=
  solenoidal_synthesis u.orthogonal

/-- Smoothness of the frequency multiplier follows from its separation from zero. -/
theorem weighted_smooth (u : Spectrum) (i : Fin 3) :
    ContDiff ℝ ∞ (fun k : Vel => ‖k‖ • u.modes i k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Vel) u.pos] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have he : u.modes i x = 0 := by
      by_contra hn
      exact hx.not_ge (u.lower i x hn)
    simp [he]
  · exact (contDiffAt_norm ℝ hk).smul ((u.modes i).smooth ⊤).contDiffAt

/-- Multiplication by the spatial frequency norm compensates the Jacobian of the plane average. -/
def Spectrum.weighted (u : Spectrum) : Triple := fun i =>
  ((u.compact i).smul_left (f := fun k : Vel => ‖k‖)).toSchwartzMap (weighted_smooth u i)

/-- Formula for the weighted spectral mode. -/
theorem Spectrum.weighted_apply (u : Spectrum) (i : Fin 3) (k : Vel) :
    u.weighted i k = ‖k‖ • u.modes i k := rfl

/-- The multiplier preserves the divergence constraint. -/
theorem Spectrum.weighted_orthogonal (u : Spectrum) (k : Vel) :
    contraction u.weighted k = 0 := by
  have he : contraction u.weighted k = (‖k‖ : ℂ) * contraction u.modes k := by
    simp only [contraction, weighted_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he, u.orthogonal, mul_zero]

/-- The spatial amplitude to which the shell cut-off derivative is applied. -/
def Spectrum.seed (u : Spectrum) : Coordinates := reconstruct u.weighted

/-- Solenoidality of the lifted seed. -/
theorem Spectrum.seed_incompressible (u : Spectrum) : Incompressible u.seed :=
  reconstruct_incompressible u.weighted_orthogonal

/-- The threshold beyond which every active mode lies in the central frequency slab. -/
def threshold (φ : TimeProfile) (u : Spectrum) : ℝ := max 1 (φ.radius / u.radius)

/-- Exact current recovery for every separated temporal and spatial factor. -/
theorem separated_current (φ : TimeProfile) (u : Spectrum) {K : ℝ}
    (hK : threshold φ u ≤ K) (s : ℝ) (y : Vel) :
    (∫ z : Vel, average φ.value (amplitude u.seed) K (y + s • z,z) • z) =
      φ.value s • u.field y := by
  have hk : 1 ≤ K := (le_max_left _ _).trans hK
  have hp := zero_lt_one.trans_le hk
  have hr : φ.radius ≤ K * u.radius := (div_le_iff₀ u.pos).mp ((le_max_right _ _).trans hK)
  apply PiLp.ext
  intro i
  rw [average_current φ.value u.seed u.seed_incompressible hk, PiLp.smul_apply, smul_eq_mul,
    Spectrum.field, synthesis_apply]
  refine scalar_exact hp φ.band (u := u.modes i) (g := u.weighted i)
    (fun k h => ?_) (u.weighted_apply i) s y
  exact ⟨u.pos.trans_le (u.lower i k h), hr.trans
    (mul_le_mul_of_nonneg_left (u.lower i k h) hp.le)⟩

/-- The right inverse in §3 on the separated dense class. -/
def separated (φ : TimeProfile) (u : Spectrum) : Packet where
  U s := φ.value s • u.field
  A := average φ.value (amplitude u.seed)
  K₀ := threshold φ u
  one_le := le_max_left _ _
  U_mem s := u.mem.smul _
  A_smooth _ hK := average_smooth _ _ ((le_max_left _ _).trans hK)
  support _ hK y z := average_support _ _ (amplitude_shell u.seed)
    ((le_max_left _ _).trans hK) (y,z)
  P_zero _ hK := average_mass _ _ u.seed_incompressible
    (zero_lt_one.trans_le ((le_max_left _ _).trans hK))
  J_eq _ hK := separated_current φ u hK
  bound j L := by
    obtain ⟨C, hC, he⟩ := average_bound φ.value _ (amplitude_shell u.seed) j L
    exact ⟨C, hC, fun K hK => he K ((le_max_left _ _).trans hK)⟩
  joint_bound j L := by
    obtain ⟨C, hC, he⟩ := average_joint_bound φ.value _ (amplitude_shell u.seed) j L
    exact ⟨C, hC, fun K hK => he K ((le_max_left _ _).trans hK)⟩

/-- The temporal factor and spatial field realised by the constructed packet. -/
@[simp] theorem separated_U (φ : TimeProfile) (u : Spectrum) (s : ℝ) :
    (separated φ u).U s = φ.value s • u.field := rfl

end BoltzmannBlowup.Fluid.Lift
