module

public import BoltzmannSoft.Parameters
public import BoltzmannSoft.Data.Gaussian
public import BoltzmannSoft.Profile.MovingRay
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Pointwise Gaussian cutoff in (2.10)

At a fixed radial coordinate z > 0 the incoming velocity is τ^(−z) ω.
The collision point follows the j-th parallel line with an arbitrary
observation velocity of norm at most one. Both this velocity and the
sample time can vary with τ. The two exceptional radial values are
the Gaussian threshold and the potential cancellation z = 1 − b.

§2.5, `eq:profile` (2.10). Main declarations `parallel_displacement`, `free_gaussian_cutoff` and
`uniform_free_gaussian_cutoff`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft

/-- Incoming velocity in the rescaled radial integral. -/
def radialVelocity (z : ℝ) (ω : Vel) (τ : ℝ) : Vel :=
  (τ ^ (-z)) • ω

/-- The first coordinate has its usual Euclidean length. -/
theorem profile_axis_norm (r : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 3) r‖ = |r| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Position on the parallel line indexed by j. -/
def parallelPoint (b : ℝ) (j : ℕ) (τ t : ℝ) (v : Vel) : Vel :=
  EuclideanSpace.single (0 : Fin 3) ((j : ℝ) * τ ^ b) + (t - (1 - τ)) • v

/-- Threshold for the original Gaussian of the free datum. -/
def radialCut (k : Kernel) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / (1 + widthExponent k) else b / widthExponent k

private theorem radial_width (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1)
    {z τ : ℝ} (ht : 0 < τ) :
    width k (radialVelocity z ω τ) =
      RadialScale.width (widthExponent k) (1 / 24) τ z := by
  rw [width, bracket, radialVelocity, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht _), hω, mul_one]
  rfl

/-- On the inner side of the cutoff the power margin dominates the
logarithmic multiplier in D. -/
theorem scaled_width_zero (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1)
    {z d : ℝ} (hz : 0 < z) (hd : z * widthExponent k < d) :
    Tendsto (fun τ : ℝ => width k (radialVelocity z ω τ) * τ ^ d) (𝓝[>] 0) (𝓝 0) := by
  refine (RadialScale.width_mul_tendsto_zero (β := 1 / 24) (widthExponent_pos k) hz hd).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ ht
  rw [radial_width k hω ht]

/-- Beyond the threshold the power alone forces the Gaussian to vanish. -/
theorem scaled_width_atTop (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1)
    {z d : ℝ} (hz : 0 < z) (hd : d < z * widthExponent k) :
    Tendsto (fun τ : ℝ => width k (radialVelocity z ω τ) * τ ^ d) (𝓝[>] 0) atTop := by
  refine (RadialScale.width_mul_tendsto_atTop (widthExponent_pos k)
    (by norm_num : (0 : ℝ) ≤ 1 / 24) hz hd).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ ht
  rw [radial_width k hω ht]

/-- Dominant displacement exponent on each parallel line. -/
def sampleExponent (b z : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 - z else min b (1 - z)

/-- Uniform geometry for a bounded observing velocity and any time on
the slab. The lower bound excludes the possible radial cancellation. -/
theorem parallel_displacement {ω : Vel} (hω : ‖ω‖ = 1)
    {b z : ℝ} (hz : 0 < z) (hne : z ≠ 1 - b) (j : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ ^ sampleExponent b z j / 8 ≤
        ‖parallelPoint b j τ t v + (1 - t) • radialVelocity z ω τ‖ ∧
      ‖parallelPoint b j τ t v + (1 - t) • radialVelocity z ω τ‖ ≤
        ((j : ℝ) + 2) * τ ^ sampleExponent b z j :=
  RadialScale.parallel_displacement profile_axis_norm hω hz hne j

/-- The Gaussian converges uniformly in all the remaining variables in
the radial integral for (2.10), including the direction ω. The choice
of scale works for the whole stencil at once. -/
theorem uniform_free_gaussian_cutoff (k : Kernel) {b z η : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (hz : 0 < z) (hcross : z ≠ 1 - b)
    (hcut : ∀ j ≤ differenceOrder k, z ≠ radialCut k b j) (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ ω : Vel, ‖ω‖ = 1 →
      ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
        |Real.exp (-((1 + width k (radialVelocity z ω τ) ^ 2) *
          ‖parallelPoint b j τ t v + (1 - t) • radialVelocity z ω τ‖ ^ 2)) -
            (if z < radialCut k b j then 1 else 0)| < η := by
  refine (eventually_all_finite (Set.finite_Iic (differenceOrder k))).mpr ?_
  intro j hj
  filter_upwards [RadialScale.uniform_gaussian_limit profile_axis_norm (widthExponent_pos k)
    (by norm_num : (0 : ℝ) ≤ 1 / 24) (profile_cutoff_gap k hb hu).1 j hz (Or.inr hcross)
    (hcut j hj) hη, eventually_mem_nhdsWithin] with τ h hτ
  intro ω hω t ht v hv
  rw [radial_width k hω hτ]
  exact h ω hω t ht v hv

/-- The Gaussian in the free term for any moving sample t(τ), v(τ).
This proves the pointwise cutoff at every positive z except the two
specified values. It is independent of the nonlinear solution. -/
theorem free_gaussian_cutoff (k : Kernel) {b z : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {ω : Vel} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => Real.exp (-((1 + width k (radialVelocity z ω τ) ^ 2) *
      ‖parallelPoint b j τ (t τ) (v τ) + (1 - t τ) • radialVelocity z ω τ‖ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut k b j then 1 else 0)) :=
  (RadialScale.moving_gaussian_limit profile_axis_norm (widthExponent_pos k)
    (by norm_num : (0 : ℝ) ≤ 1 / 24) (profile_cutoff_gap k hb hu).1 j hz hcross
    hcut hω hs).congr' (by
      filter_upwards [eventually_mem_nhdsWithin] with τ ht
      rw [radial_width k hω ht]
      rfl)

/-- Normalised free datum in (1.2), including its exact phase argument.
The denominator is positive at every velocity. -/
theorem free_ratio_cutoff (k : Kernel) {ε b z : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {ω : Vel} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => free k ε (t τ) (parallelPoint b j τ (t τ) (v τ))
      (radialVelocity z ω τ) / (ε * profile k (radialVelocity z ω τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut k b j then 1 else 0)) :=
  RadialScale.free_ratio_limit (p := degree k) (W := width k) profile_axis_norm hε
    (widthExponent_pos k) (by norm_num : (0 : ℝ) ≤ 1 / 24)
    (profile_cutoff_gap k hb hu).1 j hz hcross hcut hω hs (fun _ => rfl)

end BoltzmannSoft
