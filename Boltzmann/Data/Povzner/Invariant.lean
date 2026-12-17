module

public import Boltzmann.Data.Povzner.Truncation
public import Boltzmann.Data.Conservation

/-!
# Bounded approximations of the collision invariants

For conservation in §5 we clip each invariant to [−m,m]. Quadratic conservation
provides an integrable bound independent of m at fixed regularisation. For each
incoming pair the clipped jump vanishes exactly as soon as m exceeds the total
incoming squared brackets.

For Theorem 1 (`theo:main` (i)), the principal declarations are `Invariant`,
`invariant_mass`, `invariant_momentum`, `invariant_energy` and
`Invariant.angularJump_clip_eventually`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- A continuous collision invariant with at most quadratic growth. -/
structure Invariant (ψ : Vel → ℝ) : Prop where
  /-- Continuity needed for the bounded weak formulation. -/
  continuous : Continuous ψ
  /-- Mass and energy dominate the observable. -/
  quadratic : QuadraticObservable ψ
  /-- Pair invariance under elastic collisions. -/
  elastic : ∀ v w u y : Vel, u + y = v + w →
    bracket u ^ 2 + bracket y ^ 2 = bracket v ^ 2 + bracket w ^ 2 →
      ψ u + ψ y = ψ v + ψ w

/-- Invariance of mass. -/
theorem invariant_mass : Invariant (fun _ => 1) :=
  ⟨continuous_const, mass_observable, fun _ _ _ _ _ _ => rfl⟩

/-- Invariance of each momentum component. -/
theorem invariant_momentum (i : Fin 3) : Invariant (fun v => v i) :=
  ⟨by fun_prop, momentum_observable i, fun _ _ _ _ h _ =>
    congrArg (fun v : Vel => v i) h⟩

/-- Invariance of kinetic energy. -/
theorem invariant_energy : Invariant (fun v => ‖v‖ ^ 2) := by
  refine ⟨by fun_prop, energy_observable, ?_⟩
  intro v w u y _ h
  simp only [bracket_sq] at h
  linarith only [h]

/-- Bounded replacement for a signed observable. -/
def clip (ψ : Vel → ℝ) (m : ℕ) (v : Vel) : ℝ :=
  max (-(m : ℝ)) (min (ψ v) m)

/-- Every clipped observable is bounded by its clipping level. -/
theorem clip_abs_le (ψ : Vel → ℝ) (m : ℕ) (v : Vel) : |clip ψ m v| ≤ m :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_right _ _)⟩

namespace Invariant

variable {ψ : Vel → ℝ} (h : Invariant ψ)

include h

/-- Quadratic bound in bracket notation. -/
theorem bound (v : Vel) : |ψ v| ≤ bracket v ^ 2 := by
  rw [bracket_sq]
  exact h.quadratic.2 v

/-- Clipping preserves continuity. -/
theorem continuous_clip (m : ℕ) : Continuous (clip ψ m) :=
  continuous_const.max (h.continuous.min continuous_const)

/-- The same quadratic bound controls the clipped functions. -/
theorem clip_bound (m : ℕ) (v : Vel) : |clip ψ m v| ≤ bracket v ^ 2 := by
  have hb := abs_le.mp (h.bound v)
  apply abs_le.mpr
  unfold clip
  exact ⟨le_max_of_le_right (le_min hb.1
    ((neg_nonpos.mpr (sq_nonneg _)).trans (Nat.cast_nonneg m))),
    max_le ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans (sq_nonneg _))
      ((min_le_left _ _).trans hb.2)⟩

/-- A sufficiently high clipping level leaves the observable unchanged. -/
theorem clip_eq {m : ℕ} (v : Vel) (hm : bracket v ^ 2 ≤ m) : clip ψ m v = ψ v := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((h.bound v).trans hm)
  rw [clip, min_eq_left h₂, max_eq_right h₁]

/-- Pointwise approximation by clipping. -/
theorem tendsto_clip (v : Vel) :
    Tendsto (fun m : ℕ => clip ψ m v) atTop (𝓝 (ψ v)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (bracket v ^ 2))] with m hm
  exact (h.clip_eq v hm).symm

private theorem pair_clip_bound (m : ℕ) (v w : Vel) :
    |clip ψ m v + clip ψ m w| ≤ bracket v ^ 2 + bracket w ^ 2 :=
  (abs_add_le _ _).trans (add_le_add (h.clip_bound m v) (h.clip_bound m w))

private theorem pair_clip_eq (m : ℕ) (v w : Vel) (hm : bracket v ^ 2 + bracket w ^ 2 ≤ m) :
    clip ψ m v + clip ψ m w = ψ v + ψ w := by
  rw [h.clip_eq v ((le_add_of_nonneg_right (sq_nonneg _)).trans hm),
    h.clip_eq w ((le_add_of_nonneg_left (sq_nonneg _)).trans hm)]

omit h in
private theorem energy (v w ω : Vel) (ρ : ℝ) (hω : ‖ω‖ = 1) (hp : ⟪v - w, ω⟫ = 0) :
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    bracket (postV v w σ) ^ 2 + bracket (postW v w σ) ^ 2 = bracket v ^ 2 + bracket w ^ 2 := by
  simpa only [gauge_velocity] using gauge_post_sum 0 v w ω 1 ρ hω hp

/-- The unaveraged clipped jump is bounded by the pair energy. -/
theorem jump_clip_bound (m : ℕ) (v w ω : Vel) (ρ : ℝ)
    (hω : ‖ω‖ = 1) (hp : ⟪v - w, ω⟫ = 0) :
    |jump (clip ψ m) v w ρ ω| ≤ 2 * (bracket v ^ 2 + bracket w ^ 2) := by
  dsimp only [jump]
  apply (abs_sub _ _).trans
  apply (add_le_add (h.pair_clip_bound m _ _) (h.pair_clip_bound m v w)).trans_eq
  rw [energy v w ω ρ hω hp, two_mul]

/-- The clipped jump vanishes for sufficiently high clipping levels. -/
theorem jump_clip_eq {m : ℕ} (v w ω : Vel) (ρ : ℝ)
    (hω : ‖ω‖ = 1) (hp : ⟪v - w, ω⟫ = 0) (hm : bracket v ^ 2 + bracket w ^ 2 ≤ m) :
    jump (clip ψ m) v w ρ ω = 0 := by
  have he := energy v w ω ρ hω hp
  dsimp only [jump]
  rw [h.pair_clip_eq m v w hm, h.pair_clip_eq m _ _ (he.trans_le hm),
    h.elastic v w _ _ (collision_momentum _ _ _) he, sub_self]

/-- The clipped angular increments are uniformly dominated by the
pair energy times a fixed angular constant. -/
theorem angularJump_clip_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) (v w : Vel) :
    |angularJump μ (clip ψ m) v w| ≤ capConst 0 μ * (bracket v ^ 2 + bracket w ^ 2) := by
  let b := bracket v ^ 2 + bracket w ^ 2
  have hb : 0 ≤ b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Real.norm_eq_abs, capConst]
  apply (norm_integral_le_of_norm_le_const (C := 2 * b) ?_).trans
  · change 2 * b * μ.real Set.univ ≤ 2 ^ (0 + 3) * μ.real Set.univ * b
    norm_num
    linarith only [mul_nonneg hb (measureReal_nonneg (μ := μ) (s := Set.univ))]
  filter_upwards with ρ
  refine (norm_integral_le_of_norm_le_const (C := 2 * b) ?_).trans_eq (by simp)
  filter_upwards [ae_azimuth (v - w)] with ω hω
  rw [Real.norm_eq_abs]
  exact h.jump_clip_bound m v w ω ρ hω.1 hω.2

/-- The integrated jump vanishes eventually at every fixed pair. -/
theorem angularJump_clip_eventually (μ : Measure ℝ) (v w : Vel) :
    ∀ᶠ m : ℕ in atTop, angularJump μ (clip ψ m) v w = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (bracket v ^ 2 + bracket w ^ 2))] with m hm
  apply integral_eq_zero_of_ae
  filter_upwards with ρ
  apply integral_eq_zero_of_ae
  filter_upwards [ae_azimuth (v - w)] with ω hω
  exact h.jump_clip_eq v w ω ρ hω.1 hω.2 hm

end Invariant
end Boltzmann.Povzner
