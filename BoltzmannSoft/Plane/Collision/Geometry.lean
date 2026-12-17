module

public import BoltzmannSoft.Plane.Data.Analytic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Collision geometry and the Gaussian weight

Equations `eq:be`, `eq:line` and `eq:shell` of §2 and the invariant in §2. The outgoing
velocities are defined for every direction, with a unit length hypothesis
on results that need it. The shifted energy identity proves both the
Gaussian identity and conservation of the weight used in the moment
iteration. The factorisation is pointwise, before angular or time integration.

§§1.1 and 2.1, `eq:be` (1.1) and `eq:line` (2.1). Main declarations `partner_on_line`,
`gaussian_invariant` and `gain_on_line`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section

noncomputable section

namespace BoltzmannSoft.Plane

/-- First outgoing velocity in `eq:be`. -/
def postV (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)

/-- Second outgoing velocity in `eq:be`. -/
def postW (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)

/-- Momentum is conserved, including when the relative velocity vanishes. -/
theorem collision_momentum (v w σ : Vel) : postV v w σ + postW v w σ = v + w := by
  unfold postV postW
  module

/-- The outgoing relative velocity has the prescribed direction and speed. -/
theorem collision_relative (v w σ : Vel) :
    postV v w σ - postW v w σ = ‖v - w‖ • σ := by
  unfold postV postW
  module

/-- The sum of squared norms is invariant after a common translation
and scalar multiplication of both velocities. -/
theorem shifted_energy (x v w σ : Vel) (c : ℝ) (hσ : ‖σ‖ = 1) :
    ‖x + c • postV v w σ‖ ^ 2 + ‖x + c • postW v w σ‖ ^ 2 =
      ‖x + c • v‖ ^ 2 + ‖x + c • w‖ ^ 2 := by
  have hs : x + c • postV v w σ + (x + c • postW v w σ) =
      x + c • v + (x + c • w) := by
    unfold postV postW
    module
  have hd : ‖x + c • postV v w σ - (x + c • postW v w σ)‖ =
      ‖x + c • v - (x + c • w)‖ := by
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub,
      collision_relative]
    simp only [norm_smul, hσ, mul_one, Real.norm_of_nonneg (norm_nonneg (v - w))]
  have h := parallelogram_law_with_norm ℝ (x + c • postV v w σ) (x + c • postW v w σ)
  rw [hs, hd] at h
  linarith only [h, parallelogram_law_with_norm ℝ (x + c • v) (x + c • w)]

/-- Kinetic energy is conserved in `eq:be`. -/
theorem collision_energy (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖postV v w σ‖ ^ 2 + ‖postW v w σ‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simpa only [one_smul, zero_add] using shifted_energy 0 v w σ 1 hσ

/-- Squaring removes the square root in the Japanese bracket. -/
theorem bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  unfold bracket
  exact Real.sq_sqrt (by positivity)

/-- The formula `S ± bz` in `eq:shell`, written with the inner product in place
of the cosine. This form also applies when the angular axis is zero. -/
theorem outgoing_brackets (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    bracket (postV v w σ) ^ 2 = (bracket v ^ 2 + bracket w ^ 2) / 2 +
      ‖v - w‖ * inner ℝ (v + w) σ / 2 ∧
    bracket (postW v w σ) ^ 2 = (bracket v ^ 2 + bracket w ^ 2) / 2 -
      ‖v - w‖ * inner ℝ (v + w) σ / 2 := by
  simp only [bracket_sq]
  have h : ‖postV v w σ‖ ^ 2 = (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 +
      ‖v - w‖ * inner ℝ (v + w) σ / 2 := by
    unfold postV
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      mul_pow, norm_add_sq_real (v + w), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (norm_nonneg (v - w)), hσ, mul_one]
    linarith only [parallelogram_law_with_norm ℝ v w]
  constructor <;> linarith only [h, collision_energy v w σ hσ]

/-- The weight `P_s` in the proof of conservation in §2. -/
def momentWeight (s : ℝ) (x v : Vel) : ℝ := bracket v ^ 2 + ‖x - s • v‖ ^ 2

/-- Conservation of the moment weight at a fixed spacetime point. -/
theorem moment_invariant (s : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    momentWeight s x (postV v w σ) + momentWeight s x (postW v w σ) =
      momentWeight s x v + momentWeight s x w := by
  have h := shifted_energy x v w σ (-s) hσ
  simp only [neg_smul, ← sub_eq_add_neg] at h
  simp only [momentWeight, bracket_sq]
  linarith only [h, collision_energy v w σ hσ]

/-- The focusing coordinate `Y_v` in §2. -/
def focusY (t : ℝ) (x v : Vel) : Vel := x + (1 - t) • v

/-- Position at time `s` on the free characteristic through `(t,x,v)`. -/
def flight (t s : ℝ) (x v : Vel) : Vel := x - (t - s) • v

/-- The test Gaussian has a constant argument on the characteristic. -/
theorem focus_on_line (t s : ℝ) (x v : Vel) :
    focusY s (flight t s x v) v = focusY t x v := by
  unfold focusY flight
  module

/-- Argument of the remaining partner Gaussian in `eq:line`. -/
theorem partner_on_line (t s : ℝ) (x v w : Vel) :
    focusY s (flight t s x v) w = focusY t x v + (1 - s) • (w - v) := by
  unfold focusY flight
  module

/-- The product of the two focusing Gaussians is unchanged by the collision. -/
theorem gaussian_invariant (s : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    Real.exp (-‖focusY s x (postV v w σ)‖ ^ 2) * Real.exp (-‖focusY s x (postW v w σ)‖ ^ 2) =
      Real.exp (-‖focusY s x v‖ ^ 2) * Real.exp (-‖focusY s x w‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  unfold focusY
  congr 1
  linarith only [shifted_energy x v w σ (1 - s) hσ]

/-- The transported envelope `W` from `eq:line`. -/
def envelope (k : Kernel) (t : ℝ) (x v : Vel) : ℝ :=
  profile k v * Real.exp (-‖focusY t x v‖ ^ 2)

/-- Factor out the test Gaussian from the gain on the free line, without
dividing by a possibly small weight. The remaining exponential has a
linear argument inside the squared norm as required for `eq:line`. -/
theorem gain_on_line (k : Kernel) (t s : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    envelope k s (flight t s x v) (postV v w σ) *
      envelope k s (flight t s x v) (postW v w σ) =
    profile k (postV v w σ) * profile k (postW v w σ) *
      (Real.exp (-‖focusY t x v‖ ^ 2) *
        Real.exp (-‖focusY t x v + (1 - s) • (w - v)‖ ^ 2)) := by
  unfold envelope
  rw [mul_mul_mul_comm, gaussian_invariant s (flight t s x v) v w σ hσ,
    focus_on_line, partner_on_line]

/-- Strict positivity of the transported weight in (2.2). -/
theorem envelope_pos (k : Kernel) (t : ℝ) (x v : Vel) : 0 < envelope k t x v :=
  mul_pos (profile_pos k v) (Real.exp_pos _)

/-- The Gaussian can be discarded in the upper bound. -/
theorem envelope_le_profile (k : Kernel) (t : ℝ) (x v : Vel) :
    envelope k t x v ≤ profile k v :=
  mul_le_of_le_one_right (profile_pos k v).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- The weighted supremum dominates the ordinary supremum. -/
theorem envelope_le_one (k : Kernel) (t : ℝ) (x v : Vel) : envelope k t x v ≤ 1 :=
  (envelope_le_profile k t x v).trans (profile_le_one k v)

/-- The free density costs at most the amplitude in the weighted norm. -/
theorem free_le_envelope (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (x v : Vel) :
    free k d t x v ≤ d * envelope k t x v := by
  have h : x - t • v + v = focusY t x v := by unfold focusY; module
  rw [free, datum, h, envelope, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _))))) (mul_nonneg hd (profile_pos k v).le)

end BoltzmannSoft.Plane
