module

public import BoltzmannBlowup.Comparison.Data

/-!
# Assumptions for the continuation argument in Remark 3

The last paragraph of `rem:schwartz` concerns solutions of (1.1),
`eq:boltzmann`, before the putative singularity (1.3), `eq:sing`.
The only part of the local Schwartz control used in `ClassicalBeforeFocus`
is rapid decay in phase space, uniform up to each time T < 1. The constants
may tend to infinity as T increases to one. The static estimate
`ContinuationGain` is stated separately, independently of any solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- The pointwise gain estimate needed for the comparison argument.
The loss appears with coefficient one. The two bounds on a single
velocity slice may be taken uniformly over all spatial points. -/
def ContinuationGain (k : Kernel) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Gas) (t : ℝ) (x v : Vel) (A B : ℝ), 0 ≤ A → 0 ≤ B →
    Continuous (f t x) → Integrable (fun w => ‖v - w‖ ^ k.γ * f t x w) →
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure →
    (∀ w, 0 ≤ f t x w) → (∀ w, bracket w ^ (2*n) * f t x w ≤ A) →
    (∀ w, bracket w ^ degree k * f t x w ≤ B) →
    bracket v ^ (2*n) * gain k f f t x v ≤ A * (loss k f t x v + C * B)

/-- Classical solutions remaining rapidly decreasing on compact time
intervals before the singularity, as in Remark 3. Only the equation
along characteristics in the open interval is required. -/
structure ClassicalBeforeFocus (k : Kernel) (f : Gas) : Prop where
  /-- Nonnegative gas on the time interval under consideration. -/
  nonneg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v
  /-- Joint continuity, including at the initial time. -/
  continuous : ContinuousOn (fun q : ℝ × Vel × Vel => f q.1 q.2.1 q.2.2)
    (Ico 0 1 ×ˢ univ)
  /-- Local uniform bounds on the polynomially weighted values. -/
  rapid : ∀ T ∈ Ico (0 : ℝ) 1, ∀ m : ℕ, ∃ R : ℝ, 0 ≤ R ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Vel × Vel, (1 + ‖z‖)^m * f t z.1 z.2 ≤ R
  /-- Both velocity integrals in (1.1) are genuine integrals. -/
  collision : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x v,
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
    Integrable (fun w => ‖v - w‖ ^ k.γ * f t x w)
  /-- Equation (1.1) on every characteristic up to time one. -/
  equation : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y v, HasDerivAt
    (fun s => f s (y + s • v) v) (collisionRhs k f t (y + t • v) v) t

end BoltzmannBlowup
