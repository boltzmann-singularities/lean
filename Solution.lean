module

public import BoltzmannBlowup.ChallengeStatement.Main

/-!
# The proof of Theorem 1 and Remarks 2–3 in the Palomar statement

Theorem 1 (`theo:main`) and Remarks 2–3 (`rem:sobolev`, `rem:schwartz`) are proved by
`BoltzmannBlowup.challenge_statement`. The statement below is that of
`Challenge.lean`, with its definitions imported from
`BoltzmannBlowup.ChallengeStatement.Statement` through the proof module.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupChallenge

open Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff

/-- **Theorem 1 and Remarks 2–3.** For every hard potential exponent `0 ≤ γ ≤ 1`, including the constant
kernel and hard spheres, the same numerical amplitude threshold `2⁻¹⁶` suffices.

1. The datum (1.2) is strictly positive, real analytic and in `C_b^⌊p/a⌋ ∩ H^sγ`.
2. Its solution is positive, smooth up to the initial time and continuous in `H^sγ`
   before focusing. It satisfies (1.1) along every characteristic, with a right derivative
   at time zero.
3. The same density is a conservative mild solution on every finite time interval. It satisfies the
   pointwise bound and has finite mass, energy, spatial second moment and absolute entropy.
   Nonnegative conservative mild competitors agree almost everywhere before time one.
4. At the origin the collision frequency tends to `+∞` and the time derivative tends to
   `-∞` as in (1.3). The order-`m` derivative in the first spatial coordinate is unbounded
   in every neighbourhood of `(t,x) = (1,0)` at zero velocity, even along the first axis.
5. The same solution has the mixed Sobolev loss (1.4) for every spatial order above
   the stated threshold. This holds locally for every cutoff and globally up to the
   initial order. At the endpoints we also record the hard-sphere and constant-kernel
   examples and the distinction between bounded and divergent density.
6. The solution operator in Remark 3 satisfies (1.5), the exact focusing criterion,
   smooth global evolution for Schwartz data and the estimates (1.6). The local
   mixed norms of the truncated solutions grow without bound as the cutoff increases. -/
theorem finite_time_focusing :
    0 < (1 / 2 ^ 16 : ℝ) ∧
    (∀ γ ε : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < ε → ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ^ 16 ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      phaseNorm (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) < ε ∧
      (∫ z : R3 × R3, ‖z.2‖ ^ 2 * initialDatum γ d z.1 z.2 ∂volume.prod volume) < ε) ∧
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ R₀ ∧
    ∀ γ d : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < d → d ≤ 1 / 2 ^ 16 →
    (∀ x v, 0 < initialDatum γ d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
    ContDiff ℝ (⌊tailPower γ / widthPower γ⌋₊ : ℕ)
      (fun z : R3 × R3 => initialDatum γ d z.1 z.2) ∧
    (∀ j : ℕ, j ≤ ⌊tailPower γ / widthPower γ⌋₊ →
      ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (fun p : R3 × R3 => initialDatum γ d p.1 p.2) z‖ ≤ M) ∧
    MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum γ d x v) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * B γ v) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R3 × R3 => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ) ∧
      ContinuousSobolev (sobolevOrder γ) f ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision γ (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt γ (f t (y + t • v)) v) (Ico 0 1) t) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild γ d T f) ∧
      (∀ t ∈ Ici (0 : ℝ), FiniteMoments f t) ∧
      (∀ g : Density, (∀ T ∈ Ico (0 : ℝ) 1, MildCompetitor γ d T g) →
        (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2)
          =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
            (fun p => g p.1 p.2.1 p.2.2)) ∧
      Tendsto (fun t => ∫ w : R3, ‖w‖ ^ γ * f t 0 w) (𝓝[<] 1) atTop ∧
      Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] 1) atBot ∧
      (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (derivativeOrder γ) (axisTrace f t) r|) ∧
      (∀ χ : R3 × R3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ᶠ z in 𝓝 (0 : R3 × R3), χ z = 1) →
        ∀ s : ℝ, mixedThreshold γ < s → MixedLoss f s χ) ∧
      (∀ s : ℝ, mixedThreshold γ < s → s ≤ sobolevOrder γ → MixedLoss f s (fun _ => 1)) ∧
      ((∃ s : ℝ, mixedThreshold γ < s ∧ s ≤ sobolevOrder γ) ↔ 1 / 8 < γ) ∧
      (γ = 1 → MixedLoss f 6 (fun _ => 1)) ∧
      (γ = 0 → ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r r' : ℝ, |r| < δ ∧ |r'| < δ ∧ r < r' ∧
          M < |iteratedDeriv 2 (axisTrace f t) r' - iteratedDeriv 2 (axisTrace f t) r| /
            |r' - r| ^ (3 / 4 : ℝ)) ∧
      (γ = 0 → Tendsto (fun t => ∫ w : R3, f t 0 w) (𝓝[<] 1) atTop) ∧
      (0 < γ → Integrable (B γ) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x,
        Integrable (f t x) ∧ 0 ≤ (∫ w : R3, f t x w) ∧
        (∫ w : R3, f t x w) ≤ 2 * d * ∫ w : R3, B γ w) ∧
      SchwartzConclusion γ d C c R₀ f := by
  exact BoltzmannBlowup.challenge_statement

end BoltzmannBlowupChallenge
