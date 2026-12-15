module

public import BoltzmannBlowup.TorusChallenge.Main

/-!
# The proof of Theorem 1 of the periodic paper in the Palomar statement

Theorem 1 (`theo:main`) is proved by `BoltzmannBlowup.torus_challenge_statement`.
The statement below is that of `Challenge.lean`, with its definitions imported from
`BoltzmannBlowup.TorusChallenge.Statement` through the proof module.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupTorusChallenge

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

/-- **Theorem 1.** There are a threshold `ε₀ > 0`, a numerical constant `C` and for every
time `T` a constant `C_T`, none of them depending on the amplitude, such that for every
amplitude `0 < d ≤ ε₀` the following hold, with `s* = 15/4`.

1. The datum (1.2) is strictly positive, periodic, real analytic, of finite energy and in `H^{s*}`.
2. Its solution is periodic, strictly positive and a conservative mild solution on every
   finite time interval, and the integrated equation holds along every characteristic for
   all times. It is unique almost everywhere among nonnegative conservative mild solutions.
3. The solution is continuous, has finite absolute entropy and is continuous in
   `L¹(V² dx dv)`. On finite time intervals `f ≤ C_T d B(V)` and `∫₀ᵀ ‖ρ_f(t)‖_∞ dt < ∞`.
   Globally `f ≤ C d`.
4. The solution is `C¹` before time one, all its `(x,v)` derivatives through order eight
   are continuous there, both collision integrals converge absolutely at every point, and
   (1.1) holds pointwise along every characteristic.
   It is continuous with values in `H^{s*}` on `[0,2]`.
5. At the origin the density tends to `+∞` and the time derivative tends to `-∞`
   at zero velocity as in (1.3).
6. For every open neighbourhood `U` of `0`, every `1/2 < α < 1`, every cutoff `χ` and
   every `4 < s ≤ 8`, the norms in (1.4) and (1.5) tend to infinity as time tends to one
   from below. They are finite at each earlier time and infinite at time one, the
   latter for all `s > 4`.
7. The endpoint bounds: on `[0,2]` every slice is `C²` in position and its `C^{2,1/2}` norm
   is at most `C d`, uniformly in velocity and time, and `χ f ∈ C([0,2], H⁴)`. -/
theorem periodic_focusing :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∃ C_T : ℝ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₀ →
    (∀ x v, 0 < initialDatum d x v) ∧
    (∀ x v (k : Fin 3 → ℤ), initialDatum d (x + latticePoint k) v = initialDatum d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum d z.1 z.2) univ ∧
    Integrable (fun z : R3 × R3 => ‖z.2‖ ^ 2 * initialDatum d z.1 z.2) torusMeasure ∧
    phaseSobolevSq (15 / 4) (initialDatum d) < ⊤ ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum d x v) ∧
      Periodic f ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild d T f) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ y v, MildLine d T f y v) ∧
      (∀ (T : ℝ) (g : Density), ConservativeMild d T g →
        ∀ᵐ p : ℝ × R3 × R3 ∂(volume.restrict (Icc 0 T)).prod torusMeasure,
          f p.1 p.2.1 p.2.2 = g p.1 p.2.1 p.2.2) ∧
      ContinuousOn (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) ∧
      (∀ t ∈ Ici (0 : ℝ),
        Integrable (fun z : R3 × R3 => f t z.1 z.2 * Real.log (f t z.1 z.2)) torusMeasure) ∧
      (∀ t₀ ∈ Ici (0 : ℝ), Tendsto
        (fun t => ∫ z : R3 × R3, V z.2 ^ 2 * |f t z.1 z.2 - f t₀ z.1 z.2| ∂torusMeasure)
        (𝓝[Ici 0] t₀) (𝓝 0)) ∧
      (∀ T : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ C_T T * d * B v) ∧
      (∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x, sliceDensity (f t x) ≤ M t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, f t x v ≤ C * d) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : R3 × R3 => f t z.1 z.2)) ∧
      (∀ j ≤ 8, ContinuousOn (fun p : ℝ × R3 × R3 =>
        iteratedFDeriv ℝ j (fun z : R3 × R3 => f p.1 z.1 z.2) p.2) (Ico 0 1 ×ˢ univ)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt (f t (y + t • v)) v) (Ici 0) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq (15 / 4) (f t) < ⊤) ∧
      (∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
        (fun t => phaseSobolevSq (15 / 4) (fun x v => f t x v - f t₀ x v))
        (𝓝[Icc 0 2] t₀) (𝓝 0)) ∧
      Tendsto (fun t => sliceDensity (f t 0)) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => deriv (fun s => f s 0 0) t) (𝓝[<] 1) atBot ∧
      (∀ U : Set R3, IsOpen U → (0 : R3) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
        Tendsto (fun t => holderNorm α U (fun x => f t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => f t x 0) < ⊤) ∧
        holderNorm α U (fun x => f 1 x 0) = ⊤) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ s : ℝ, 4 < s → s ≤ 8 →
          Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * f t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
          ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * f 1 x v) = ⊤) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ v, ContDiff ℝ 2 (fun x => f t x v) ∧
        holderNorm (1 / 2) univ (fun x => f t x v) ≤ ENNReal.ofReal (C * d)) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
          (fun t => phaseSobolevSq 4 (fun x v => χ x v * (f t x v - f t₀ x v)))
          (𝓝[Icc 0 2] t₀) (𝓝 0)) := by
  exact BoltzmannBlowup.torus_challenge_statement

end BoltzmannBlowupTorusChallenge
