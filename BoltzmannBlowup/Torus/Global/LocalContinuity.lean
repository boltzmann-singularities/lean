module

public import BoltzmannBlowup.Torus.Global.RescaledContinuity

/-!
# Continuity of the local solution

`localSol_continuous`: for short time steps the local solution of §5.1
(`sec:global`) is jointly continuous, as on the slab (`slabSol_continuousOn`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- §5.1, continuity. For small `l` the local solution is jointly continuous on
`[t₀, t₀ + 2l] × 𝕋³ × ℝ³`: as `slabSol_continuousOn` (`Torus/Conservation/Continuity.lean`), the Picard
iterates of the rescaled slab map are continuous (`localRescaled_slabMap_continuousOn`, with the tail
estimates `localRescaled_density_tail`, `localRescaled_gain_tail` after time two) and converge uniformly since `W`
is bounded (`LocalSolSetup.localRescaled_continuousOn`). -/
theorem localSol_continuous (d A M : ℝ) (hd : 0 < d) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ l : ℝ, 0 < l → l ≤ h₁ →
    ∀ t₀ : ℝ, 2 ≤ t₀ → ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ →
      ContinuousOn (fun p : ℝ × Vel × Vel => localSolution t₀ l f₀ p.1 p.2.1 p.2.2)
        (Icc t₀ (t₀ + 2 * l) ×ˢ univ) := by
  obtain ⟨Cd, Cg, h, hh, hset⟩ := localRescaled_setup d A M hd
  exact ⟨h, hh, fun l hl hlh t₀ ht₀ f₀ hf₀ => (hset l hl hlh t₀ ht₀ f₀ hf₀).localRescaled_continuousOn⟩

end BoltzmannBlowup.Torus
