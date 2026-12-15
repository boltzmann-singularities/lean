module

public import BoltzmannBlowup.Torus.Global.RescaledEnergy

/-!
# Conservation for the local solution

`localSol_conserved`: for short time steps the local solution of §5.1
(`sec:global`) conserves mass, momentum and energy, as on the slab
(`conservation_sol_conserved`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- §5.1, conservation. For small `l` the local solution conserves mass, momentum and
energy, whose values are those of `f₀`, hence of the datum (`LocalData.conserved`): as
`conservation_sol_conserved` (`Torus/Conservation/Laws.lean`), the energy iteration
`E_{n+1} ≤ E(f₀) + 4 l A ε C_d E_n` bounds the energy of the iterates (`LocalSolSetup.localRescaled_energy`),
then the mild equation is integrated over phase space with the collision invariants
(`LocalRescaledLate.conserved`). -/
theorem localSol_conserved (d A M : ℝ) (hd : 0 < d) : ∃ h₂ : ℝ, 0 < h₂ ∧ ∀ l : ℝ, 0 < l → l ≤ h₂ →
    ∀ t₀ : ℝ, 2 ≤ t₀ → ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ →
      ∀ t ∈ Icc t₀ (t₀ + 2 * l), Conserved d (localSolution t₀ l f₀) t := by
  obtain ⟨Cd, Cg, h, hh, hset⟩ := localRescaled_setup d A M hd
  refine ⟨h, hh, fun l hl hlh t₀ ht₀ f₀ hf₀ t ht => ?_⟩
  have hs := hset l hl hlh t₀ ht₀ f₀ hf₀
  exact hs.localRescaled_late.conserved hs.localRescaled_conserved_init ht

end BoltzmannBlowup.Torus
