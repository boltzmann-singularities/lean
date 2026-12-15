module

public import BoltzmannBlowup.Torus.Global.RescaledEnergy
public import BoltzmannBlowup.Torus.Global.RescaledEntropy

/-!
# The entropy inequality for the local solution

`localSol_entropy_le`: for short time steps the entropy of the local solution
of §5.1 (`sec:global`) does not exceed that of its datum, as on the slab
(`slab_entropy`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- §5.1, H-theorem. For small `l` the entropy of the local solution does not exceed
that of `f₀`: as `slab_entropy` (`Torus/Conservation/Entropy.lean`), by the chain rule along
characteristics, invariance of `𝕋³ × ℝ³` under free transport and the H-theorem for the
constant kernel, with `|log f| ≲ V²` and the energy bound for integrability
(`LocalRescaledLate.entropy_le`). -/
theorem localSol_entropy_le (d A M : ℝ) (hd : 0 < d) : ∃ h₃ : ℝ, 0 < h₃ ∧ ∀ l : ℝ, 0 < l → l ≤ h₃ →
    ∀ t₀ : ℝ, 2 ≤ t₀ → ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ →
      ∀ t ∈ Icc t₀ (t₀ + 2 * l),
        (∫ z, localSolution t₀ l f₀ t z.1 z.2 * Real.log (localSolution t₀ l f₀ t z.1 z.2) ∂phase) ≤
          ∫ z, f₀ z.1 z.2 * Real.log (f₀ z.1 z.2) ∂phase := by
  obtain ⟨Cd, Cg, h, hh, hset⟩ := localRescaled_setup d A M hd
  refine ⟨h, hh, fun l hl hlh t₀ ht₀ f₀ hf₀ t ht => ?_⟩
  have hs := hset l hl hlh t₀ ht₀ f₀ hf₀
  obtain ⟨C, hC⟩ := hs.log_bound
  have hlow : ∀ z : Vel × Vel, ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc t₀ (t₀ + 2 * l),
      m ≤ localSolution t₀ l f₀ s (z.1 + s • z.2) z.2 := by
    intro z
    refine ⟨Real.exp (-(2 * (l * A * d) * (2 * Cd))) * f₀ (z.1 + t₀ • z.2) z.2,
      mul_pos (Real.exp_pos _) (hf₀.pos _ _), fun s hs' => ?_⟩
    have h3 := (hs.bounds hs' (z.1 + s • z.2) z.2).2.2
    have e : z.1 + s • z.2 - (s - t₀) • z.2 = z.1 + t₀ • z.2 := by module
    rwa [e] at h3
  have hE := hs.localRescaled_late.entropy_le (C := C)
    (fun s hs' x v => ⟨hs.pos hs' x v, hC s hs' x v⟩) hlow ht
  simpa only [hs.init] using hE

end BoltzmannBlowup.Torus
