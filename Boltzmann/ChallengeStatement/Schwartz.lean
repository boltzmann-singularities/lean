module

public import Boltzmann.ChallengeStatement.Original
public import Boltzmann.Fast.Classical
public import Boltzmann.Data.SchwartzEvolution

/-!
# The Schwartz corollary in the original scattering variables

The corollary of §6 is stated on the entire closed slab. We identify
the original scattering integral even at time one, and derive rapid
decay of every mixed time and phase derivative for each fixed R.

Section 6 (`sec:consequences`). See `SchwartzApproximation.physical`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}

/-- The original operator and joint rapid decay in the Schwartz approximation. -/
theorem SchwartzApproximation.physical (h : SchwartzApproximation p γ s L)
    (hp : Parameters p γ s N) : BoltzmannChallenge.SchwartzApproximation p γ s N L.β := by
  obtain ⟨r, c, C, F, hr, hc, hC, he, hs, hb⟩ := h
  refine ⟨r, c, C, F, hr, hc, hC, ?_, hs, hb⟩
  intro R hR ε hε
  obtain ⟨hsol, hf, hd⟩ := he R hR ε hε
  have hj := SchwartzJets.of_rapid (Fast.jets_of_smoothOn (by norm_num : (0 : ℝ) < 2)
    (f := F R ε) hf) hd
  obtain ⟨B, hB, htail⟩ := hj.decay [] 0 p (by linarith [hp.p_gt])
  refine ⟨hsol.physical hp (Subset.refl _) ?_ hB ?_, hf, ?_⟩
  · exact fun _ ht => Fast.classical_slab hp L hsol hf hd ht
  · intro t ht x w
    have h' : ‖F R ε t x w‖ ≤ B / (1 + ‖x‖) ^ 0 * bracket w ^ (-p) :=
      htail t ht x w
    simpa only [pow_zero, div_one, Real.norm_eq_abs] using h'
  · exact fun i => (hsol.rapid_time hp (phaseRegular_of_smooth hf) hd i).1

end Boltzmann
