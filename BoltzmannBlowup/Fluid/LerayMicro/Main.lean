module

public import BoltzmannBlowup.Fluid.LerayMicro.Flights
public import BoltzmannBlowup.Fluid.Spectral.Main

/-!
# Strong microscopic convergence in the Leray limit

Remark 4 (`sec:conclude`). The Maxwell velocity gap, entropy and
short-flight control together imply strong local convergence of the
microscopic part. The cylinder in `Family.micro` restricts only time
and position. No velocity cutoff is needed in its conclusion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging LerayMicro

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C U R τ δ : ℝ}

/-- Strong convergence of the component orthogonal to all five collision modes. -/
theorem Family.micro (h : Family e F C) (hs : Short e (fun n => fluct (e n) (F n))) :
    Vanishes (fun n t x v =>
      fluct (e n) (F n) t x v - Spectral.P (fluct (e n) (F n) t x) v) := by
  obtain ⟨K,hK,hk⟩ := Spectral.gap
  exact vanishes_of_gap hk hK h hs

/-- The energy at positions where ε² times the velocity integral is
appreciable vanishes, for every fixed threshold. -/
theorem Family.high_density (h : Family e F C) (hs : Short e (fun n => fluct (e n) (F n)))
    (hU : 0 < U) (hR : 0 < R) (hτ : 0 < τ) :
    Tendsto (fun n => ∫ z, fraction (e n) τ (fluct (e n) (F n)) z *
      LerayMicro.density (fluct (e n) (F n)) z ∂box U R) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := Spectral.gap
  exact high_density_of_gap hk hK h hs hU hR hτ

/-- The square-root fluctuations have uniformly small velocity tails
on finite time slabs, with all positions included. -/
theorem Family.velocity_tight (h : Family e F C) (hU : 0 < U) (hδ : 0 < δ) :
    ∀ᶠ A in atTop, ∀ n,
      (∫ p, tailEnergy A (fluct (e n) (F n)) p ∂full U) ≤ δ := by
  obtain ⟨K,hK,hk⟩ := Spectral.gap
  exact tight_of_gap hk hK h hU hδ

/-- Short-flight continuity on all velocities. -/
theorem Family.full_short (h : Family e F C) (hs : Short e (fun n => fluct (e n) (F n)))
    (hU : 0 < U) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), ∀ n,
      (∫ p, change (e n) s (fluct (e n) (F n)) p ^ 2 ∂cylinder U R) ≤ δ := by
  obtain ⟨K,hK,hk⟩ := Spectral.gap
  exact all_velocities_of_gap hk hK h hs hU hR hδ

end BoltzmannBlowup.Fluid.LerayEntropy
