module

public import BoltzmannBlowup.Torus.Regularity.Input
public import BoltzmannBlowup.Torus.Regularity.Density
public import BoltzmannBlowup.Torus.Regularity.Gain

/-!
# Regularity of the collision term (§3.1–§3.2)

With the constant kernel `Q(g,g) = Q⁺(g,g) - g ρ_g`. The density factor is
phase regular by `eq:density` (3.1) (`collReg_loss_regular`, `Torus/Regularity/Density.lean`),
the gain by `eq:dergain` (3.2) (`collReg_gain_regular`, `Torus/Regularity/Gain.lean`),
and products and differences of phase-regular families are phase regular
(`Torus/Regularity/Family.lean`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- Qualitative form of (3.1)–(3.2): if `g` is phase regular before the
focus and its weighted jet norm `N_8` is bounded on every `[0,S]`, `S < 1`,
then the collision term `Q(g,g) = Q⁺(g,g) - g ρ_g` is phase regular. -/
theorem collision_regular {g : Gas} (hg : PhaseRegular g)
    (hjet : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) :
    PhaseRegular (collisionGas g) :=
  collReg_family_sub (collReg_gain_regular hg hjet) (collReg_family_mul hg (collReg_loss_regular hg hjet))

end BoltzmannBlowup.Torus
