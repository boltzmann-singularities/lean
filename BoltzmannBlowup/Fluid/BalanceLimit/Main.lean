module

public import BoltzmannBlowup.Fluid.BalanceLimit.Convection
public import BoltzmannBlowup.Fluid.BalanceLimit.Source
public import BoltzmannBlowup.Fluid.Renormalized.FatouSlice

/-!
# Renormalised kinetic and mass laws after removal of the cap

For the global construction in Remark 4 (`sec:conclude`), the almost
everywhere limits of the phase density, mass and signed collision
operator suffice. The normalised source is locally integrable, and
both laws hold between arbitrary times in the interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global

variable {ε U : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- At every time, the gain and loss integrals in the limit are defined
at almost every phase point. -/
theorem Approximation.limit_collision (ha : Approximation ε f a F) (hl : Limit f F G)
    (_hU : 0 ≤ U) :
    ∀ t ∈ Icc 0 U, ∀ᵐ x, Integrable (G t x) ∧
      ∀ᵐ v, Integrable (QplusTerm (G t x) (G t x) v) collisionMeasure :=
  fun _ ht => Passage.collision_of_entropy (ha.limit_slice hl ht.1)

/-- Local integrability of the full source for every normalisation. -/
theorem Approximation.limit_source_integrable (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (hU : 0 ≤ U) :
    ∀ Γ γ, Renormalized.Normalizer Γ γ → ∀ K : Set Phase, IsCompact K →
      Integrable (Function.uncurry (Renormalized.source γ G))
        ((volume.restrict (Icc 0 U)).prod ((volume.prod volume).restrict K)) :=
  fun _ _ hn K hK => (Passage.source ha hl hc hU hn K hK).limit

/-- The renormalised kinetic law with both boundary integrals, including
the initial trace and every intermediate time. -/
theorem Approximation.limit_kinetic (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (hU : 0 ≤ U) :
    ∀ Γ γ, Renormalized.Normalizer Γ γ → ∀ φ, Renormalized.Test φ →
      Renormalized.Kinetic ε 0 U Γ γ G φ := by
  intro Γ γ hn φ hφ
  obtain ⟨hp,hq⟩ := Passage.admissible (hφ.kinetic ε)
  have ht := Passage.convection ha hl hn.bounded hq hU
  have hs := Passage.source_test (Passage.source ha hl hc hU hn) (ε^2)⁻¹ hφ
  exact Passage.strong_balance
    (R := fun i t z => Renormalized.normalized Γ (F i) t z * φ (t,z))
    (W := fun i t z => Renormalized.normalized Γ (F i) t z * Renormalized.transport ε φ t z +
      (ε^2)⁻¹ * Capped.normalizedSource (a i) γ (F i) t z * φ (t,z))
    (fun i => (ha.solution i).kinetic (ha.spatial i) hU hn hφ)
    (fun _ ht => Passage.boundary ha hl hn.bounded hp ht.1) (ht.add hs)

/-- Local mass conservation follows without any convergence assumption
on collisions. -/
theorem Approximation.limit_mass (ha : Approximation ε f a F) (hl : Limit f F G)
    (hU : 0 ≤ U) :
    ∀ ψ, Renormalized.Test ψ → Renormalized.Mass ε 0 U G ψ :=
  fun _ hψ => Passage.mass ha hl hU hψ

end BoltzmannBlowup.Fluid.Global
