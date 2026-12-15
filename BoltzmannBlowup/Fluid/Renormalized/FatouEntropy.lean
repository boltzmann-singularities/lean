module

public import BoltzmannBlowup.Fluid.Renormalized.FatouRate

/-!
# The entropy inequality for the uncapped solution

For Remark 4, `sec:conclude`, combine the lower bounds on the
terminal entropy and the cumulative production. Their sum is bounded
by the common initial entropy. `Approximation.limit_entropy` includes
all the integrability and finite-production clauses in Definition 2.1
and Theorem 2.2 of GSR.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Global

open Renormalized

variable {ε U t : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- The entropy at each time plus the cumulative entropy production
is at most the entropy of the restart datum. -/
theorem Approximation.limit_inequality (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (ht : 0 ≤ t) :
    entropy (G t) + (ε^2)⁻¹ * (∫ s in Icc 0 t, Moments.dissipation (G s)) ≤
      entropy (G 0) := by
  have hs := (ha.lower_entropy hl ht).2
  have hd := (ha.lower_production hl hc ht).2.1
  refine (hs.add (hd.scale (inv_pos.mpr (pow_pos ha.knudsen 2)))).le (fun i => ?_)
  rw [hl.initial]
  exact ((ha.solution i).entropy_identity (ha.spatial i) ht).trans_le (ha.initial_entropy i)

/-- The full entropy law, including absolute integrability of
production on almost every slice and time integrability of dissipation. -/
theorem Approximation.limit_entropy (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (hU : 0 ≤ U) : Renormalized.Entropy ε 0 U G := by
  obtain ⟨hi,_,hp⟩ := ha.lower_production hl hc hU
  exact ⟨fun _ ht => (ha.limit_slice hl ht.1).integrable,hp,
    hi.prod_right_ae,hi.integral_prod_left,fun _ ht => ha.limit_inequality hl hc ht.1⟩

end BoltzmannBlowup.Fluid.Global
