module

public import Landau.Conservation.Drift
public import Landau.Conservation.Source

/-!
# Distributional divergences of the Coulomb kernel

Section 1.1, identities immediately following (1.1) (`eq:Landau`).
`Field.div_K` proves that the first divergence equals −2u / |u|³.
`Field.div_drift` proves that its divergence is −8π times the Dirac
mass. We allow an arbitrary centre w and fields with integrable decay
through their derivatives, for application to the entropy in §4.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Landau.Conservation

/-- The Coulomb matrix is even. -/
theorem K_sub_swap (v w : Vel) (i j : Fin 3) : K (v - w) i j = K (w - v) i j := by
  rw [show v - w = -(w - v) by abel]
  rw [K_neg]

/-- Integration against the translated Coulomb kernel in the first
variable is absolutely convergent for decaying fields. -/
theorem Decays.integrable_K {f : Vel → ℝ} (hf : Decays f) (w : Vel) (i j : Fin 3) :
    Integrable (fun v => K (v - w) i j * f v) := by
  refine (hf.finiteCollision w i j).congr (.of_forall fun v => ?_)
  dsimp only
  rw [K_sub_swap]

namespace Field

variable {f : Vel → ℝ} {df : Fin 3 → Vel → ℝ} (hf : Field f df)
include hf

/-- First distributional divergence of K centred at w, tested against f. -/
theorem div_K (w : Vel) (j : Fin 3) :
    ∑ i, (∫ v, K (v - w) i j * df i v) =
      -(∫ v, coulombDrift j (v - w) * f v) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => (hf.grad i).limit_reg w i j)
    (hf.value.limit_drift w j).neg ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hf.reg_parts hδ w j

/-- Divergence of the Coulomb drift, including the point mass at w. -/
theorem div_drift (w : Vel) :
    ∑ i, (∫ v, coulombDrift i (v - w) * df i v) = 8 * Real.pi * f w := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => (hf.grad i).limit_drift w i)
    ((limit_sourceAvg hf.value.bounded w).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [hf.drift_parts hδ, ← source_convolution hδ]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [show v - w = -(w - v) by abel, source, radius_neg, source]

/-- Second distributional divergence of K. The derivative arrays may be
specified by product rules, so this also applies to nonlinear tests. -/
theorem div_div_K {ddf : Fin 3 → Fin 3 → Vel → ℝ}
    (hd : ∀ j, Field (df j) (fun i => ddf i j)) (w : Vel) :
    ∑ i, ∑ j, (∫ v, K (v - w) i j * ddf i j v) = -(8 * Real.pi * f w) := by
  rw [Finset.sum_comm, ← hf.div_drift, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (hd j).div_K w j

end Field
end Landau.Conservation
