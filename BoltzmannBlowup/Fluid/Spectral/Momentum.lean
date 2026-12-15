module

public import BoltzmannBlowup.Fluid.Spectral.MomentumSum
public import BoltzmannBlowup.Fluid.LerayMicro.Balance

/-!
# Limit of the solenoidal momentum rate

For the fluid limit of Remark 4 after `sec:conclude`,
`Convergence.momentum_rate` passes to the limit in the full right
hand side of the static moment balance. Divergence-free testing
removes the pressure, leaving exactly convection and collision stress.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging LerayFlight Spectral
open Pressure (D)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U : ℝ}
    {p : ℕ → Scalar} {W : Probe}

/-- Convergence of the right side of the integrated momentum balance against
a divergence-free spatial test, on an arbitrary finite time slab. -/
theorem Convergence.momentum_rate (hc : Convergence e F h q) (hF : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 ≤ U) (hW : ∀ i, Korn.Kernel (W i))
    (hdiv : ∀ x, (∑ i, D i (W i) x) = 0) :
    Tendsto (fun n => ∑ j, ∫ z,
      ((∑ i, D i (W j) z.2 * Dynamic.transport (e n) (F n) (Dynamic.coord j) i z) +
        W j z.2 * Dynamic.defect (e n) (F n) (Dynamic.coord j) z) ∂slab U) atTop
      (𝓝 (∑ j, ∑ i, ∫ z, (fieldComponent (velocity h) j z * fieldComponent (velocity h) i z +
        stressField q i j z) * D i (W j) z.2 ∂slab U)) := by
  rcases hU.eq_or_lt with hU|hU
  · subst U
    have hz : slab 0 = 0 := by
      unfold slab
      rw [Measure.restrict_eq_zero.mpr (by simp),Measure.zero_prod]
    simp [hz]
  have hj := reduced_limit hc hF ha hU hW
  have hl := SlabLimit.sum hj
  have hb (n : ℕ) (j : Fin 3) : Integrable (rawMomentum (e n) (F n) W j) (slab U) :=
    (hF.balance hU (W := Dynamic.coord j) (Or.inr ⟨j,rfl⟩) (hW j)).2.1 n
  have hi (j i : Fin 3) : Integrable (limitingFlux h q i j (D i (W j))) (slab U) :=
    (flux_limit hc hF ha hU ((hW j).derivative i) i j).finite
  have ht := hl.tends
  simp_rw [← momentum_sum hdiv, integral_finsetSum _ (fun j _ => hb _ j),
    integral_finsetSum _ (fun j _ => (hj j).finite),
    integral_finsetSum _ (fun i _ => hi _ i)] at ht
  exact ht

end BoltzmannBlowup.Fluid.LerayEntropy
