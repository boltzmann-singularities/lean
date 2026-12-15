module

public import BoltzmannBlowup.Fluid.Spectral.ProbeLimit
public import BoltzmannBlowup.Fluid.LerayMicro.Source

/-!
# Divergence-free testing of the kinetic momentum balance

For Remark 4 after `sec:conclude`, `momentum_sum` cancels the scalar
pressure by using the divergence-free constraint on the test field.
The reduced fluxes and the small conservation defect then give
`reduced_limit` on the full slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayEntropy LerayEntropy.Dynamic
open LerayFlight (Probe Scalar Acoustic)
open Pressure (D)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U : ℝ}
    {p : ℕ → Scalar} {W : Probe}

/-- One component of the right hand side of the kinetic momentum balance. -/
def rawMomentum (ε : ℝ) (F : Gas) (W : Probe) (j : Fin 3) (z : ST) :=
  (∑ i, D i (W j) z.2 * transport ε F (coord j) i z) +
    W j z.2 * Dynamic.defect ε F (coord j) z

/-- The same component with a scalar multiple of the identity removed from the flux. -/
def reducedMomentum (ε : ℝ) (F : Gas) (W : Probe) (j : Fin 3) (z : ST) :=
  (∑ i, testedFlux ε F i j (D i (W j)) z) + W j z.2 * Dynamic.defect ε F (coord j) z

/-- Cancellation of the entire pressure term before integration. -/
theorem momentum_sum (hdiv : ∀ x, (∑ i, D i (W i) x) = 0) (ε : ℝ) (F : Gas) (z : ST) :
    (∑ j, rawMomentum ε F W j z) = ∑ j, reducedMomentum ε F W j z := by
  let B := ((∑ k, transport ε F (coord k) k z) -
    (∑ k, velocity (fluct ε F) z.1 z.2 k ^ 2)) / 3
  have he (j i : Fin 3) : D i (W j) z.2 * transport ε F (coord j) i z =
      testedFlux ε F i j (D i (W j)) z + delta i j * (D i (W j) z.2 * B) := by
    unfold testedFlux stressError advective momentumFlux fieldComponent B
    ring
  have hs (j : Fin 3) : rawMomentum ε F W j z =
      reducedMomentum ε F W j z + D j (W j) z.2 * B := by
    unfold rawMomentum reducedMomentum
    simp_rw [he,Finset.sum_add_distrib]
    simp [delta,ite_mul,add_right_comm]
  simp_rw [hs,Finset.sum_add_distrib,← Finset.sum_mul,hdiv,zero_mul,add_zero]

/-- Slab convergence for each component of the reduced balance. -/
theorem reduced_limit (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 < U) (hW : ∀ i, Korn.Kernel (W i)) (j : Fin 3) :
    SlabLimit U (fun n => reducedMomentum (e n) (F n) W j)
      (fun z => ∑ i, limitingFlux h q i j (D i (W j)) z) := by
  have hg := SlabLimit.sum (fun i => flux_limit hc hF ha hU ((hW j).derivative i) i j)
  have he := SlabLimit.of_local (hW j)
    (fun _ hR => hF.defect hU hR (W := coord j) (Or.inr ⟨j,rfl⟩))
  exact (hg.add he).congr (fun n z => rfl) (fun z => add_zero _)

end BoltzmannBlowup.Fluid.Spectral
