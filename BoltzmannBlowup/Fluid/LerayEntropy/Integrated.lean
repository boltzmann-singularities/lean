module

public import BoltzmannBlowup.Fluid.LerayEntropy.Hermite

/-!
# Incompressibility and viscous stress on time slabs

The leading equation of Remark 4 in `sec:conclude` with velocity
tests one and the traceless quadratic now yields two fluid identities.
The velocity gradient has not yet been constructed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open LerayAveraging (slab)
open Pressure (D)

variable {ψ : Vel → ℝ} {U C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}

private theorem jump_one (p : Pair) : jumpTest (fun _ => 1) p = 0 := by
  have he : sqrtM (afterPair p).1 * sqrtM (afterPair p).2 =
      sqrtM (beforePair p).1 * sqrtM (beforePair p).2 := Regular.sqrtM_pair _ _
  simp only [jumpTest,Spectral.jump,Spectral.sum,weighted,mul_one,he,sub_self]

private theorem test_one (i : Fin 3) :
    (∫ z, probe volume h (D i ψ) (transportTest (fun _ => 1) i) z ∂slab U) =
      (1/2:ℝ) * tested (velocity h) (D i ψ) U i := by
  simp only [transportTest,mul_one]
  exact action_coord ..

/-- Vanishing divergence integrated over every finite slab. -/
theorem divergence (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) :
    (∑ i, tested (velocity h) (D i ψ) U i) = 0 := by
  have he := polynomial_identity hc hf hU hs (Function.HasTemperateGrowth.const (1:ℝ))
  have hz (z : ST) : probe collisionVolume q ψ (jumpTest (fun _ => 1)) z = 0 := by
    simp only [probe,jump_one,mul_zero,integral_zero]
  simp only [test_one,hz,integral_zero,← Finset.mul_sum] at he
  linarith only [he]

private theorem contraction {u : Field} (i j : Fin 3)
    (hd : (∑ k, tested u (D k ψ) U k) = 0) :
    4 * (∑ k, 1/2 * (delta j k * tested u (D k ψ) U i +
      delta i k * tested u (D k ψ) U j -
      2/3 * delta i j * tested u (D k ψ) U k)) =
      2 * (tested u (D i ψ) U j + tested u (D j ψ) U i) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hd]
  simp [delta,ite_mul]
  ring

/-- The collision stress equals the symmetrized derivative with viscosity two,
on each slab and in the distributional sense in space. -/
theorem viscous (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (i j : Fin 3) :
    (∫ z, stressField q i j z * ψ z.2 ∂slab U) =
      2 * (tested (velocity h) (D i ψ) U j + tested (velocity h) (D j ψ) U i) := by
  have he := polynomial_identity hc hf hU hs (temperate_stress (axis i) (axis j))
  simp_rw [fun k => action_stress hc hf hU (hs.derivative k) i j k] at he
  rw [contraction i j (divergence hc hf hU hs)] at he
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae <| ae_of_all _ fun z => mul_comm ..

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
