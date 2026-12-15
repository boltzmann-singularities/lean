module

public import BoltzmannBlowup.Fluid.LerayEntropy.Wick
public import BoltzmannBlowup.Fluid.LerayEntropy.Jump

/-!
# Gram matrices of the transport modes

This computes the exact momentum and dissipation projections used in
the limit of Remark 4, `sec:conclude`. In particular, the trace
subtraction persists in the collision-space Gram matrix.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Expansion

/-- Kronecker symbol on velocity indices. -/
def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Gram matrix of the traceless stress in the Gaussian velocity measure. -/
def covariance (i j k l : Fin 3) : ℝ :=
  delta i k * delta j l + delta i l * delta j k - 2/3 * delta i j * delta k l

/-- The coordinate axes are orthonormal. -/
theorem axes (i j : Fin 3) : ⟪axis i,axis j⟫ = delta i j := by
  rw [inner_axis]
  simp [axis,delta,eq_comm]

/-- A weighted Gaussian moment interpreted as an unweighted pairing. -/
theorem weighted_pair {f g : Vel → ℝ} {r : ℝ}
    (h : Gaussian (fun v => f v * g v) r) :
    (∫ v, weighted f v * weighted g v) = r := by
  refine Eq.trans (integral_congr_ae <| ae_of_all _ fun v => ?_) h.integral
  simp only [weighted, ← sqrtM_sq]
  ring

/-- Gram matrix of the modes representing physical momentum. -/
theorem momentum_gram (i j : Fin 3) :
    (∫ v : Vel, (2 * sqrtM v * v i) * (2 * sqrtM v * v j)) = 4 * delta i j := by
  have h := (gaussian_pair (axis i) (axis j)).scale 4
  rw [← axes]
  refine Eq.trans (integral_congr_ae <| ae_of_all _ fun v => ?_) h.integral
  simp only [inner_axis, ← sqrtM_sq]
  ring

/-- Gaussian covariance of the traceless stress. -/
theorem stress_gram (i j k l : Fin 3) :
    (∫ v, stressMode i j v * stressMode k l v) = covariance i j k l := by
  simpa only [stressMode,covariance,axes] using
    weighted_pair (gaussian_stress_pair (axis i) (axis j) (axis k) (axis l))

/-- Gaussian covariance of the thermal flux. -/
theorem heat_gram (i j : Fin 3) :
    (∫ v, heatMode i v * heatMode j v) = 5/2 * delta i j := by
  simpa only [heatMode,axes] using weighted_pair (gaussian_heat_pair (axis i) (axis j))

/-- Orthogonality of the traceless stress and the thermal flux. -/
theorem stress_heat_gram (i j k : Fin 3) :
    (∫ v, stressMode i j v * heatMode k v) = 0 :=
  weighted_pair (gaussian_stress_heat (axis i) (axis j) (axis k))

/-- The stress eigenvalue with the factor four of the full collision-space norm. -/
theorem stress_pair {t : Vel → ℝ} (ht : MemLp t 2 volume) (i j : Fin 3) :
    (∫ p, Spectral.jump t p * Spectral.jump (stressMode i j) p ∂collisionVolume) =
      2 * ∫ v, t v * stressMode i j v := by
  unfold stressMode
  rw [linear_pair (linear_stress _ _) ht,← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun v => ?_
  simp only [weighted]
  ring

/-- The heat eigenvalue with the same normalization. -/
theorem heat_pair {t : Vel → ℝ} (ht : MemLp t 2 volume) (i : Fin 3) :
    (∫ p, Spectral.jump t p * Spectral.jump (heatMode i) p ∂collisionVolume) =
      4/3 * ∫ v, t v * heatMode i v := by
  unfold heatMode
  rw [linear_pair (linear_heat _) ht,← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun v => ?_
  simp only [weighted]
  ring

/-- Gram matrix of the traceless stress in collision space. -/
theorem stress_jump_gram (i j k l : Fin 3) :
    (∫ p, Spectral.jump (stressMode i j) p * Spectral.jump (stressMode k l) p
      ∂collisionVolume) = 2 * covariance i j k l := by
  rw [stress_pair (stress_mem i j), stress_gram]

/-- Gram matrix of the thermal flux in collision space. -/
theorem heat_jump_gram (i j : Fin 3) :
    (∫ p, Spectral.jump (heatMode i) p * Spectral.jump (heatMode j) p
      ∂collisionVolume) = 10/3 * delta i j := by
  rw [heat_pair (heat_mem i), heat_gram]
  ring

/-- Orthogonality between the stress and heat collision differences. -/
theorem stress_heat_jump_gram (i j k : Fin 3) :
    (∫ p, Spectral.jump (stressMode i j) p * Spectral.jump (heatMode k) p
      ∂collisionVolume) = 0 := by
  rw [heat_pair (stress_mem i j), stress_heat_gram, mul_zero]

end BoltzmannBlowup.Fluid.LerayEntropy
