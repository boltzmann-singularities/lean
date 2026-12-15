module

public import BoltzmannBlowup.Fluid.Spectral.StressProjection

/-!
# Stress pairing of the quadratic projected collision term

In the momentum flux of Remark 4 after `sec:conclude`,
`jump_P_square` replaces the quadratic gain of the projected
fluctuation by a linear collision difference. The exact stress
eigenvalue then gives `jump_stress_P` and `nonlinear_stress`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (collisionVolume beforePair afterPair symTensor)
open LerayEntropy (stressMode stress_pair momentum delta)
open Expansion (stress weighted memLp_sqrtM_mul)

/-- For an additive collision invariant, the jump of its square
is minus twice the jump of its two-particle product. -/
theorem jump_P_square (H : Vel → ℝ) (p : Vel × CollisionSpace) :
    jump (fun v => sqrtM v * relative (P H) v ^ 2) p =
      -2 * Energy.jump (P H) (P H) p := by
  let g := relative (P H)
  have h (q : Vel × Vel) : sum (fun v => sqrtM v * g v ^ 2) q +
      2 * symTensor (P H) (P H) q =
        (g q.1 + g q.2) ^ 2 * (sqrtM q.1 * sqrtM q.2) := by
    simp only [g,sum,symTensor]
    rw [← sqrtM_relative (P H) q.1,← sqrtM_relative (P H) q.2]
    ring
  have hg : g (afterPair p).1 + g (afterPair p).2 =
      g (beforePair p).1 + g (beforePair p).2 := (CollisionMode.projected H).law p
  have hs : sqrtM (afterPair p).1 * sqrtM (afterPair p).2 =
      sqrtM (beforePair p).1 * sqrtM (beforePair p).2 := Regular.sqrtM_pair _ _
  have h₁ := h (afterPair p)
  rw [hg,hs] at h₁
  have he := h₁.trans (h (beforePair p)).symm
  unfold jump Energy.jump
  unfold g at he
  linarith only [he]

/-- The quadratic correction to a traceless stress moment is the
negative of the corresponding stress of the projected square. -/
theorem jump_stress_P (H : Vel → ℝ) (i j : Fin 3) :
    -(∫ p, Energy.jump (P H) (P H) p * jump (stressMode i j) p ∂collisionVolume) =
      ∫ v, stress (axis i) (axis j) v * P H v ^ 2 := by
  let T (v) := sqrtM v * relative (P H) v ^ 2
  have ht : MemLp T 2 volume := memLp_sqrtM_mul ((CollisionMode.projected H).growth.pow 2)
  have h := stress_pair ht i j
  have he (v) : T v * stressMode i j v = stress (axis i) (axis j) v * P H v ^ 2 := by
    simp only [T,stressMode,weighted]
    rw [← sqrtM_relative (P H) v]
    ring
  have hp (p) : jump T p = -2 * Energy.jump (P H) (P H) p := jump_P_square H p
  simp_rw [hp,mul_assoc,integral_const_mul] at h
  simp_rw [he] at h
  linarith only [h]

/-- The mixed jump pairing in physical momentum variables. -/
theorem nonlinear_stress (H : Vel → ℝ) (i j : Fin 3) :
    -(∫ p, Energy.jump (P H) (P H) p * jump (stressMode i j) p ∂collisionVolume) =
      (momentum H i * momentum H j - delta i j * (∑ k, momentum H k ^ 2) / 3) / 2 :=
  (jump_stress_P H i j).trans (stress_P H i j)

end BoltzmannBlowup.Fluid.Spectral
