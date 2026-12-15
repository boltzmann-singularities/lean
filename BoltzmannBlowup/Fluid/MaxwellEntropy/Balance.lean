module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Substitution

/-!
# Detailed balance for the exact preparation

In `sec:regular` the local Maxwellian curve has zero collision
term before expansion. This follows pointwise from the conservation
of the shifted kinetic energy of a pair.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

variable {τ : ℝ}

/-- Detailed balance at arbitrary density, mean velocity and temperature. -/
theorem maxwell_pair (n : ℝ) (w : Vel) (τ : ℝ) (v : Vel) (p : CollisionSpace) :
    QplusTerm (maxwell n w τ) (maxwell n w τ) v p =
      maxwell n w τ v * maxwell n w τ p.1 := by
  let r := (Real.sqrt τ)⁻¹
  have hu : ‖p.2.val‖ = 1 := by simp
  have he := shifted_energy (-(r • w)) v p.1 p.2.val r hu
  have hs (x : Vel) : -(r • w) + r • x = r • (x - w) := by
    rw [smul_sub,sub_eq_add_neg,add_comm]
  simp only [hs] at he
  have hx :
      Real.exp (-(‖r • (postV v p.1 p.2.val - w)‖^2) / 2) *
        Real.exp (-(‖r • (postW v p.1 p.2.val - w)‖^2) / 2) =
      Real.exp (-(‖r • (v-w)‖^2) / 2) * Real.exp (-(‖r • (p.1-w)‖^2) / 2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    linarith only [he]
  unfold QplusTerm maxwell M
  unfold r at hx
  linear_combination (n * τ ^ (-(3:ℝ)/2) * (2 * Real.pi) ^ (-(3:ℝ)/2))^2 * hx

/-- The collision term vanishes at every velocity, with the gain integral
absolutely convergent. -/
theorem maxwell_collision (n : ℝ) (w : Vel) (hτ : 0 < τ) (v : Vel) :
    Integrable (QplusTerm (maxwell n w τ) (maxwell n w τ) v) collisionMeasure ∧
      Q (maxwell n w τ) (maxwell n w τ) v = 0 := by
  let f := maxwell n w τ
  have hi := (maxwell_mass n w hτ).1
  have hj : Integrable (fun p : CollisionSpace => f p.1) collisionMeasure :=
    (measurePreserving_fst (ν := scattering)).integrable_comp_of_integrable hi
  have hk : (∫ p : CollisionSpace, f p.1 ∂collisionMeasure) = mass f := by
    refine (integral_prod (μ := volume) (ν := scattering)
      (fun p : CollisionSpace => f p.1) hj).trans ?_
    simp [mass]
  have he : QplusTerm f f v = fun p => f v * f p.1 := funext (maxwell_pair n w τ v)
  change Integrable (QplusTerm f f v) collisionMeasure ∧ Q f f v = 0
  rw [he,Q,Qplus,he,integral_const_mul,hk]
  exact ⟨hj.const_mul _,by ring⟩

end BoltzmannBlowup.Fluid.Thermal
