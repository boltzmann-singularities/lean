module

public import BoltzmannBlowup.Fluid.Spectral.JumpError
public import BoltzmannBlowup.Fluid.Spectral.Flux

/-!
# The acoustic terms in the linearised fluxes

For the limiting balance of Remark 4 after `sec:conclude`,
`linear_coord` and `linear_energy` identify the singular pressure
and velocity terms. The remaining fluxes involve the stress and heat
eigenfunctions of the linearised collision operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy LerayEntropy.Dynamic Expansion
open LerayEntropy.Leading (Fiber)
open Averaging (ST)

variable {ε : ℝ} {F : Gas} {z : ST}

/-- The traceless linear moment has no singular pressure contribution. -/
theorem linear_stress (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    linearMoment (stress (axis i) (axis j)) ε (fluct ε F z.1 z.2) =
      collisionFlux (jump (stressMode i j)) ε F z := by
  have he := jump_pair h (jump_memLp (stress_mem i j))
  rw [stress_pair h.phase i j] at he
  exact (div_eq_iff h.pos.ne').mpr (he.trans (mul_comm ..))

private theorem pressure_pair (h : Fiber ε F z.1 z.2) :
    Integrable (fun v => 2 * sqrtM v * fluct ε F z.1 z.2 v * energy v) := by
  refine (((memLp_sqrtM_mul CollisionMode.pressure.growth).const_mul 2).integrable_mul
    h.phase).congr (ae_of_all _ fun v => ?_)
  simp only [energy,Pi.mul_apply]
  ring

private theorem velocity_pair (h : Fiber ε F z.1 z.2) (i : Fin 3) :
    Integrable (fun v : Vel => 2 * sqrtM v * fluct ε F z.1 z.2 v * v i) := by
  refine ((momentum_mem i).integrable_mul h.phase).congr (ae_of_all _ fun v => ?_)
  simp only [Pi.mul_apply]
  ring

/-- The singular part of the linear momentum flux is precisely the
acoustic pressure on the diagonal. -/
theorem linear_coord (h : Fiber ε F z.1 z.2) (i j : Fin 3) :
    linearMoment (fun v : Vel => v i * coord j v) ε (fluct ε F z.1 z.2) =
      collisionFlux (jump (stressMode i j)) ε F z +
        delta i j * pressure (fluct ε F) z.1 z.2 / ε := by
  let H := fluct ε F z.1 z.2
  rw [← linear_stress h i j,linearMoment,linearMoment,← add_div]
  have hi : Integrable (fun v => H v * stressMode i j v) :=
    h.phase.integrable_mul (stress_mem i j)
  change _ / ε = (2 * (∫ v, H v * stressMode i j v) +
    delta i j * (∫ v, 2 * sqrtM v * H v * energy v)) / ε
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul 2) ((pressure_pair h).const_mul (delta i j))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [stress_value,delta,energy,coord,H]
  ring

/-- The singular part of the energy transport is five thirds of
the velocity after division by the Knudsen number. -/
theorem linear_energy (h : Fiber ε F z.1 z.2) (i : Fin 3) :
    linearMoment (fun v : Vel => v i * energy v) ε (fluct ε F z.1 z.2) =
      collisionFlux (jump (heatMode i)) ε F z +
        (5/3:ℝ) * velocity (fluct ε F) z.1 z.2 i / ε := by
  let H := fluct ε F z.1 z.2
  have he := jump_pair h (jump_memLp (heat_mem i))
  rw [heat_pair h.phase i] at he
  have hq : (4/3) * (∫ v, H v * heatMode i v) / ε =
      collisionFlux (jump (heatMode i)) ε F z :=
    (div_eq_iff h.pos.ne').mpr (he.trans (mul_comm ..))
  have hi : Integrable (fun v => H v * heatMode i v) := h.phase.integrable_mul (heat_mem i)
  rw [← hq,linearMoment,← add_div,velocity_apply,momentum]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul (4/3)) ((velocity_pair h i).const_mul (5/3))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [heatMode,weighted,heat,energy,inner_axis,C,H]
  ring

end BoltzmannBlowup.Fluid.Spectral
