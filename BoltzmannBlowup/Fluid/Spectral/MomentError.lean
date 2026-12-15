module

public import BoltzmannBlowup.Fluid.Spectral.Rational

/-!
# The four errors in a renormalised flux

For Remark 4 after `sec:conclude`, `four_errors` isolates terms
which can be estimated on every regular velocity fibre. All uses
of linearity in the velocity integral include absolute convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (fluct)
open LerayEntropy.Dynamic
open Averaging (ST)

variable {ε : ℝ} {W : Vel → ℝ} {F : Gas} {z : ST}

/-- The error after subtraction of the linear and macroscopic quadratic parts. -/
def momentError (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) :=
  momentFlux W ε F z - linearMoment W ε (fluct ε F z.1 z.2) -
    quadraticMoment W (fluct ε F z.1 z.2)

/-- Scalar product on the velocity fibre. -/
def product (u v : Vel → ℝ) := ∫ w, u w * v w

/-- Two terms from the velocity cutoff, one from the renormalisation,
and one from the microscopic residual. -/
theorem four_errors (hw : Function.HasTemperateGrowth W)
    (h : LerayEntropy.Leading.Fiber ε F z.1 z.2) :
    let H := fluct ε F z.1 z.2
    momentError W ε F z =
      (2/ε) * product H (missed ε W sqrtM) +
      product H (missed ε W (P H)) +
      product H (cut ε (deviation W ε F z)) +
      product (H - P H) (fun v => W v * P H v) := by
  let H := fluct ε F z.1 z.2
  let A (v) := (2/ε) * (H v * (sqrtM v * W v))
  let B (v) := W v * P H v ^ 2
  let C (v) := (2/ε) * (H v * missed ε W sqrtM v)
  let D (v) := H v * missed ε W (P H) v
  let E (v) := H v * cut ε (deviation W ε F z) v
  let G (v) := (H - P H) v * (W v * P H v)
  have hh : MemLp H 2 volume := h.phase
  have ia : Integrable A := (hh.integrable_mul (Expansion.memLp_sqrtM_mul hw)).const_mul _
  have ib : Integrable B := (quadratic_bound hw hh).1
  have ic : Integrable C := (hh.integrable_mul
    (missed_norm h.pos.le hw continuous_sqrtM.measurable
      (gaussian_mem (eighth_growth hw))).1).const_mul _
  have id : Integrable D := hh.integrable_mul (missed_norm h.pos.le hw
    (P_continuous H).measurable (projection_mem (eighth_growth hw) H)).1
  have ie : Integrable E := hh.integrable_mul (cut_norm ε (deviation_mem hw h)).1
  have ig : Integrable G :=
    (hh.sub (P_memLp H)).integrable_mul (projection_mem hw _)
  have he : momentFlux W ε F z = ∫ v, (A+B+(C+D)+(E+G)) v := by
    rw [momentFlux,← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [h.nonneg] with v hv
    rw [mul_div_right_comm,normalised_eq h.pos v hv]
    simp only [A,B,C,D,E,G,H,missed,cut,deviation,LerayMicro.difference,Pi.add_apply,Pi.sub_apply]
    ring
  rw [integral_add' ((ia.add ib).add (ic.add id)) (ie.add ig),
    integral_add' (ia.add ib) (ic.add id),integral_add' ia ib,integral_add' ic id,
    integral_add' ie ig] at he
  dsimp only [momentError,product,linearMoment,quadraticMoment]
  rw [he]
  simp only [A,B,C,D,E,G,H,integral_const_mul]
  ring

end BoltzmannBlowup.Fluid.Spectral
