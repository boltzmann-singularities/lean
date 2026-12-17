module

public import Landau.Singularity.VelocityWords
public import Landau.Singularity.Curvature
public import Landau.Uniqueness.Main

/-!
# Intrinsic velocity curvature at the focus

For the coefficient in `eq:curv`, the terminal velocity derivative
can be interpreted directly as a derivative of the physical trace.
The velocity Hessian is a scalar bilinear form at the origin.
-/

@[expose] public section
noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace Landau.Controlled
open Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The velocity slice through the origin is radial at time one. -/
theorem focusTrace_velocity_radial :
    Function.IsRadial (fun v : Vel => focusTrace ε g (0,v)) := by
  intro u v huv
  have hu := hg.movingTrace_tendsto.tendsto_at (0,u)
  have hv := hg.movingTrace_tendsto.tendsto_at (0,v)
  refine congrArg (fun r => ε * r) (tendsto_nhds_unique hu (hv.congr' ?_))
  filter_upwards [eventually_preFocus] with t ht
  exact (vel_radial hg.rotation ht huv).symm

/-- The terminal velocity gradient vanishes at the origin. -/
theorem focusTrace_velocity_gradient :
    fderiv ℝ (fun v : Vel => focusTrace ε g (0,v)) 0 = 0 := by
  ext e
  exact radial_deriv_zero hg.focusTrace_velocity_radial
    ((hg.focusTrace_velocity_smooth 0).differentiable (by simp)) e

/-- The second velocity derivative of the physical trace is the negative
of the common focusing coefficient, times ε, as a bilinear identity. -/
theorem focusTrace_velocity_hessian (e d : Vel) :
    fderiv ℝ (fderiv ℝ (fun v : Vel => focusTrace ε g (0,v))) 0 e d =
      -ε * Singularity.c g * ⟪e,d⟫ := by
  have hz := hg.focusTrace_velocity_iterated 0 0 ![0,0]
  rw [zWord_pair, iteratedFDeriv_two_apply] at hz
  change fderiv ℝ (fderiv ℝ (fun v : Vel => focusTrace ε g (0,v))) 0
    (basisVec 0) (basisVec 0) = ε * mixedTrace (zz 0 0) g 0 at hz
  rw [radial_hessian hg.focusTrace_velocity_radial (hg.focusTrace_velocity_smooth 0), hz, Singularity.c]
  ring

end Landau.Controlled
