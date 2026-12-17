module

public import Landau.Focusing.Main
public import Landau.Singularity.PrimitiveLimits
public import Landau.Singularity.VelocityHessian
public import Landau.Singularity.VelocityUniform
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The two axial asymptotics of the focusing trace

Integrating the gradient cusp gives a positive spatial increment of
order r² √(log (1 / r)). The velocity slice has an ordinary quadratic
decrement. Both statements are limits over a punctured neighbourhood
of the origin in three dimensions.
-/

@[expose] public section
noncomputable section

open Real Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Landau.Controlled
open Singularity Focusing

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The second-order expansion of the trace on the velocity slice. -/
theorem focusTrace_velocity_expansion :
    Tendsto (fun v : Vel => (focusTrace ε g (0,v) - focusTrace ε g (0,0)) / ‖v‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (-ε * Singularity.c g / 2)) := by
  let V := fun v : Vel => focusTrace ε g (0,v)
  let f := fun r : ℝ => V (r • basisVec 0)
  have hs : ContDiff ℝ ∞ V := hg.focusTrace_velocity_smooth 0
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_id.smul contDiff_const)
  refine radial_limit (F := V) (G := fun r => r ^ 2) hg.focusTrace_velocity_radial ?_
  have h₁ : deriv f 0 = 0 := by
    rw [show deriv f 0 = _ from ray_deriv (hs.differentiable (by simp)) (basisVec 0) 0]
    simp [V, hg.focusTrace_velocity_gradient]
  have h₂ : HasDerivAt (deriv f) (-ε * Singularity.c g) 0 := by
    have hd := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) 0).hasDerivAt
    refine hd.congr_deriv ?_
    rw [show deriv (deriv f) 0 = _ from ray_second hs (basisVec 0) 0]
    simp [V, hg.focusTrace_velocity_hessian]
  simpa only [f, zero_smul] using quadratic_limit (hf.differentiable (by simp)) h₁ h₂

/-- The zero-velocity increment of the trace, with the same coefficient
as the spatial Hessian law and a factor of one half from integration. -/
theorem focusTrace_spatial_expansion :
    Tendsto (fun x : Vel => (focusTrace ε g (x,0) - focusTrace ε g (0,0)) /
      (‖x‖ ^ 2 * √(log (1 / ‖x‖)))) (𝓝[≠] 0) (𝓝 (2 * k₀ * Singularity.c g * ε ^ 2)) := by
  let X := fun x : Vel => focusTrace ε g (x,0)
  let f := fun r : ℝ => X (r • basisVec 0)
  have hd : Differentiable ℝ X :=
    (hg.focusTrace_c1.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const _))
  have hf : Differentiable ℝ f := hd.comp (show Differentiable ℝ (fun r : ℝ => r • basisVec 0) by fun_prop)
  have h : Tendsto (fun r => deriv f r / cuspSize r) (𝓝[>] 0)
      (𝓝 (4 * k₀ * Singularity.c g * ε ^ 2)) := by
    simp_rw [show deriv f = _ from funext (ray_deriv hd (basisVec 0))]
    exact hg.focusingLaws.cusp (basisVec 0) (norm_basisVec _)
  refine radial_limit (F := X) (G := cuspTime) (trace_radial hg hg.rotation) ?_
  rw [show 2 * k₀ * Singularity.c g * ε ^ 2 = 4 * k₀ * Singularity.c g * ε ^ 2 / 2 by ring]
  simpa only [f, zero_smul] using cusp_primitive_limit hf h

/-- Positive curvature makes the focus a strict local maximum on the
velocity slice and a strict local minimum on the spatial slice. -/
theorem focusTrace_slice_extrema (hc : 0 < Singularity.c g) :
    ∀ᶠ u : Vel in 𝓝[≠] 0, focusTrace ε g (0,u) < focusTrace ε g (0,0) ∧
      focusTrace ε g (0,0) < focusTrace ε g (u,0) := by
  have hp := hg.pos
  have hn : -ε * Singularity.c g / 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hc) zero_lt_two
  have hx : 0 < 2 * k₀ * Singularity.c g * ε ^ 2 := by unfold k₀; positivity
  filter_upwards [hg.focusTrace_velocity_expansion.eventually (gt_mem_nhds hn),
    hg.focusTrace_spatial_expansion.eventually (lt_mem_nhds hx),
    tendsto_norm_nhdsNE_zero.eventually (Ioo_mem_nhdsGT zero_lt_one)] with u hv hs hu
  have hv' := (div_lt_iff₀ (pow_pos hu.1 2)).mp hv
  have hs' := (lt_div_iff₀ (cuspTime_pos hu)).mp hs
  simpa only [zero_mul, sub_neg, sub_pos] using And.intro hv' hs'

end Landau.Controlled
