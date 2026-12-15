module

public import BoltzmannBlowup.Fluid.LerayAveraging.AverageError
public import BoltzmannBlowup.Fluid.LerayFlight.Annulus

/-!
# Annular approximate identities

Remark 4 of `sec:conclude`. The dispersive estimate tests the
gradients of potentials supported on annuli. Centering a scalar bump
at half the desired radius produces positive radial averaging kernels
of exactly this form, with arbitrarily small support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight

/-- The gradient conclusion of the dispersive estimate on a time interval. -/
def GradientControl (U : ℝ) (u : ℕ → Field) :=
  ∀ (y : Vel) (a b : ℝ) (f : ℝ → ℝ), Annular a b f →
    let W : Probe := fun i => Pressure.D i (fun x => f ‖x-y‖)
    (∀ n, Integrable (fun t => evaluate (u n) W t ^ 2) (times U)) ∧
    Tendsto (fun n => ∫ t, evaluate (u n) W t ^ 2 ∂times U) atTop (𝓝 0)

variable {U r : ℝ} {u : ℕ → Field}

private theorem annulus_kernel (hr : 0 < r) :
    ∃ f : ℝ → ℝ, Annular (r / 4) r f ∧ LocalKernel r (fun x => f ‖x‖) := by
  let g : ContDiffBump (r / 2) := ⟨r/8, r/4, by positivity, by linarith⟩
  have hg : Annular (r / 4) r g := by
    refine ⟨by positivity, by linarith, g.contDiff, ?_⟩
    rw [g.support_eq]
    intro x hx
    rw [mem_ball, Real.dist_eq] at hx
    change |x - r / 2| < r / 4 at hx
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith⟩
  let k (x : Vel) := g ‖x‖
  have hk : Good k := by simpa only [k,sub_zero] using hg.radial 0
  let A := ∫ x, k x
  have hA : 0 < A := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := (r/2) • axis 0) hk.1.continuous hk.2 (fun _ => g.nonneg) ?_
    unfold k
    rw [norm_smul, Expansion.norm_axis, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (g.pos_of_mem_ball (mem_ball_self g.rOut_pos)).ne'
  have hf : Annular (r / 4) r (fun x => g x / A) := by
    refine ⟨hg.pos,hg.order,hg.smooth.div_const A,fun x hx => hg.support ?_⟩
    intro hh
    exact hx (by simp [hh])
  have hh : Good (fun x : Vel => g ‖x‖ / A) := by simpa only [sub_zero] using hf.radial 0
  refine ⟨_,hf,⟨hh.1,hh.2⟩,fun _ => div_nonneg g.nonneg hA.le,?_,fun y hy => ?_⟩
  · rw [integral_div]
    exact div_self hA.ne'
  exact (hf.support (show ‖y‖ ∈ Function.support (fun x => g x / A) from hy)).2

/-- Choose a positive normalized smoothing kernel whose gradients are
controlled by the given acoustic estimate. -/
theorem GradientControl.kernel (h : GradientControl U u) (hr : 0 < r) :
    ∃ k, LocalKernel r k ∧ Measured U u k := by
  obtain ⟨f, hf, hk⟩ := annulus_kernel hr
  refine ⟨_,hk,hk.kernel,fun y => ?_⟩
  have he : reflected (fun x => f ‖x‖) y = fun x => f ‖x-y‖ := by
    funext x
    exact congrArg f (norm_sub_rev y x)
  rw [show gradient (fun x => f ‖x‖) y =
    fun i => Pressure.D i (fun x => f ‖x-y‖) by unfold gradient; rw [he]]
  exact h y _ _ f hf

end BoltzmannBlowup.Fluid.LerayAveraging
