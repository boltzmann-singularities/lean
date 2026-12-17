module

public import Landau.Bernstein.Words
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration by parts on a compact Galerkin box

Section 3.1, after (3.3) (`eq:delay`). One factor in each product is
supported in the box. Extending the integral to all of phase space
removes the boundary term. The same argument applies twice because
a directional derivative vanishes off the closed box as well.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Landau.Galerkin

open Bernstein

variable {Q : Set Phase} {f g : Phase → ℝ}

/-- A directional derivative vanishes off any closed set supporting
the differentiated function. -/
theorem directional_outside (hQ : IsClosed Q) (hs : ∀ x ∉ Q, f x = 0) (v : Phase) :
    ∀ x ∉ Q, directional v f x = 0 := by
  intro x hx
  have hh : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hQ.isOpen_compl.mem_nhds hx] with y hy
    exact hs y hy
  rw [directional, fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr hh)]
  rfl

private theorem product_integrable (hQ : IsCompact Q) (hf : Continuous f)
    (hg : Continuous g) (hs : ∀ x ∉ Q, f x = 0) :
    Integrable (fun x => f x * g x) := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hQ
    (Function.support_subset_iff.mpr fun x hx => by_contra fun h => hx (hs x h))
  exact (hf.mul hg).integrable_of_hasCompactSupport hc.mul_right

/-- One integration by parts in an arbitrary fixed phase direction. -/
theorem integral_directional (hQ : IsCompact Q) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hs : ∀ x ∉ Q, f x = 0) (v : Phase) :
    (∫ x in Q, f x * directional v g x) = -(∫ x in Q, directional v f x * g x) := by
  have hs' := directional_outside hQ.isClosed hs v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs' x hx, zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Vel).prod (volume : Measure Vel))
    (product_integrable hQ (directional_smooth v hf).continuous hg.continuous hs')
    (product_integrable hQ hf.continuous (directional_smooth v hg).continuous hs)
    (product_integrable hQ hf.continuous hg.continuous hs)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Two integrations by parts transfer the Hessian onto the coefficient. -/
theorem integral_hessian (hQ : IsCompact Q) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hs : ∀ x ∉ Q, f x = 0) (v w : Phase) :
    (∫ x in Q, f x * fderiv ℝ (fderiv ℝ g) x v w) =
      ∫ x in Q, fderiv ℝ (fderiv ℝ f) x v w * g x := by
  simp_rw [← directional_twice v w hg, ← directional_twice v w hf]
  rw [integral_directional hQ hf (directional_smooth w hg) hs v,
    integral_directional hQ (directional_smooth v hf) hg (directional_outside hQ.isClosed hs v) w,
    neg_neg, directional_comm w v hf]

end Landau.Galerkin
