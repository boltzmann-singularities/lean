module

public import Landau.Galerkin.Basic
public import Landau.Linear.Calculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularity of the projected linear equation

In §3.1 each entry of the finite-dimensional system is a spatial
integral of a continuous function of time and space over a compact box.
The same argument gives continuity of the coefficients of the projected
right-hand side. Finite synthesis preserves every spatial derivative.
-/

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b : ℝ} {Q K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F U : ℝ → Phase → ℝ}

/-- Continuous dependence of the spatial integral on time over compact Q. -/
theorem continuousOn_integral (hQ : IsCompact Q)
    (h : ContinuousOn (fun z : ℝ × Phase => U z.1 z.2) (Icc a b ×ˢ Q)) :
    ContinuousOn (fun t => ∫ x in Q, U t x) (Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn h
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.comp (f := fun x => (s, x)) (by fun_prop)
      (fun x hx => ⟨hs, hx⟩)).aestronglyMeasurable hQ.measurableSet
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact hM (s, x) ⟨hs, hx⟩
  · exact integrableOn_const hQ.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact h.comp (f := fun s => (s, x)) (by fun_prop) (fun s hs => ⟨hs, hx⟩) t ht

namespace Projector

variable (P : Projector Q)

/-- Each coefficient is continuous in time. -/
theorem continuousOn_analyse (hQ : IsCompact Q)
    (h : ContinuousOn (fun z : ℝ × Phase => U z.1 z.2) (Icc a b ×ˢ Q)) :
    ContinuousOn (fun t => P.analyse (U t)) (Icc a b) := by
  refine continuousOn_pi.mpr fun i => ?_
  exact continuousOn_integral (U := fun t x => P.test i x * U t x) hQ
    (((P.continuous i).comp continuous_snd).continuousOn.mul h)

/-- A finite sum of smooth modes with continuous coefficients is spatially smooth. -/
theorem spatiallySmooth_synth {c : ℝ → P.ι → ℝ} (hc : ContinuousOn c (Icc a b)) :
    SpatiallySmooth a b (fun t => P.synth (c t)) :=
  SpatiallySmooth.sum Finset.univ fun i _ =>
    (SpatiallySmooth.spatial_const (continuousOn_pi.mp hc i)).mul
      (SpatiallySmooth.of_contDiff (P.smooth i))

/-- Projection preserves joint continuity of all spatial derivatives. -/
theorem spatiallySmooth_apply (hQ : IsCompact Q) (hu : SpatiallySmooth a b U) :
    SpatiallySmooth a b (fun t => P.apply (U t)) :=
  P.spatiallySmooth_synth (P.continuousOn_analyse hQ
    (hu.continuousOn.mono (prod_mono_right (subset_univ _))))

end Projector

namespace Slab

variable (H : Slab a b K V F)
include H

/-- Taking the variable-coefficient Hessian contraction preserves spatial smoothness. -/
theorem op_smooth (hU : SpatiallySmooth a b U) :
    SpatiallySmooth a b (fun t => op (fun l => V l t) (U t)) := by
  have h := SpatiallySmooth.sum Finset.univ fun l _ =>
    (hU.deriv.deriv.clm_apply (H.columns l)).clm_apply (H.columns l)
  unfold op Linear.diffusion
  simpa only [iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The entire unprojected right-hand side has jointly continuous derivatives. -/
theorem rhs_smooth (hU : SpatiallySmooth a b U) : SpatiallySmooth a b (rhs V F U) :=
  (H.op_smooth hU).add H.forcing

end Slab
end Landau.Galerkin
