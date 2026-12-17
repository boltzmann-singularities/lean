module

public import Landau.Galerkin.Energy

/-!
# Exact error equation for the Galerkin approximation

Section 3.1, passage from the Fourier approximations to the linear
equation following (3.3) (`eq:delay`). Compare the Galerkin solution
with the projection of a smooth exact solution. The difference obeys
the same projected equation with a new compactly supported forcing.
We differentiate the coefficients up to both time endpoints and keep
the original forcing out of the error equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin

open Linear (SpatiallySmooth)

variable {a b t : ℝ} {Q K : Set Phase} {P : Projector Q}
  {V : Fin 3 → ℝ → Phase → Phase} {F U W : ℝ → Phase → ℝ}

/-- Differentiating a compact-box integral up to the endpoints. The
interior derivative integrates back to the function by the fundamental
theorem of calculus and is continuous on the closed interval. -/
theorem integral_hasDerivWithinAt (hQ : IsCompact Q)
    (hU : ContinuousOn (fun z : ℝ × Phase => U z.1 z.2) (Icc a b ×ˢ Q))
    (hW : ContinuousOn (fun z : ℝ × Phase => W z.1 z.2) (Icc a b ×ˢ Q))
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (W t x) (Icc a b) t)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => ∫ x in Q, U r x) (∫ x in Q, W t x) (Icc a b) t := by
  have hu := continuousOn_integral (U := U) hQ hU
  have hw := continuousOn_integral (U := W) hQ hW
  refine Linear.hasDerivWithinAt_of_integral hw (fun s hs => ?_) ht
  have hsub := Icc_subset_Icc (le_refl a) hs.2
  have hd (r : ℝ) (hr : r ∈ Ioo a s) :=
    integral_hasDerivAt (U := U) (W := W) hQ hU hW he
      (show r ∈ Ioo a b from ⟨hr.1, hr.2.trans_le hs.2⟩)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hu.mono hsub) hd ((hw.mono hsub).intervalIntegrable_of_Icc hs.1)
  rw [intervalIntegral.integral_of_le hs.1] at h
  rw [h, add_sub_cancel]

namespace Projector

variable (P)

/-- The coefficient of a differentiable evolution has the coefficient of
its derivative as time derivative. -/
theorem analyse_hasDerivWithinAt (hQ : IsCompact Q) (hU : SpatiallySmooth a b U)
    (hW : SpatiallySmooth a b W)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (W t x) (Icc a b) t)
    (ht : t ∈ Icc a b) (i : P.ι) :
    HasDerivWithinAt (fun r => P.analyse (U r) i) (P.analyse (W t) i) (Icc a b) t :=
  integral_hasDerivWithinAt (U := fun r x => P.test i x * U r x)
    (W := fun r x => P.test i x * W r x) hQ
    (((P.continuous i).comp continuous_snd).continuousOn.mul
      (hU.continuousOn.mono (prod_mono_right (subset_univ _))))
    (((P.continuous i).comp continuous_snd).continuousOn.mul
      (hW.continuousOn.mono (prod_mono_right (subset_univ _))))
    (fun r hr x => (he r hr x).const_mul (P.test i x)) ht

/-- Time differentiation and the finite-dimensional projection commute. -/
theorem apply_hasDerivWithinAt (hQ : IsCompact Q) (hU : SpatiallySmooth a b U)
    (hW : SpatiallySmooth a b W)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x) (W t x) (Icc a b) t)
    (ht : t ∈ Icc a b) (x : Phase) :
    HasDerivWithinAt (fun r => P.apply (U r) x) (P.apply (W t) x) (Icc a b) t :=
  HasDerivWithinAt.fun_sum (A := fun i : P.ι => fun r => P.analyse (U r) i * P.mode i x)
    fun i _ => (P.analyse_hasDerivWithinAt hQ hU hW he ht i).mul_const (P.mode i x)

end Projector

/-- Subtraction of smooth fields under the frozen diffusion operator. -/
theorem op_sub (A : Fin 3 → Phase → Phase) {u v : Phase → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Phase) :
    op A (u - v) x = op A u x - op A v x := by
  have h := Linear.diffusion_add (fun l => A l x) (g := u - v) (hu.sub hv) hv x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Error forcing for comparison with the projection of an exact solution. -/
def errorForcing (P : Projector Q) (V : Fin 3 → ℝ → Phase → Phase)
    (U : ℝ → Phase → ℝ) (t : ℝ) : Phase → ℝ :=
  op (fun l => V l t) (P.apply (U t) - U t)

/-- Regularity of the error forcing and vanishing off the original
coefficient support. -/
theorem Slab.error_forcing (H : Slab a b K V F) (hQ : IsCompact Q) (P : Projector Q)
    (hu : SpatiallySmooth a b U) : Slab a b K V (errorForcing P V U) := by
  refine ⟨H.time, H.compact, H.columns,
    H.op_smooth ((P.spatiallySmooth_apply hQ hu).sub hu), ?_⟩
  intro t ht x hx
  have hV := (H.outside t ht x hx).2
  exact ⟨Linear.diffusion_zero _ hV _ _, hV⟩

/-- Algebraic cancellation of the forcing and of the two projected
Hessian terms. -/
theorem rhs_error (P : Projector Q) (V : Fin 3 → ℝ → Phase → Phase)
    (F : ℝ → Phase → ℝ) (hu : ContDiff ℝ ∞ (U t)) (hw : ContDiff ℝ ∞ (W t)) :
    rhs V (errorForcing P V U) (fun s => W s - P.apply (U s)) t =
      rhs V F W t - rhs V F U t := by
  funext x
  simp only [rhs, errorForcing, Pi.sub_apply, op_sub _ hw (P.smooth_apply _),
    op_sub _ (P.smooth_apply _) hu]
  ring

/-- The projected error solves a zero-initial-data Galerkin system with
the same column coefficients and the projection defect as forcing. -/
theorem GalerkinSolution.error (h : GalerkinSolution P a b V F W) (H : Slab a b K V F)
    (hQ : IsCompact Q) (hu : SpatiallySmooth a b U) (h0 : U a = 0)
    (he : ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s => U s x) (rhs V F U t x) (Icc a b) t) :
    GalerkinSolution P a b V (errorForcing P V U) (fun t => W t - P.apply (U t)) := by
  refine ⟨h.regular.sub (P.spatiallySmooth_apply hQ hu),
    by simp [h.initial, h0], fun t ht => (h.modes t ht).sub (P.inRange_apply _), ?_⟩
  intro t ht x
  have hr := H.rhs_smooth hu
  have hw := H.rhs_smooth h.regular
  rw [rhs_error P V F (hu.smooth t ht) (h.regular.smooth t ht),
    P.apply_sub hQ (hw.smooth t ht).continuous (hr.smooth t ht).continuous]
  exact (h.equation t ht x).sub (P.apply_hasDerivWithinAt hQ hu hr he ht x)

end Landau.Galerkin
