module

public import BoltzmannBlowup.Fluid.Thermal.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# One-dimensional tests for the temperature equation

In §2 (`sec:regular`, `eq:approx`) we test the difference between
the temperature and a subsolution at a minimum. The time derivative
may be one-sided at the upper time endpoint. Spatial derivatives
are taken along coordinate lines.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S t : ℝ}

/-- A minimum on the time interval at positive time has nonpositive
time derivative, including at the terminal time. -/
theorem time_nonpos {f : ℝ → ℝ} {a : ℝ} (ht : t ∈ Ioc 0 S)
    (hm : IsLocalMinOn f (Icc 0 S) t) (hd : HasDerivWithinAt f a (Icc 0 S) t) :
    a ≤ 0 := by
  have hs : segment ℝ t (0 : ℝ) ⊆ Icc 0 S :=
    (convex_Icc 0 S).segment_subset ⟨ht.1.le,ht.2⟩ ⟨le_rfl,ht.1.le.trans ht.2⟩
  have hk := hm.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)
  change 0 ≤ (0 - t) * a at hk
  by_contra! ha
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr ht.1) ha).not_ge hk

/-- At a local minimum the second derivative cannot be negative.
The second derivative test would force local constancy. -/
theorem second_nonneg {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hx := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hx] with s hs ks
    exact le_antisymm ks hs
  rw [he.deriv.deriv_eq] at hn
  simp at hn

/-- Two derivatives along a spatial coordinate line, evaluated at the
origin of the line parameter. -/
structure Row (f : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- Differentiability along the line. -/
  diff : Differentiable ℝ f
  /-- First derivative. -/
  first : HasDerivAt f a 0
  /-- Second derivative. -/
  second : HasDerivAt (deriv f) b 0

variable {f g : ℝ → ℝ} {a b c d : ℝ}

/-- Difference rule for coordinate derivatives. -/
theorem Row.sub (hf : Row f a b) (hg : Row g c d) :
    Row (fun s => f s - g s) (a - c) (b - d) := by
  refine ⟨hf.diff.sub hg.diff,hf.first.sub hg.first,?_⟩
  have he : deriv (fun s => f s - g s) = fun s => deriv f s - deriv g s :=
    funext fun s => ((hf.diff s).hasDerivAt.sub (hg.diff s).hasDerivAt).deriv
  rw [he]
  exact hf.second.sub hg.second

/-- Necessary conditions for a local minimum. -/
theorem Row.sign (hf : Row f a b) (hm : IsLocalMin f 0) :
    a = 0 ∧ 0 ≤ b := by
  exact ⟨hf.first.deriv.symm.trans hm.deriv_eq_zero,
    (second_nonneg hm hf.first.continuousAt).trans_eq hf.second.deriv⟩

/-- Parametrized coordinate line with base point `x`. -/
def ray (x : Vel) (i : Fin 3) (s : ℝ) : Vel := x + s • axis i

/-- Coordinate rays pass through their initial point at parameter zero. -/
theorem ray_zero (x : Vel) (i : Fin 3) : ray x i 0 = x := by simp [ray]

/-- Constant speed of a coordinate ray. -/
theorem ray_deriv (x : Vel) (i : Fin 3) (s : ℝ) : HasDerivAt (ray x i) (axis i) s := by
  simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const (axis i)).const_add x)

/-- The line derivative of a smooth function is its coordinate derivative. -/
theorem ray_deriv_smooth {u : Vel → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Vel) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun r => u (ray x i r)) (xDeriv [i] u (ray x i s)) s :=
  ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (ray_deriv x i s))

/-- Two derivatives of a smooth function along a coordinate ray. -/
theorem ray_smooth {u : Vel → ℝ} (hu : ContDiff ℝ ∞ u) (x : Vel) (i : Fin 3) :
    Row (fun s => u (ray x i s)) (xDeriv [i] u x) (xDeriv [i,i] u x) := by
  have hd := ray_deriv_smooth hu x i
  refine ⟨fun s => (hd s).differentiableAt,?_,?_⟩
  · simpa only [ray_zero] using hd 0
  · have he := funext (fun s => (hd s).deriv)
    rw [he]
    have hi : ContDiff ℝ ∞ (xDeriv [i] u) :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simpa only [ray_zero] using! ray_deriv_smooth hi x i 0

end BoltzmannBlowup.Fluid.Thermal.Positive
