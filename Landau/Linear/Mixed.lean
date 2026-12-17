module

public import Landau.Linear.Smooth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Commuting the time derivative and spatial derivatives

The differentiated equations in §§3.1–3.3 (`eq:delay` and `eq:comm`)
require continuous time derivatives of the spatial derivatives up to
the endpoints of a slab. Integrating first in time and differentiating
under the integral proves this without assuming higher time regularity.
`SpatiallySmooth.hasDerivWithinAt_iteratedFDeriv` gives the result at
all spatial orders.
-/

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Landau.Linear

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}

/-- Differentiation of an integral from the initial time, using one-sided
derivatives at both endpoints. -/
theorem hasDerivWithinAt_of_integral [CompleteSpace Y] {u v : ℝ → Y}
    (hv : ContinuousOn v (Icc a b))
    (he : ∀ t ∈ Icc a b, u t = u a + ∫ s in Ioc a t, v s)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt u (v t) (Icc a b) t := by
  have hab := ht.1.trans ht.2
  let w (s : ℝ) := v (max a (min s b))
  have hw : Continuous w := hv.comp_continuous (by fun_prop)
    (fun s => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩)
  have hEq : EqOn w v (Icc a b) := by
    intro s hs
    simp [w, min_eq_left hs.2, max_eq_right hs.1]
  have hd := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable a t)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have h (s : ℝ) (hs : s ∈ Icc a b) : u s = u a + ∫ r in a..s, w r := by
    have hsub : uIcc a s ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hs
    rw [intervalIntegral.integral_congr (hEq.mono hsub), intervalIntegral.integral_of_le hs.1]
    exact he s hs
  rw [← hEq ht]
  exact (hd.hasDerivWithinAt.const_add (u a)).congr h (h _ ht)

namespace SpatiallySmooth

variable {u v : ℝ → E → Y}

/-- Time continuity along a fixed spatial point. -/
theorem time (hu : SpatiallySmooth a b u) (x : E) :
    ContinuousOn (fun t => u t x) (Icc a b) :=
  hu.continuousOn.comp (f := fun t => (t, x)) (by fun_prop)
    (fun _ ht => ⟨ht, trivial⟩)

/-- An integral on a time interval can be differentiated in space using
joint continuity of the first spatial derivative on the slab. -/
theorem hasFDerivAt_integral (hv : SpatiallySmooth a b v) (t : ℝ) (ht : t ∈ Icc a b)
    (x : E) : HasFDerivAt (fun y => ∫ s in Ioc a t, v s y)
      (∫ s in Ioc a t, fderiv ℝ (v s) x) x := by
  have hsub : Ioc a t ⊆ Icc a b := fun _ hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  refine hasFDerivAt_integral_of_continuousOn_fderiv (F := fun y s => v s y)
    (𝕜 := ℝ) (μ := volume) univ_mem isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne
    hsub ?_ (fun s hs => ((hv.smooth s hs).differentiable (by simp)).differentiableOn) ?_
  · exact hv.continuousOn.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  · exact hv.deriv.continuousOn.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)

/-- Spatial differentiation preserves the integrated evolution equation. -/
theorem integral_fderiv (hu : SpatiallySmooth a b u) (hv : SpatiallySmooth a b v)
    (he : ∀ t ∈ Icc a b, ∀ x, u t x = u a x + ∫ s in Ioc a t, v s x)
    (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
    fderiv ℝ (u t) x = fderiv ℝ (u a) x + ∫ s in Ioc a t, fderiv ℝ (v s) x := by
  have ha := (hu.smooth a ⟨le_rfl, ht.1.trans ht.2⟩).differentiable (by simp) x
  have h := ha.hasFDerivAt.add (hv.hasFDerivAt_integral t ht x)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall (he t ht))).fderiv

/-- A spatial derivative and a time derivative commute, including when
only a derivative within the time interval is given. -/
theorem hasDerivWithinAt_fderiv [CompleteSpace Y]
    (hu : SpatiallySmooth a b u) (hv : SpatiallySmooth a b v)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => u r x) (v t x) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun r => fderiv ℝ (u r) x) (fderiv ℝ (v t) x) (Icc a b) t := by
  have hi (s : ℝ) (hs : s ∈ Icc a b) (y : E) :
      u s y = u a y + ∫ r in Ioc a s, v r y := by
    have hsub := Icc_subset_Icc (le_refl a) hs.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((hu.time y).mono hsub) (fun r hr =>
        (he r (hsub (Ioo_subset_Icc_self hr)) y).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2)))
      (((hv.time y).mono hsub).intervalIntegrable_of_Icc hs.1)
    rw [intervalIntegral.integral_of_le hs.1] at h
    rw [h, add_sub_cancel]
  exact hasDerivWithinAt_of_integral (hv.deriv.time x)
    (fun s hs => hu.integral_fderiv hv hi s hs x) ht

/-- Time derivatives of every Fréchet spatial derivative along a classical
evolution with a spatially smooth right hand side. -/
theorem hasDerivWithinAt_iteratedFDeriv [CompleteSpace Y]
    (hu : SpatiallySmooth a b u) (hv : SpatiallySmooth a b v)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => u r x) (v t x) (Icc a b) t)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun r => iteratedFDeriv ℝ n (u r) x)
      (iteratedFDeriv ℝ n (v t) x) (Icc a b) t := by
  induction n generalizing Y with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E Y).symm.hasFDerivAt.comp_hasDerivWithinAt t
      (he t ht x)
  | succ n ih =>
    have h := ih hu.deriv hv.deriv (hu.hasDerivWithinAt_fderiv hv he)
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E Y).symm.hasFDerivAt.comp_hasDerivWithinAt t h

end SpatiallySmooth
end Landau.Linear
