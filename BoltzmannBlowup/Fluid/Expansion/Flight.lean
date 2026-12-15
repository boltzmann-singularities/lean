module

public import BoltzmannBlowup.Fluid.Expansion.Balance
public import BoltzmannBlowup.Fluid.Hydro.Scale
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiating regular fields on a free flight

The comparison equation of §2 (`sec:regular`, `eq:approx`) is evaluated
along a straight characteristic. The diagonal derivative below only
uses separate differentiability and joint continuity of the spatial
derivatives. It applies at both endpoints of the time interval.
Main result `hydro_flight_derivative`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

private theorem slope_mean {f d : ℝ → ℝ} (h : ∀ r, HasDerivAt f (d r) r)
    {t s : ℝ} (hne : s ≠ t) :
    ∃ r ∈ uIcc t s, slope f t s = d r := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  rcases lt_or_gt_of_ne hne with hst | hts
  · obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f d hst hc.continuousOn
      (fun x _ => h x)
    rw [uIcc_comm, slope_comm, slope_def_field]
    exact ⟨r, Icc_subset_uIcc ⟨hr.1.le, hr.2.le⟩, he.symm⟩
  · obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f d hts hc.continuousOn
      (fun x _ => h x)
    rw [slope_def_field]
    exact ⟨r, Icc_subset_uIcc ⟨hr.1.le, hr.2.le⟩, he.symm⟩

/-- Chain rule along the diagonal of a scalar map. Only the second partial
derivative needs joint continuity. -/
theorem derivative_diagonal {I : Set ℝ} {t d : ℝ} {F D : ℝ → ℝ → ℝ}
    (h₁ : HasDerivWithinAt (fun s => F s t) d I t)
    (h₂ : ∀ s ∈ I, ∀ r, HasDerivAt (F s) (D s r) r)
    (hc : ContinuousWithinAt (Function.uncurry D) (I ×ˢ univ) (t,t)) :
    HasDerivWithinAt (fun s => F s s) (d + D t t) I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h₁ ⊢
  have hs : Tendsto (fun s => slope (F s) t s) (𝓝[I \ {t}] t) (𝓝 (D t t)) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun s hsi hst => ?_⟩
    obtain ⟨r, hr, he⟩ := slope_mean (h₂ s hsi.1) (show s ≠ t from hsi.2)
    have hrt : dist r t ≤ dist s t := by
      rw [dist_comm r t, dist_comm s t]
      exact Real.dist_left_le_of_mem_uIcc hr
    rw [he]
    exact hd (x := (s,r)) ⟨hsi.1, trivial⟩ (by
      rw [Prod.dist_eq]
      exact max_lt hst (hrt.trans_lt hst))
  refine (h₁.add hs).congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_field]
  ring

/-- Application of a linear functional to the velocity in coordinates. -/
theorem form_functional (L : Vel →L[ℝ] ℝ) (v : Vel) :
    form (fun i => L (axis i)) v = L v := by
  have h : ∑ i : Idx, v i • axis i = v := by
    rw [Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [axis, EuclideanSpace.single]
  have he := congrArg L h
  simpa only [form, map_sum, map_smul, smul_eq_mul] using he

/-- The spatial derivative of a static profile along a free characteristic. -/
theorem static_flight_derivative {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f) (l : List Idx)
    (ε : ℝ) (y v : Vel) (t : ℝ) :
    HasDerivAt (fun s => xDeriv l f (freeX ε s y v))
      (ε⁻¹ * form (fun i => xDeriv (i :: l) f (freeX ε t y v)) v) t := by
  have hX : HasDerivAt (fun s => freeX ε s y v) (ε⁻¹ • v) t := by
    simpa only [freeX, one_div] using
      (((hasDerivAt_id' t).div_const ε).smul_const v).const_add y
  have h := (smooth_xDeriv hf l).differentiable (by simp) (freeX ε t y v)
  refine (h.hasFDerivAt.comp_hasDerivAt t hX).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  simp only [xDeriv, form_functional]

/-- The full directional derivative of a space-time jet of a fluid component
on a closed slab, including the one-sided endpoint derivatives. -/
theorem hydro_flight_derivative {S : ℝ} {f : ℝ → Vel → ℝ} (hf : HydroComponent S f)
    (l : List Idx) (ε : ℝ) (y v : Vel) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => xDeriv l (f s) (freeX ε s y v))
      (xDeriv l (hydroTime S f t) (freeX ε t y v) +
        ε⁻¹ * form (fun i => xDeriv (i :: l) (f t) (freeX ε t y v)) v) (Icc 0 S) t := by
  let F (s r : ℝ) := xDeriv l (f s) (freeX ε r y v)
  let D (s r : ℝ) := ε⁻¹ * form (fun i => xDeriv (i :: l) (f s) (freeX ε r y v)) v
  refine derivative_diagonal (F := F) (D := D) (hf.deriv l t ht _)
    (fun s hs => static_flight_derivative (hf.smooth s hs) l ε y v) ?_
  have hc : ContinuousOn (Function.uncurry D) (Icc 0 S ×ˢ univ) := by
    unfold Function.uncurry D
    apply ContinuousOn.const_mul
    refine continuousOn_finsetSum _ fun i _ => ?_
    apply ContinuousOn.const_mul
    exact (hf.continuous (i :: l)).comp
      (f := fun p : ℝ × ℝ => (p.1, freeX ε p.2 y v))
      (by unfold freeX; fun_prop) (fun _ hp => ⟨hp.1, trivial⟩)
  exact hc (t,t) ⟨ht, trivial⟩

end BoltzmannBlowup.Fluid.Expansion
