module

public import Landau.Linear.Definitions

/-!
# Spatial differentiability on a time slab

The linear step of §3.1 (`eq:delay`) only uses continuous dependence
on time. The rules below preserve that distinction under differentiation,
linear changes of variables, and products. In particular they apply to
the derivative of an Euler step in all tangent directions.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear.SpatiallySmooth

variable {a b : ℝ}
variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The function itself is jointly continuous. -/
theorem continuousOn {f : ℝ → E → X} (hf : SpatiallySmooth a b f) :
    ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc a b ×ˢ univ) := by
  have h := (continuousMultilinearCurryFin0 ℝ E X).continuous.comp_continuousOn (hf.joint 0)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
    using h

/-- Time-independent smooth functions have the required regularity. -/
theorem of_contDiff {f : E → X} (hf : ContDiff ℝ ∞ f) :
    SpatiallySmooth a b (fun _ => f) :=
  ⟨fun _ _ => hf, fun k =>
    ((hf.continuous_iteratedFDeriv (m := k) (by simp)).comp continuous_snd).continuousOn⟩

/-- The spatial derivative retains joint continuity at every order. -/
theorem deriv {f : ℝ → E → X} (hf : SpatiallySmooth a b f) :
    SpatiallySmooth a b (fun t => fderiv ℝ (f t)) := by
  refine ⟨fun t ht => (hf.smooth t ht).fderiv_right (by simp), fun k => ?_⟩
  have h := (continuousMultilinearCurryRightEquiv' ℝ k E X).continuous.comp_continuousOn
    (hf.joint (k + 1))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- Spatially smooth families can be paired. -/
theorem prodMk {f : ℝ → E → X} {g : ℝ → E → Y} (hf : SpatiallySmooth a b f)
    (hg : SpatiallySmooth a b g) : SpatiallySmooth a b (fun t x => (f t x, g t x)) := by
  refine ⟨fun t ht => (hf.smooth t ht).prodMk (hg.smooth t ht), fun k => ?_⟩
  apply ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) X Y).continuous.comp_continuousOn
    ((hf.joint k).prodMk (hg.joint k))).congr
  intro p hp
  exact iteratedFDeriv_prodMk (hf.smooth _ hp.1).contDiffAt (hg.smooth _ hp.1).contDiffAt (by simp)

/-- Addition of families on the same time slab. -/
theorem add {f g : ℝ → E → X} (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth a b g) :
    SpatiallySmooth a b (fun t x => f t x + g t x) := by
  refine ⟨fun t ht => (hf.smooth t ht).add (hg.smooth t ht), fun k => ?_⟩
  apply ((hf.joint k).add (hg.joint k)).congr
  intro p hp
  exact iteratedFDeriv_add_apply ((hf.smooth _ hp.1).of_le (by simp)).contDiffAt
    ((hg.smooth _ hp.1).of_le (by simp)).contDiffAt

/-- Precomposition in space by a continuous linear map. -/
theorem precomp {f : ℝ → E → X} (hf : SpatiallySmooth a b f) (A : Y →L[ℝ] E) :
    SpatiallySmooth a b (fun t y => f t (A y)) := by
  refine ⟨fun t ht => (hf.smooth t ht).comp A.contDiff, fun k => ?_⟩
  have h := (hf.joint k).comp
    (s := Icc a b ×ˢ (univ : Set Y))
    (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, trivial⟩)
  apply ((ContinuousMultilinearMap.compContinuousLinearMapL (F := X)
    (fun _ : Fin k => A)).continuous.comp_continuousOn h).congr
  intro p hp
  exact A.iteratedFDeriv_comp_right (hf.smooth _ hp.1) p.2 (by simp)

/-- Postcomposition by a continuous linear map. -/
theorem postcomp {f : ℝ → E → X} (hf : SpatiallySmooth a b f) (A : X →L[ℝ] Y) :
    SpatiallySmooth a b (fun t x => A (f t x)) := by
  refine ⟨fun t ht => A.contDiff.comp (hf.smooth t ht), fun k => ?_⟩
  apply ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) X Y A
    ).continuous.comp_continuousOn (hf.joint k)).congr
  intro p hp
  exact A.iteratedFDeriv_comp_left (hf.smooth _ hp.1).contDiffAt (by simp)

private theorem joint_bilinear (k : ℕ) (A : X →L[ℝ] Y →L[ℝ] Z)
    {f : ℝ → E → X} {g : ℝ → E → Y} (hf : SpatiallySmooth a b f)
    (hg : SpatiallySmooth a b g) :
    ContinuousOn (fun p : ℝ × E =>
      iteratedFDeriv ℝ k (fun x => A (f p.1 x) (g p.1 x)) p.2) (Icc a b ×ˢ univ) := by
  induction k generalizing X Y Z with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E Z).symm.continuous.comp_continuousOn
      ((A.continuous.comp_continuousOn hf.continuousOn).clm_apply hg.continuousOn)
  | succ k ih =>
    have hr := ih (A.precompR E) hf hg.deriv
    have hl := ih (A.precompL E) hf.deriv hg
    apply ((continuousMultilinearCurryRightEquiv' ℝ k E Z).symm.continuous.comp_continuousOn
      (hr.add hl)).congr
    intro p hp
    have hF := hf.smooth p.1 hp.1
    have hG := hg.smooth p.1 hp.1
    have hDF := hf.deriv.smooth p.1 hp.1
    have hDG := hg.deriv.smooth p.1 hp.1
    let R : E → E →L[ℝ] Z :=
      fun x => A.precompR E (f p.1 x) (fderiv ℝ (g p.1) x)
    let L : E → E →L[ℝ] Z :=
      fun x => A.precompL E (fderiv ℝ (f p.1) x) (g p.1 x)
    have hR : ContDiff ℝ k R :=
      (((A.precompR E).contDiff.comp hF).clm_apply hDG).of_le (by simp)
    have hL : ContDiff ℝ k L :=
      (((A.precompL E).contDiff.comp hDF).clm_apply hG).of_le (by simp)
    have hd : fderiv ℝ (fun x => A (f p.1 x) (g p.1 x)) = R + L := by
      funext x
      exact A.fderiv_of_bilinear (hF.differentiable (by simp) x)
        (hG.differentiable (by simp) x)
    simp only [Function.comp_apply, Pi.add_apply]
    rw [iteratedFDeriv_succ_eq_comp_right, hd, Function.comp_apply]
    exact congrArg (continuousMultilinearCurryRightEquiv' ℝ k E Z).symm
      (congrFun (iteratedFDeriv_add hR hL) p.2)

/-- Product rule for a continuous bilinear pairing, with no time differentiability
hypothesis. -/
theorem bilinear {f : ℝ → E → X} {g : ℝ → E → Y} (hf : SpatiallySmooth a b f)
    (hg : SpatiallySmooth a b g) (A : X →L[ℝ] Y →L[ℝ] Z) :
    SpatiallySmooth a b (fun t x => A (f t x) (g t x)) :=
  ⟨fun _ ht => (A.contDiff.comp (hf.smooth _ ht)).clm_apply (hg.smooth _ ht),
    fun k => joint_bilinear k A hf hg⟩

/-- Application of a variable continuous linear map to a variable vector. -/
theorem clm_apply {f : ℝ → E → X →L[ℝ] Y} {g : ℝ → E → X}
    (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth a b g) :
    SpatiallySmooth a b (fun t x => f t x (g t x)) :=
  hf.bilinear hg (ContinuousLinearMap.id ℝ _)

end Landau.Linear.SpatiallySmooth
