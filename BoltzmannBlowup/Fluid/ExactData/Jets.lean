module

public import BoltzmannBlowup.Fluid.ExactData.Extension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spatial and parameter derivatives of the extended increment

For the data in §2 (`eq:approx`), differentiating the extension in
space commutes with taking the first variation in the expansion
parameter. All these derivatives remain joint Schwartz functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open BoltzmannBlowup.Fluid.Regular
open scoped SchwartzMap

/-- Constant directional derivative on the enlarged domain. -/
def directional (b : Domain) (F : 𝓢(Domain,ℝ)) : 𝓢(Domain,ℝ) :=
  SchwartzMap.evalCLM ℝ Domain ℝ b (SchwartzMap.fderivCLM ℝ Domain ℝ F)

/-- The two derivatives can be taken in either order. -/
theorem commute (b c : Domain) (F : 𝓢(Domain,ℝ)) :
    directional b (directional c F) = directional c (directional b F) := by
  refine SchwartzMap.ext fun z => ?_
  have hg : ContDiff ℝ ∞ F := F.smooth ⊤
  have h : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hs := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun w => fderiv ℝ F w c) z b =
    fderiv ℝ (fun w => fderiv ℝ F w b) z c
  rw [fderiv_clm_apply h (differentiableAt_const c),
    fderiv_clm_apply h (differentiableAt_const b)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    (hasFDerivAt_const _ _).fderiv, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- Linear embedding of a spatial direction. -/
def spatial : Vel →L[ℝ] Domain where
  toFun y := point 0 0 y 0
  map_add' x y := by simp [point,Prod.mk_add_mk]
  map_smul' c x := by simp [point,Prod.smul_mk]
  cont := by unfold point; fun_prop

/-- Spatial derivatives of the joint Schwartz function, indexed by
ordered words of coordinate directions. -/
def jet : List (Fin 3) → 𝓢(Domain,ℝ) → 𝓢(Domain,ℝ)
  | [], F => F
  | i :: l, F => directional (spatial (axis i)) (jet l F)

/-- The expansion direction. -/
def e : Domain := point 1 0 0 0

/-- Derivative in the expansion parameter. -/
theorem deriv_parameter (F : 𝓢(Domain,ℝ)) (s a : ℝ) (x v : Vel) :
    HasDerivAt (fun t => F (point t a x v)) (directional e F (point s a x v)) s := by
  have h : HasDerivAt (fun t => point t a x v) e s := by
    have hh := ((hasDerivAt_id' s).smul_const e).const_add (point 0 a x v)
    rw [one_smul] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      by simp [e,point,Prod.mk_add_mk,Prod.smul_mk])
  exact F.differentiableAt.hasFDerivAt.comp_hasDerivAt s h

/-- Spatial differentiation of the joint extension commutes with
differentiation in the expansion parameter. -/
theorem parameter_jet (l : List (Fin 3)) (F : 𝓢(Domain,ℝ)) :
    jet l (directional e F) = directional e (jet l F) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [jet,jet,ih,commute]

/-- Spatial derivatives of a slice are restrictions of the corresponding
spatial derivatives of the joint extension. -/
theorem jet_apply (l : List (Fin 3)) (F : 𝓢(Domain,ℝ)) (s a : ℝ) (v : Vel) :
    xDeriv l (fun x => F (point s a x v)) = fun x => jet l F (point s a x v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [xDeriv,ih]
    have h : HasFDerivAt (fun y => point s a y v) spatial x := by
      refine (spatial.hasFDerivAt.const_add (point s a 0 v)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      change point s a y v = point s a 0 v + point 0 0 y 0
      simp [point,Prod.mk_add_mk]
    exact DFunLike.congr_fun ((jet l F).differentiableAt.hasFDerivAt.comp x h).fderiv
      (axis i)

variable {u : Vel → Vel} {ψ : Vel → ℝ} {r a : ℝ} {F : 𝓢(Domain,ℝ)}

/-- The derivative of the extension at zero is fixed by its agreement
with the Maxwellian over the interval. -/
theorem Extension.first (h : Extension u ψ r F) (ha : |a| ≤ 1) (x v : Vel) :
    directional e F (point 0 a x v) = sqrtM v * Expansion.lead (u x) (a * ψ x) v := by
  refine (deriv_parameter F 0 a x v).unique
    ((variation_deriv u ψ a x v).congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) h.pos] with s hs
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
  exact h.eq s a hs.le ha x v

/-- Every spatial derivative vanishes at zero expansion parameter. -/
theorem Extension.jet_zero (h : Extension u ψ r F) (ha : |a| ≤ 1)
    (l : List (Fin 3)) (x v : Vel) : jet l F (point 0 a x v) = 0 := by
  have hz : (fun y => F (point 0 a y v)) = 0 :=
    funext fun y => (h.eq 0 a (by simpa using h.pos.le) ha y v).trans (variation_zero _ _ _ _ _)
  have hd : xDeriv l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      funext y
      rw [xDeriv,ih,fderiv_zero]
      rfl
  have hq := congrFun (jet_apply l F 0 a v) x
  rw [hz,hd] at hq
  exact hq.symm


end BoltzmannBlowup.Fluid.Thermal.ExactData
