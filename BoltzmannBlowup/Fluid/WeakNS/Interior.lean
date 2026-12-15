module

public import BoltzmannBlowup.Fluid.WeakNS.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spacetime test functions and integrability

All terms of the distributional formulation of `eq:NS` are integrable
before invoking the equations. This uses smooth compact support of
the spacetime tests and the Sobolev regularity of velocity alone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

open Pressure

variable {S t : ℝ} {φ ψ f : Scalar} {u : Field} {W : Idx → Scalar}

namespace Interior

/-- Each spatial slice is an admissible test. -/
theorem slice (h : Interior S φ) (t : ℝ) : Test (φ t) := by
  refine ⟨h.smooth.comp (show ContDiff ℝ ∞ (fun x : Vel => (t,x)) by fun_prop),?_⟩
  exact HasCompactSupport.intro (h.compact.isCompact.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (t,x))
      fun hs => hx ⟨(t,x),hs,rfl⟩

/-- Outside the open interval the test is zero on the entire slice. -/
theorem outside (h : Interior S φ) (ht : t ∉ Ioo 0 S) (x : Vel) : φ t x = 0 :=
  image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (t,x))
    fun hs => ht (h.inside hs).1

private theorem along (h : Interior S φ) (v : ℝ × Vel)
    (he : Function.uncurry ψ = fun z => fderiv ℝ (Function.uncurry φ) z v) :
    Interior S ψ := by
  constructor <;> rw [he]
  · exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · exact h.compact.fderiv_apply ℝ v
  · exact (tsupport_fderiv_apply_subset ℝ v).trans h.inside

/-- Ordinary time differentiation keeps the test in the same open slab. -/
theorem time (h : Interior S φ) : Interior S (dt φ) := by
  refine h.along (1,0) ?_
  funext z
  exact ((h.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    (f := fun s => (s,z.2)) (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2))).deriv

/-- The time derivative on each vertical line. -/
theorem derivative (h : Interior S φ) (t : ℝ) (x : Vel) :
    HasDerivAt (fun s => φ s x) (dt φ t x) t :=
  ((h.smooth.comp (show ContDiff ℝ ∞ (fun s : ℝ => (s,x)) by fun_prop)).differentiable
    (by simp) t).hasDerivAt

/-- Spatial derivatives preserve smoothness and interior support. -/
theorem coord (h : Interior S φ) (i : Idx) : Interior S (dx i φ) := by
  refine h.along (0,axis i) ?_
  funext z
  have hp : HasFDerivAt (fun x : Vel => (z.1,x))
      (ContinuousLinearMap.inr ℝ ℝ Vel) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (Function.uncurry φ ∘ fun x => (z.1,x)) z.2 (axis i) = _
  rw [((h.smooth.differentiable (by simp) z).hasFDerivAt.comp _ hp).fderiv]
  rfl

/-- Interior tests are closed under addition. -/
theorem add (h : Interior S φ) (k : Interior S ψ) : Interior S (φ + ψ) :=
  ⟨h.smooth.add k.smooth,h.compact.add k.compact,
    (tsupport_add _ _).trans (union_subset h.inside k.inside)⟩

/-- The spatial Laplacian of a spacetime test is another such test. -/
theorem laplacian (h : Interior S φ) : Interior S (fun r => lap (φ r)) := by
  have hd (i : Idx) := (h.coord i).coord i
  simp only [lap,Fin.sum_univ_three]
  exact ((hd 0).add (hd 1)).add (hd 2)

/-- Integrability of a Sobolev field multiplied by a moving test. -/
theorem product (h : Interior S φ) (hS : 0 ≤ S) (hf : SobolevSlab S f) :
    Integrable (Function.uncurry fun s x => f s x * φ s x) (slab S) := by
  have hs : S ∈ Icc 0 S := right_mem_Icc.mpr hS
  have hm : MemLp (Function.uncurry f) 2 (slab S) :=
    (memLp_two_iff_integrable_sq (measurable_slab hf.joint hs)).mpr (slab_square hf hs)
  exact hm.integrable_mul (h.smooth.continuous.memLp_of_hasCompactSupport (p := 2) h.compact)

/-- Integrability in time of the spatial pairing against a moving test. -/
theorem paired (h : Interior S φ) (hS : 0 ≤ S) (hf : SobolevSlab S f) :
    IntegrableOn (fun t => pair (f t) (φ t)) (Icc 0 S) :=
  (h.product hS hf).integral_prod_left

end Interior

/-- Finite integral in the distributional divergence law. -/
theorem divergence_integrable (hS : 0 ≤ S) (hu : ∀ i, SobolevSlab S (component u i))
    (h : Interior S φ) :
    IntegrableOn (fun t => pairing (value u t) (fun i => D i (φ t))) (Icc 0 S) :=
  integrable_finsetSum _ fun i _ => (h.coord i).paired hS (hu i)

/-- Finite integral in the distributional momentum law. -/
theorem momentum_integrable (hS : 0 ≤ S) (hu : ∀ i, SobolevSlab S (component u i))
    (h : ∀ i, Interior S (W i)) (ν : ℝ) :
    IntegrableOn (fun t => pairing (value u t) (fun i => dt (W i) t) +
      action ν (value u t) (fun i => W i t)) (Icc 0 S) := by
  refine Integrable.add (integrable_finsetSum _ fun i _ => (h i).time.paired hS (hu i))
    (integrable_finsetSum _ fun i _ => ?_)
  exact (((h i).laplacian.paired hS (hu i)).const_mul ν).add
    (integrable_finsetSum _ fun j _ =>
      ((h i).coord j).paired hS (source_mul (hu i) (hu j)).toSobolevSlab)

end BoltzmannBlowup.Fluid.WeakNS
