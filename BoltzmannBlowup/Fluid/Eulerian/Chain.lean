module

public import BoltzmannBlowup.Fluid.Statement
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Eulerian and material derivatives on the half-open time slab

For the scaled equation `eq:BE` (1.1) in §1, `ClassicalSolution`
specifies the derivative along every free flight. The chain rule
`line_derivative` separates that derivative into its time and spatial
terms on the entire slab, including its left endpoint.
`characteristic_iff` gives both implications under joint C¹ regularity.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Eulerian

variable {T t ε : ℝ} {F : Gas} {x v : Vel} {D : (ℝ × Phase) →L[ℝ] ℝ}

/-- Restriction of a space-time differential to the line of fixed phase
point. Only times in the slab enter the derivative. -/
theorem time_of_joint (h : HasFDerivWithinAt (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2)
    D (Ico 0 T ×ˢ univ) (t,x,v)) :
    HasDerivWithinAt (fun s => F s x v) (D (1,0,0)) (Ico 0 T) t := by
  have hp := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (x,v))
  exact h.comp_hasDerivWithinAt t (f := fun s => (s,x,v)) hp.hasDerivWithinAt
    (fun _ hs => ⟨hs,mem_univ _⟩)

/-- The spatial gradient is the restriction of the space-time differential
to unrestricted position variations, also at the initial time. -/
theorem spatial_of_joint (ht : t ∈ Ico 0 T)
    (h : HasFDerivWithinAt (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2)
      D (Ico 0 T ×ˢ univ) (t,x,v)) (w : Vel) :
    ⟪w, gradient (fun y => F t y v) x⟫ = D (0,w,0) := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have hm : ∀ᶠ y in 𝓝 x, (t,y,v) ∈ Ico (0:ℝ) T ×ˢ univ :=
    Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩
  have hx := h.comp_hasFDerivAt x (f := fun y => (t,y,v)) hp hm
  rw [real_inner_comm, inner_gradient_left]
  exact congrArg (fun L : Vel →L[ℝ] ℝ => L w) hx.fderiv

/-- The derivative along a free flight is the sum of the fixed-point
time derivative and ε⁻¹ times the spatial derivative in direction v. -/
theorem line_derivative
    (h : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ))
    (ε : ℝ) (ht : t ∈ Ico 0 T) (y v : Vel) :
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      (derivWithin (fun s => F s (freeX ε t y v) v) (Ico 0 T) t +
        ε⁻¹ * ⟪v, gradient (fun z => F t z v) (freeX ε t y v)⟫) (Ico 0 T) t := by
  let x := freeX ε t y v
  have hd := (h.differentiableOn one_ne_zero (t,x,v) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  have hx : HasDerivAt (fun s => freeX ε s y v) (ε⁻¹ • v) t := by
    simpa only [freeX, one_div] using (((hasDerivAt_id' t).div_const ε).smul_const v).const_add y
  have hp := (hasDerivAt_id' t).prodMk (hx.prodMk (hasDerivAt_const t v))
  have hl := hd.comp_hasDerivWithinAt t (f := fun s => (s,freeX ε s y v,v))
    (s := Ico 0 T) hp.hasDerivWithinAt (fun _ hs => ⟨hs,mem_univ _⟩)
  refine hl.congr_deriv ?_
  rw [(time_of_joint hd).derivWithin (uniqueDiffOn_Ico _ _ _ ht),
    spatial_of_joint ht hd, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

/-- The characteristic clause in `ClassicalSolution` is equivalent to the
Eulerian form of (1.1) on the whole half-open slab. -/
theorem characteristic_iff
    (h : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ))
    (ε : ℝ) :
    (∀ t ∈ Ico 0 T, ∀ y v,
      HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
        ((ε^2)⁻¹ * Q (F t (freeX ε t y v)) (F t (freeX ε t y v)) v) (Ico 0 T) t) ↔
    (∀ t ∈ Ico 0 T, ∀ x v,
      derivWithin (fun s => F s x v) (Ico 0 T) t +
        ε⁻¹ * ⟪v, gradient (fun z => F t z v) x⟫ =
        (ε^2)⁻¹ * Q (F t x) (F t x) v) := by
  constructor
  · intro he t ht x v
    let y := x - (t/ε) • v
    have hy : freeX ε t y v = x := sub_add_cancel _ _
    have hu := uniqueDiffOn_Ico 0 T t ht
    have hl := ((line_derivative h ε ht y v).derivWithin hu).symm.trans
      ((he t ht y v).derivWithin hu)
    rwa [hy] at hl
  · exact fun he t ht y v =>
      (line_derivative h ε ht y v).congr_deriv (he t ht (freeX ε t y v) v)

end BoltzmannBlowup.Fluid.Eulerian
