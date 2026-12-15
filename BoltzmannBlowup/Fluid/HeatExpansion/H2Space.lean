module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Admissible
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Transport

/-!
# Hilbert-space form of the spatial Sobolev norm

The space `X` of §2 (`sec:regular`, `eq:approx`) is a closed linear
subspace of the ambient Hilbert product. `X.rep` and `X.ext` identify
it with the space of weak H² representatives modulo equality almost
everywhere. Free transport restricts to the group `X.shift` on `X`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- The space H²_x(L²_v) as a closed subspace of the derivative data. -/
abbrev X := ↥graphRange.topologicalClosure

variable {f g : Phase → ℝ} {U V : Data}

/-- A represented weak derivative graph belongs to the closed subspace. -/
theorem Represents.mem (h : Represents f U) : U ∈ graphRange.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact (Submodule.mem_orthogonal' _ _).mpr (fun _ hv => WeakData.orthogonal h.weakData hv)

/-- Closed derivative graphs have an actual measurable representative. -/
theorem Represents.of_mem (h : U ∈ graphRange.topologicalClosure) :
    Represents (U base) U := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at h
  exact range_criterion (Lp.stronglyMeasurable _).measurable EventuallyEq.rfl
    ((Submodule.mem_orthogonal' _ _).mp h)

/-- Changing a representative on a null set preserves the graph. -/
theorem Represents.congr (hf : Represents f U) (hg : Measurable g)
    (he : f =ᵐ[phaseVolume] g) : Represents g U :=
  ⟨hg,hf.base_eq.trans he,hf.approximable⟩

/-- Addition of representatives describes the sum in the graph space. -/
theorem Represents.add (hf : Represents f U) (hg : Represents g V) :
    Represents (f+g) (U+V) :=
  (Represents.of_mem (graphRange.topologicalClosure.add_mem hf.mem hg.mem)).congr
    (hf.measurable.add hg.measurable) ((Lp.coeFn_add _ _).trans (hf.base_eq.add hg.base_eq))

/-- Scalar multiplication in the graph space. -/
theorem Represents.smul (hf : Represents f U) (c : ℝ) : Represents (c • f) (c • U) :=
  (Represents.of_mem (graphRange.topologicalClosure.smul_mem c hf.mem)).congr
    (measurable_const.smul hf.measurable) ((Lp.coeFn_smul _ _).trans
      (hf.base_eq.mono fun _ h => congrArg (c • ·) h))

namespace X

/-- A canonical measurable representative of an element of the Hilbert space. -/
def eval (x : X) : Phase → ℝ := x.val base

/-- The canonical representative has the prescribed weak derivatives. -/
theorem rep (x : X) : Represents (eval x) x.val := Represents.of_mem x.property

/-- A representative determines the entire graph. -/
theorem ext {x y : X} (h : eval x =ᵐ[phaseVolume] eval y) : x = y :=
  Subtype.ext ((rep x).unique (rep y) h)

/-- The free transport isometry of H². -/
def shift (a : ℝ) : X →ₗᵢ[ℝ] X where
  toFun x := ⟨transport a x.val,((rep x).transport a).1.mem⟩
  map_add' _ _ := Subtype.ext (map_add (transport a) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (transport a) _ _)
  norm_map' x := (transport a).norm_map x.val

/-- Spatial shift of an arbitrary representative. -/
theorem shift_rep {x : X} (hf : Represents f x.val) (a : ℝ) :
    Represents (f ∘ shear a) (shift a x).val := (hf.transport a).1

/-- Transport starts at the identity. -/
theorem shift_zero (x : X) : shift 0 x = x := Subtype.ext (transport_zero _)

/-- Transport is a group of isometries. -/
theorem shift_add (a b : ℝ) (x : X) : shift a (shift b x) = shift (a+b) x :=
  Subtype.ext (transport_add _ _ _)

/-- Joint strong continuity on H². -/
theorem shift_continuous : Continuous (fun p : ℝ × X => shift p.1 p.2) :=
  (transport_continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end X

end BoltzmannBlowup.Fluid.H2
