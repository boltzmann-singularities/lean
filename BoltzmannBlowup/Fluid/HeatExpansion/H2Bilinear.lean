module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Space

/-!
# The bounded bilinear map on H²

In §2 (`sec:regular`, `eq:approx`) the nonlinear source is a bounded
bilinear operation `X.gamma`. Its value on any pair of measurable
representatives is identified in `X.gamma_rep`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace X

variable {f g : Phase → ℝ} {x y : X}

/-- Existence of a representative of the collision product in the Hilbert space. -/
theorem product_exists (x y : X) :
    ∃ z : X, Represents (collision (eval x) (eval y)) z.val ∧
      ‖z‖ ≤ Real.sqrt collisionConstant * ‖x‖ * ‖y‖ := by
  obtain ⟨W,hw,hb⟩ := (rep x).collision (rep y)
  exact ⟨⟨W,hw.mem⟩,hw,hb⟩

/-- The product as a function of two H² equivalence classes. -/
def product (x y : X) : X := (product_exists x y).choose

/-- The product is the velocity collision on arbitrary representatives. -/
theorem product_rep (hf : Represents f x.val) (hg : Represents g y.val) :
    Represents (collision f g) (product x y).val :=
  (product_exists x y).choose_spec.1.congr (measurable_collision hf.measurable hg.measurable)
    ((Admissible.of_rep (rep x)).congr (Admissible.of_rep (rep y)) (Admissible.of_rep hf)
      (Admissible.of_rep hg) hf.base_eq hg.base_eq)

/-- The product is symmetric in its arguments. -/
theorem product_comm (x y : X) : product x y = product y x :=
  Subtype.ext ((product_rep (rep x) (rep y)).unique (product_rep (rep y) (rep x))
    (EventuallyEq.of_eq (Core.comm _ _)))

/-- Left additivity of the product. -/
theorem product_add (x y z : X) : product (x+y) z = product x z + product y z := by
  have hh : Represents (eval x + eval y) (x+y).val := (rep x).add (rep y)
  exact Subtype.ext ((product_rep hh (rep z)).unique
    ((product_rep (rep x) (rep z)).add (product_rep (rep y) (rep z)))
    ((Admissible.of_rep (rep x)).add_left (Admissible.of_rep (rep y))
      (Admissible.of_rep (rep z))))

/-- Left homogeneity of the product. -/
theorem product_smul (c : ℝ) (x y : X) : product (c • x) y = c • product x y := by
  have hh : Represents (c • eval x) (c • x).val := (rep x).smul c
  exact Subtype.ext ((product_rep hh (rep y)).unique
    ((product_rep (rep x) (rep y)).smul c) (EventuallyEq.of_eq (Admissible.smul_left _ _ _)))

/-- The collision operator as a continuous bilinear map on H²_x(L²_v). -/
def gamma : X →L[ℝ] X →L[ℝ] X :=
  (LinearMap.mk₂ ℝ product product_add product_smul
    (fun x y z => by rw [product_comm,product_add,product_comm y x,product_comm z x])
    (fun c x y => by rw [product_comm,product_smul,product_comm y x])).mkContinuous₂
      (Real.sqrt collisionConstant) (fun x y => (product_exists x y).choose_spec.2)

/-- The collision integral represents the bounded bilinear map. -/
theorem gamma_rep (hf : Represents f x.val) (hg : Represents g y.val) :
    Represents (collision f g) (gamma x y).val := product_rep hf hg

/-- Symmetry of the collision map. -/
theorem gamma_comm (x y : X) : gamma x y = gamma y x := product_comm x y

end X

end BoltzmannBlowup.Fluid.H2
