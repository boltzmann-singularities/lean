module

public import Landau.Diffusion.Geometry
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate derivatives and integration by parts

Section 4.1, the test of (1.1) (`eq:Landau`) by the collision invariants.
The notation `HasPartial` keeps track of ordinary derivatives along a
coordinate line. The lemmas `hasPartial_first` and `hasPartial_second`
identify these derivatives with those in the physical equation.
`integral_partial_zero` uses integration by parts on all of velocity
space under absolute convergence of the flux and its derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Landau.Conservation

/-- First velocity derivative on a coordinate vector. -/
def first (h : Vel → ℝ) (i : Fin 3) (v : Vel) : ℝ :=
  fderiv ℝ h v (basisVec i)

/-- The coordinate Hessian, in the order of the collision operator. -/
def second (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  fderiv ℝ (fderiv ℝ h) v (basisVec i) (basisVec j)

/-- The coordinate derivative of f at v is a. -/
def HasPartial (i : Fin 3) (v : Vel) (f : Vel → ℝ) (a : ℝ) : Prop :=
  HasDerivAt (fun t : ℝ => f (v + t • basisVec i)) a 0

namespace HasPartial

variable {i : Fin 3} {v : Vel} {f g : Vel → ℝ} {a b : ℝ}

/-- A constant has zero partial derivatives. -/
theorem const (i : Fin 3) (v : Vel) (c : ℝ) : HasPartial i v (fun _ => c) 0 :=
  hasDerivAt_const _ _

/-- Derivative of a sum. -/
theorem add (hf : HasPartial i v f a) (hg : HasPartial i v g b) :
    HasPartial i v (fun u => f u + g u) (a + b) :=
  HasDerivAt.add hf hg

/-- Derivative of a difference. -/
theorem sub (hf : HasPartial i v f a) (hg : HasPartial i v g b) :
    HasPartial i v (fun u => f u - g u) (a - b) :=
  HasDerivAt.sub hf hg

/-- Derivative of a product. -/
theorem mul (hf : HasPartial i v f a) (hg : HasPartial i v g b) :
    HasPartial i v (fun u => f u * g u) (a * g v + f v * b) := by
  unfold HasPartial at *
  simpa only [zero_smul, add_zero, Pi.mul_def] using hf.mul hg

/-- Derivative after multiplying by a constant on the left. -/
theorem const_mul (c : ℝ) (hf : HasPartial i v f a) :
    HasPartial i v (fun u => c * f u) (c * a) :=
  HasDerivAt.const_mul c hf

/-- Derivative after multiplying by a constant on the right. -/
theorem mul_const (hf : HasPartial i v f a) (c : ℝ) :
    HasPartial i v (fun u => f u * c) (a * c) :=
  HasDerivAt.mul_const hf c

/-- Derivative of a quotient with a nonvanishing denominator. -/
theorem div (hf : HasPartial i v f a) (hg : HasPartial i v g b) (hne : g v ≠ 0) :
    HasPartial i v (fun u => f u / g u) ((a * g v - f v * b) / g v ^ 2) := by
  unfold HasPartial at *
  simpa only [zero_smul, add_zero, Pi.div_def] using hf.div hg (by simpa using hne)

/-- Derivative of a nonnegative integer power. -/
theorem pow (hf : HasPartial i v f a) (n : ℕ) :
    HasPartial i v (fun u => f u ^ n) (n * f v ^ (n - 1) * a) := by
  unfold HasPartial at *
  simpa only [zero_smul, add_zero, Pi.pow_def] using hf.pow n

/-- Derivative of a square root at a positive argument. -/
theorem sqrt (hf : HasPartial i v f a) (hp : 0 < f v) :
    HasPartial i v (fun u => Real.sqrt (f u)) (a / (2 * Real.sqrt (f v))) := by
  unfold HasPartial at *
  simpa only [zero_smul, add_zero] using hf.sqrt (by simpa using hp.ne')

/-- Translate a velocity field by w. -/
theorem shift (w : Vel) (hf : HasPartial i (v - w) f a) :
    HasPartial i v (fun u => f (u - w)) a := by
  unfold HasPartial at *
  simpa only [sub_add_eq_add_sub] using hf

/-- Simplify the expression for a partial derivative. -/
theorem congr (hf : HasPartial i v f a) (he : a = b) : HasPartial i v f b := he ▸ hf

/-- Differentiate a finite coordinate sum. -/
theorem sum {F : Fin 3 → Vel → ℝ} {A : Fin 3 → ℝ}
    (h : ∀ j, HasPartial i v (F j) (A j)) :
    HasPartial i v (fun u => ∑ j, F j u) (∑ j, A j) :=
  HasDerivAt.fun_sum (A := fun j (t : ℝ) => F j (v + t • basisVec i)) fun j _ => h j

end HasPartial

/-- The derivative of the squared speed. -/
theorem hasPartial_norm_sq (i : Fin 3) (v : Vel) :
    HasPartial i v (fun u => ‖u‖ ^ 2) (2 * v i) := by
  have he := (((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec i)).const_add v).norm_sq
  simpa only [HasPartial, zero_smul, add_zero, one_smul,
    show ⟪v, basisVec i⟫ = v i by simp [basisVec, EuclideanSpace.inner_single_right]] using he

/-- The derivative of a velocity coordinate. -/
theorem hasPartial_coord (i j : Fin 3) (v : Vel) :
    HasPartial i v (fun u => u j) (if j = i then 1 else 0) := by
  have he := ((EuclideanSpace.proj j : Vel →L[ℝ] ℝ).hasFDerivAt (x := v)).hasLineDerivAt
    (basisVec i)
  change HasPartial i v (fun u => u j) (basisVec i j) at he
  rwa [basisVec_apply] at he

/-- The first Fréchet derivative gives the expected partial derivative. -/
theorem hasPartial_first {h : Vel → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 3) (v : Vel) :
    HasPartial i v h (first h i v) :=
  ((hh.differentiable (by simp) v).hasFDerivAt).hasLineDerivAt (basisVec i)

/-- The second Fréchet derivative gives the derivative of a coordinate
component of the gradient. -/
theorem hasPartial_second {h : Vel → ℝ} (hh : ContDiff ℝ ∞ h) (i j : Fin 3) (v : Vel) :
    HasPartial i v (first h j) (second h i j v) := by
  have h' := (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v
  have ht := (h'.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec j) v)).hasLineDerivAt
    (basisVec i)
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at ht
  exact ht

/-- An absolutely integrable flux with absolutely integrable partial
derivative contributes no boundary term. -/
theorem integral_partial_zero {i : Fin 3} {f df : Vel → ℝ} (hf : Integrable f)
    (hdf : Integrable df) (hd : ∀ v, HasPartial i v f (df v)) : (∫ v, df v) = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ : Vel => (1 : ℝ)) (f' := fun _ => 0) (g := f) (g' := df) (v := basisVec i)
    (by simp)
    (by simpa using hdf) (by simpa using hf)
    (fun v _ => HasPartial.const i v 1) (fun v _ => hd v)
  simpa using h

end Landau.Conservation
