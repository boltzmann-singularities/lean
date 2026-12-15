module

public import BoltzmannBlowup.Fluid.Expansion.Path
public import BoltzmannBlowup.Fluid.Energy.Squares

/-!
# Bounds for families of spatial coefficients

In §2 (`sec:regular`, `eq:approx`) the trajectory and its products
require bounds uniform in the small thermal amplitude. For the
temperature cutoff we also need an estimate uniform in its spatial
radius. The spaces `Multiplier` and `Spatial` record the required
bounds for families with an arbitrary parameter type.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular
open Energy (SquareBound)

/-- Scalar field on a space-time slab. -/
abbrev Scalar := ℝ → Vel → ℝ

/-- Uniform boundedness and joint continuity, with no parameter regularity required. -/
structure SupValue {ι : Type*} (S : ℝ) (f : ι → Scalar) : Prop where
  /-- Continuous individual members on the slab. -/
  cont : ∀ a, ContinuousOn (Function.uncurry (f a)) (Icc 0 S ×ˢ univ)
  /-- One common supremum bound. -/
  sup : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ t ∈ Icc 0 S, ∀ x, |f a t x| ≤ B

/-- A bounded family with a common L² estimate. -/
structure SpaceValue {ι : Type*} (S : ℝ) (f : ι → Scalar) : Prop extends SupValue S f where
  /-- One common bound on the squared spatial L² norms. -/
  square : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ t ∈ Icc 0 S, SquareBound volume (f a t) B

variable {ι : Type*} {S : ℝ} {f g : ι → Scalar}

/-- Each time slice is continuous. -/
theorem SupValue.slice (h : SupValue S f) (a : ι) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Continuous (f a t) :=
  (h.cont a).comp_continuous (f := fun x : Vel => (t, x)) (by fun_prop)
    (fun _ => ⟨ht, trivial⟩)

/-- Equality on the slab suffices to transfer all these estimates. -/
theorem SpaceValue.congr (hf : SpaceValue S f)
    (he : ∀ a, ∀ t ∈ Icc 0 S, f a t = g a t) : SpaceValue S g where
  cont a := (hf.cont a).congr fun p hp => congrFun (he a _ hp.1).symm p.2
  sup := by
    obtain ⟨B, hB, h⟩ := hf.sup
    exact ⟨B, hB, fun a t ht => by rw [← he a t ht]; exact h a t ht⟩
  square := by
    obtain ⟨B, hB, h⟩ := hf.square
    exact ⟨B, hB, fun a t ht => by rw [← he a t ht]; exact h a t ht⟩

/-- Sum of two uniformly square-integrable families. -/
theorem SpaceValue.add (hf : SpaceValue S f) (hg : SpaceValue S g) :
    SpaceValue S (fun a t x => f a t x + g a t x) where
  cont a := (hf.cont a).add (hg.cont a)
  sup := by
    obtain ⟨B, hB, hb⟩ := hf.sup
    obtain ⟨D, hD, hd⟩ := hg.sup
    exact ⟨B + D, by positivity, fun a t ht x =>
      (abs_add_le _ _).trans (add_le_add (hb a t ht x) (hd a t ht x))⟩
  square := by
    obtain ⟨B, hB, hb⟩ := hf.square
    obtain ⟨D, hD, hd⟩ := hg.square
    exact ⟨2 * (B + D), by positivity, fun a t ht => (hb a t ht).add (hd a t ht)⟩

/-- In a product only one factor needs a spatial L² bound. -/
theorem SpaceValue.mul (hf : SpaceValue S f) (hg : SupValue S g) :
    SpaceValue S (fun a t x => f a t x * g a t x) where
  cont a := (hf.cont a).mul (hg.cont a)
  sup := by
    obtain ⟨B, hB, hb⟩ := hf.sup
    obtain ⟨D, hD, hd⟩ := hg.sup
    refine ⟨B * D, by positivity, fun a t ht x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hb a t ht x) (hd a t ht x) (abs_nonneg _) hB
  square := by
    obtain ⟨B, hB, hb⟩ := hf.square
    obtain ⟨D, hD, hd⟩ := hg.sup
    refine ⟨D ^ 2 * B, by positivity, fun a t ht => ?_⟩
    have h := hb a t ht
    refine SquareBound.of_le (h.meas.mul (hg.slice a ht).measurable)
      (h.int.const_mul (D ^ 2)) (ae_of_all _ fun x => ?_) ?_
    · rw [mul_pow, mul_comm]
      have hx := pow_le_pow_left₀ (abs_nonneg _) (hd a t ht x) 2
      rw [sq_abs] at hx
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h.le (sq_nonneg D)

/-- Spatial derivatives of an indexed family. -/
def spatialJet (l : List Idx) (f : ι → Scalar) : ι → Scalar :=
  fun a t => xDeriv l (f a t)

/-- Smooth multipliers with bounded spatial derivatives of all orders. -/
structure Multiplier {ι : Type*} (S : ℝ) (f : ι → Scalar) : Prop where
  /-- Spatial smoothness, including both time endpoints. -/
  smooth : ∀ a, ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f a t)
  /-- Uniform regularity of all derivatives. -/
  bound : ∀ l : List Idx, SupValue S (spatialJet l f)

/-- Smooth functions with all spatial derivatives bounded in both L² and L∞. -/
structure Spatial {ι : Type*} (S : ℝ) (f : ι → Scalar) : Prop where
  /-- Spatial smoothness. -/
  smooth : ∀ a, ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f a t)
  /-- Uniform bounds on every derivative, including the function itself. -/
  bound : ∀ l : List Idx, SpaceValue S (spatialJet l f)

/-- Forget the spatial L² bounds. -/
theorem Spatial.multiplier (h : Spatial S f) : Multiplier S f :=
  ⟨h.smooth, fun l => (h.bound l).toSupValue⟩

/-- The spatial regularity of a fixed fluid coefficient gives a constant family. -/
theorem spatial_fluid {u : Scalar} (hu : HydroRegular S u) :
    Spatial S (fun _ : ι => u) where
  smooth _ := hu.smooth
  bound l := by
    obtain ⟨B, hB, hb⟩ := hu.bounds l
    exact ⟨⟨fun _ => hu.continuous l, B, hB, fun _ t ht => (hb t ht).1⟩,
      B, hB, fun _ t ht => ⟨(smooth_xDeriv (hu.smooth t ht) l).continuous.measurable,
        (hb t ht).2.1, (hb t ht).2.2⟩⟩

/-- Concatenating derivative words realises composition in the same order. -/
theorem xDeriv_append (l m : List Idx) (u : Vel → ℝ) :
    xDeriv (l ++ m) u = xDeriv l (xDeriv m u) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, xDeriv, ih]

/-- Iteration of spatial jets. -/
theorem spatialJet_append (l m : List Idx) (f : ι → Scalar) :
    spatialJet (l ++ m) f = spatialJet l (spatialJet m f) :=
  funext fun a => funext fun t => xDeriv_append l m (f a t)

/-- Spatial derivatives of multipliers are multipliers. -/
theorem Multiplier.jet (h : Multiplier S f) (m : List Idx) : Multiplier S (spatialJet m f) where
  smooth a t ht := smooth_xDeriv (h.smooth a t ht) m
  bound l := by rw [← spatialJet_append]; exact h.bound _

/-- Stability of the spatial estimates under arbitrary additional derivatives. -/
theorem Spatial.jet (h : Spatial S f) (m : List Idx) : Spatial S (spatialJet m f) where
  smooth a t ht := smooth_xDeriv (h.smooth a t ht) m
  bound l := by rw [← spatialJet_append]; exact h.bound _

end BoltzmannBlowup.Fluid.Expansion
