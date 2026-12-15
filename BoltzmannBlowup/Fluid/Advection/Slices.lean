module

public import BoltzmannBlowup.Fluid.Advection.Integral

/-!
# Bounded derivatives on temperature slices

The heat propagator in §2 (`sec:regular`) acts on smooth functions
whose spatial derivatives are bounded. `Slice` records this condition,
and `regular_of_spatial` connects the uniform estimates to the
hydrodynamic regularity used in `eq:approx`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

/-- Smooth function on a time slice with bounded derivatives of every order. -/
structure Slice (f : Vel → ℝ) : Prop where
  /-- Spatial smoothness. -/
  smooth : ContDiff ℝ ∞ f
  /-- Global bounds, including order zero. -/
  bound : ∀ l, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |xDeriv l f x| ≤ B

namespace Slice

variable {f : Vel → ℝ}

/-- Uniform bound for the value. -/
theorem value (h : Slice f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := h.bound []

/-- Every spatial derivative is another bounded smooth slice. -/
theorem word (h : Slice f) (l : List Idx) : Slice (xDeriv l f) where
  smooth := smooth_xDeriv h.smooth l
  bound m := by rw [← xDeriv_append]; exact h.bound _

/-- A coordinate derivative is another bounded smooth slice. -/
theorem coord (h : Slice f) (i : Idx) : Slice (D i f) := h.word [i]

/-- Uniform bound for the Fréchet derivative. -/
theorem gradient (h : Slice f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B := by
  choose b hb he using fun i => (h.coord i).value
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => hb i),fun x => ?_⟩
  refine (norm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact he i x

/-- Translations leave derivative bounds unchanged. -/
theorem translate (h : Slice f) (a : Vel) (l : List Idx) :
    xDeriv l (fun x => f (x + a)) = fun x => xDeriv l f (x + a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    have hd := ((h.word l).smooth.differentiable (by simp) (x + a)).hasFDerivAt
    have he := hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)
    simp only [xDeriv,ih]
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L (axis i)) he.fderiv

end Slice

variable {S t : ℝ} {f g : Scalar}

/-- Smooth compactly supported data give admissible slices. -/
theorem seed_slice {ψ : Vel → ℝ} (h : Seed ψ) : Slice ψ where
  smooth := h.smooth
  bound l := by
    obtain ⟨B,hB,hb,_⟩ := Expansion.cutoff_bounds h.smooth h.compact l
    exact ⟨B,hB,hb⟩

/-- Spatial multiplier on the full interval. -/
abbrev Bounded (S : ℝ) (f : Scalar) :=
  Expansion.Multiplier S (fun _ : Unit => f)

/-- The multiplier estimates on a single time slice. -/
theorem bounded_slice (h : Bounded S f) (ht : t ∈ Icc 0 S) : Slice (f t) where
  smooth := h.smooth () t ht
  bound l := by
    obtain ⟨B,hB,hb⟩ := (h.bound l).sup
    exact ⟨B,hB,hb () t ht⟩

/-- The hydrodynamic bounds control every order as a multiplier. -/
theorem bounded_of_regular (h : HydroRegular S f) : Bounded S f :=
  (Expansion.spatial_fluid h).multiplier

/-- A regular hydrodynamic path has bounded smooth slices. -/
theorem regular_slice (h : HydroRegular S f) (ht : t ∈ Icc 0 S) : Slice (f t) :=
  bounded_slice (bounded_of_regular h) ht

/-- A constant family of spatial estimates gives the required uniform bounds. -/
theorem regular_of_spatial (h : Expansion.Spatial S (fun _ : Unit => f)) :
    HydroRegular S f where
  smooth := h.smooth ()
  continuous l := (h.bound l).cont ()
  bounds l := by
    obtain ⟨A,hA,ha⟩ := (h.bound l).sup
    obtain ⟨B,_,hb⟩ := (h.bound l).square
    refine ⟨max A B,hA.trans (le_max_left ..),fun t ht =>
      ⟨fun x => (ha () t ht x).trans (le_max_left ..),
        (hb () t ht).int,(hb () t ht).le.trans (le_max_right ..)⟩⟩

/-- Addition preserves uniform hydrodynamic regularity. -/
theorem regular_add (hf : HydroRegular S f) (hg : HydroRegular S g) :
    HydroRegular S (f + g) :=
  regular_of_spatial ((Expansion.spatial_fluid hf).add (Expansion.spatial_fluid hg))

/-- Scalar multiplication preserves uniform hydrodynamic regularity. -/
theorem regular_scale (hf : HydroRegular S f) (c : ℝ) : HydroRegular S (c • f) :=
  regular_of_spatial ((Expansion.spatial_fluid hf).scale (c := fun _ => c)
    (abs_nonneg c) (fun _ => le_rfl))

/-- Products with multipliers preserve spatial square integrability. -/
theorem regular_mul (hf : HydroRegular S f) (hg : Bounded S g) :
    HydroRegular S (f * g) :=
  regular_of_spatial ((Expansion.spatial_fluid hf).mul_multiplier hg)

/-- Spatial jets of a regular hydrodynamic field are regular. -/
theorem regular_word (hf : HydroRegular S f) (l : List Idx) : HydroRegular S (jet l f) :=
  regular_of_spatial ((Expansion.spatial_fluid hf).jet l)

/-- Finite summation preserves all the spatial estimates. -/
theorem regular_sum {F : Idx → Scalar} (hf : ∀ i, HydroRegular S (F i)) :
    HydroRegular S (∑ i, F i) := by
  rw [Fin.sum_univ_three]
  exact regular_add (regular_add (hf 0) (hf 1)) (hf 2)

/-- Commutation with a derivative word for spatially smooth functions. -/
theorem coord_word {f : Vel → ℝ} (h : ContDiff ℝ ∞ f) (i : Idx) (l : List Idx) :
    xDeriv l (D i f) = D i (xDeriv l f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change D j (xDeriv l (D i f)) = D i (D j (xDeriv l f))
    rw [ih,Pressure.D_comm (smooth_xDeriv h l)]

/-- Distribute a derivative word over a finite sum. -/
theorem sum_word {F : Idx → Vel → ℝ} (h : ∀ i, ContDiff ℝ ∞ (F i)) (l : List Idx) :
    xDeriv l (∑ i, F i) = ∑ i, xDeriv l (F i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change D j (xDeriv l _) = _
    rw [ih,Pressure.D_sum (fun i => (smooth_xDeriv (h i) l).differentiable (by simp))]
    rfl

end BoltzmannBlowup.Fluid.Thermal.Advection
