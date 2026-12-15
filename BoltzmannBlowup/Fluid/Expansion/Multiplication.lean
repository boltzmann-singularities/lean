module

public import BoltzmannBlowup.Fluid.Expansion.Spatial

/-!
# Multiplication of regular spatial coefficients

The product bounds for §2 (`sec:regular`) use the global bounds on
all spatial derivatives of the fluid fields and the temperature cutoff.
A product may contain a multiplier with no uniform spatial L² control.
Main declarations `Spatial.mul_multiplier` and `Spatial.mul`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- A constant factor commutes with coordinate derivatives of every order. -/
theorem coordinate_scale {f : Vel → ℝ} (h : ContDiff ℝ ∞ f) (l : List Idx) (c : ℝ) :
    xDeriv l (fun x => c * f x) = fun x => c * xDeriv l f x := by
  simpa using xDeriv_scale h l c 1

/-- Coordinate derivatives of a sum. -/
theorem coordinate_add {f g : Vel → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List Idx) : xDeriv l (fun x => f x + g x) = fun x => xDeriv l f x + xDeriv l g x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [xDeriv, ih]
    rw [fderiv_fun_add ((smooth_xDeriv hf l).differentiable (by simp) x)
      ((smooth_xDeriv hg l).differentiable (by simp) x), add_apply]

/-- Distribute the innermost coordinate derivative of a product. -/
theorem coordinate_product {f g : Vel → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List Idx) (i : Idx) :
    xDeriv (l ++ [i]) (fun x => f x * g x) = fun x =>
      xDeriv l (fun y => xDeriv [i] f y * g y) x +
      xDeriv l (fun y => f y * xDeriv [i] g y) x := by
  have hp : xDeriv [i] (fun x => f x * g x) =
      fun x => xDeriv [i] f x * g x + f x * xDeriv [i] g x := by
    funext x
    simp only [xDeriv]
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [xDeriv_append, hp]
  exact coordinate_add ((smooth_xDeriv hf [i]).mul hg) (hf.mul (smooth_xDeriv hg [i])) l

variable {ι : Type*} {S : ℝ} {f g : ι → Scalar}

/-- Multiplication by a uniformly bounded family with all derivatives bounded. -/
theorem Spatial.mul_multiplier (hf : Spatial S f) (hg : Multiplier S g) :
    Spatial S (fun a t x => f a t x * g a t x) := by
  refine ⟨fun a t ht => (hf.smooth a t ht).mul (hg.smooth a t ht), fun l => ?_⟩
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact (hf.bound []).mul (hg.bound [])
  | append_singleton l i ih =>
    refine ((ih (hf.jet [i]) hg).add (ih hf (hg.jet [i]))).congr ?_
    exact fun a t ht => (coordinate_product (hf.smooth a t ht) (hg.smooth a t ht) l i).symm

/-- Stability under pointwise multiplication. -/
theorem Spatial.mul (hf : Spatial S f) (hg : Spatial S g) :
    Spatial S (fun a t x => f a t x * g a t x) := hf.mul_multiplier hg.multiplier

/-- Stability under pointwise addition. -/
theorem Spatial.add (hf : Spatial S f) (hg : Spatial S g) :
    Spatial S (fun a t x => f a t x + g a t x) where
  smooth a t ht := (hf.smooth a t ht).add (hg.smooth a t ht)
  bound l := ((hf.bound l).add (hg.bound l)).congr fun a t ht =>
    (coordinate_add (hf.smooth a t ht) (hg.smooth a t ht) l).symm

/-- Bounded parameter-dependent scalars are spatial multipliers. -/
theorem multiplier_const {c : ι → ℝ} {D : ℝ} (hD : 0 ≤ D) (hc : ∀ a, |c a| ≤ D) :
    Multiplier S (fun a _ _ => c a) := by
  refine ⟨fun _ _ _ => contDiff_const, fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => continuousOn_const, D, hD, fun a _ _ _ => hc a⟩
  | append_singleton l i _ =>
    have hz (l : List Idx) : xDeriv l (fun _ => (0 : ℝ)) = fun _ => 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => simp only [xDeriv, ih, fderiv_fun_const, Pi.zero_apply, zero_apply]
    have he (a : ι) : xDeriv (l ++ [i]) (fun _ => c a) = fun _ => 0 := by
      rw [xDeriv_append]
      simpa only [xDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply] using hz l
    unfold spatialJet
    simp only [he]
    exact ⟨fun _ => continuousOn_const, 0, le_rfl, fun _ _ _ _ => le_of_eq (abs_zero)⟩

/-- Scale a family by an arbitrary uniformly bounded parameter. -/
theorem Spatial.scale {c : ι → ℝ} {D : ℝ} (hf : Spatial S f) (hD : 0 ≤ D)
    (hc : ∀ a, |c a| ≤ D) : Spatial S (fun a t x => c a * f a t x) := by
  simpa only [mul_comm _ (c _)] using hf.mul_multiplier (multiplier_const hD hc)

end BoltzmannBlowup.Fluid.Expansion
