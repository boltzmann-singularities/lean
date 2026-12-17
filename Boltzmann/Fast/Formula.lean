module

public import Boltzmann.Conventions
public import Boltzmann.Fast.Hermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact time derivatives of the free profile

This proves `eq:fast` (2.3) in §2 with the datum `eq:data` (1.2). In `iteratedDeriv_free`
the speed is the norm of the velocity, which lets the identity extend to
zero velocity. `iteratedDeriv_free_ray` uses polar coordinates as printed.
`iteratedDeriv_truncated` proves the counterpart in the corollary of §6.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open scoped RealInnerProductSpace

/-- Argument of the Hermite factor in `eq:fast` written without a separate direction. -/
def argument (p t : ℝ) (x z : Vel) : ℝ :=
  2 * (1 - t) * ‖z‖ + tilt p * ‖z‖ / bracket z + 2 * (⟪x, z⟫ / ‖z‖)

/-- The same argument expressed in terms of the transported coordinate. -/
theorem argument_eq (p t : ℝ) (x z : Vel) :
    argument p t x z = 2 * (⟪Y t x z, z⟫ / ‖z‖) + tilt p * ‖z‖ / bracket z := by
  by_cases hz : z = 0
  · simp [argument, hz]
  have hn := norm_ne_zero_iff.mpr hz
  rw [argument, Y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    add_div, sq, ← mul_assoc (1 - t), mul_div_cancel_right₀ _ hn]
  ring

/-- Scaling by the speed removes the normalisation of the direction. -/
theorem norm_mul_argument (p t : ℝ) (x z : Vel) :
    ‖z‖ * argument p t x z = 2 * ⟪Y t x z, z⟫ + tilt p * ‖z‖ ^ 2 / bracket z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [argument_eq, mul_add, mul_left_comm ‖z‖, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  ring

/-- The polar form of the parameter at positive radius. -/
theorem argument_ray (p u : ℝ) (x η : Vel) {R : ℝ} (hR : 0 < R) (hη : ‖η‖ = 1) :
    argument p (1 - u) x (R • η) =
      2 * (u * R) + tilt p * R / Real.sqrt (1 + R ^ 2) + 2 * ⟪x, η⟫ := by
  rw [argument, bracket, norm_smul, Real.norm_of_nonneg hR.le, hη, mul_one,
    real_inner_smul_right, mul_div_cancel_left₀ _ hR.ne']
  ring

/-- The argument is affine in time. -/
theorem hasDerivAt_argument (p t : ℝ) (x z : Vel) :
    HasDerivAt (fun a => argument p a x z) (-2 * ‖z‖) t := by
  refine ((((((hasDerivAt_id' t).const_sub 1).const_mul 2).mul_const ‖z‖).add_const
    (tilt p * ‖z‖ / bracket z)).add_const (2 * (⟪x, z⟫ / ‖z‖))).congr_deriv ?_
  ring

/-- First derivative of the actual vector-valued input of the Gaussian. -/
theorem hasDerivAt_Y (t : ℝ) (x z : Vel) :
    HasDerivAt (fun a => Y a x z) (-z) t := by
  refine ((((hasDerivAt_id' t).const_sub 1).smul_const z).const_add x).congr_deriv ?_
  simp

/-- The logarithmic derivative identity for the free profile, also valid at amplitude zero. -/
theorem hasDerivAt_free (p ε t : ℝ) (x z : Vel) :
    HasDerivAt (fun a => free p ε a x z) (‖z‖ * argument p t x z * free p ε t x z) t := by
  have hy := hasDerivAt_Y t x z
  have hi := ((hasDerivAt_const t z).inner ℝ hy).const_mul (tilt p)
  refine ((hy.norm_sq.neg.sub (hi.div_const (bracket z))).exp.const_mul
    (ε * bracket z ^ (-p))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply, inner_neg_right, inner_zero_left, add_zero,
    real_inner_self_eq_norm_sq, norm_mul_argument, free]
  ring

/-- The product of a Hermite factor and the profile generates the next time derivative. -/
theorem hasDerivAt_hermite_mul_free (j : ℕ) (p ε t : ℝ) (x z : Vel) :
    HasDerivAt (fun a => ‖z‖ ^ j * hermite j (argument p a x z) * free p ε a x z)
      (‖z‖ ^ (j + 1) * hermite (j + 1) (argument p t x z) * free p ε t x z) t := by
  have h := (hasDerivAt_hermite j (argument p t x z)).comp t (hasDerivAt_argument p t x z)
  refine ((h.const_mul (‖z‖ ^ j)).mul (hasDerivAt_free p ε t x z)).congr_deriv ?_
  rw [hermite_succ, pow_succ, Function.comp_apply]
  ring

/-- The exact identity `eq:fast` holds for every order, time and velocity. -/
theorem iteratedDeriv_free (j : ℕ) (p ε t : ℝ) (x z : Vel) :
    iteratedDeriv j (fun a => free p ε a x z) t =
      ‖z‖ ^ j * hermite j (argument p t x z) * free p ε t x z := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_hermite_mul_free j p ε t x z).deriv

/-- Equation `eq:fast` with z = Rη, |η| = 1, at the time 1 − u. -/
theorem iteratedDeriv_free_ray (j : ℕ) (p ε u : ℝ) (x η : Vel)
    {R : ℝ} (hR : 0 < R) (hη : ‖η‖ = 1) :
    iteratedDeriv j (fun t => free p ε t x (R • η)) (1 - u) =
      R ^ j * hermite j (2 * (u * R) + tilt p * R / Real.sqrt (1 + R ^ 2) + 2 * ⟪x, η⟫) *
        free p ε (1 - u) x (R • η) := by
  rw [iteratedDeriv_free, argument_ray _ _ _ _ hR hη, norm_smul,
    Real.norm_of_nonneg hR.le, hη, mul_one]

/-- A Gaussian truncation multiplies all time derivatives by the same factor. -/
theorem iteratedDeriv_truncated_eq (j : ℕ) (p ε R t : ℝ) (x z : Vel) :
    iteratedDeriv j (fun a => truncated p ε R a x z) t =
      Real.exp (-(bracket z ^ 2) / R ^ 2) * iteratedDeriv j (fun a => free p ε a x z) t := by
  exact iteratedDeriv_const_mul_field _ _

/-- Equation `eq:fast` for the free profiles of the Schwartz approximations in §6. -/
theorem iteratedDeriv_truncated (j : ℕ) (p ε R t : ℝ) (x z : Vel) :
    iteratedDeriv j (fun a => truncated p ε R a x z) t =
      ‖z‖ ^ j * hermite j (argument p t x z) * truncated p ε R t x z := by
  rw [iteratedDeriv_truncated_eq, iteratedDeriv_free, truncated]
  ring

end Boltzmann.Fast
