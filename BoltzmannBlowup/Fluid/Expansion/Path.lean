module

public import BoltzmannBlowup.Fluid.Expansion.Sample

/-!
# Transport derivative of the expansion

For §2 (`sec:regular`, `eq:approx`) we differentiate the leading and
first coefficients separately along a characteristic. The abstract
`Jet.Path` records the five component derivative identities. Its
consequence `Jet.Path.profile` computes the derivative of the
approximate fluctuation, including the time endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

namespace Jet

/-- The derivatives of a fluid jet along one characteristic. -/
structure Path (J : ℝ → Jet) (I : Set ℝ) (t ε : ℝ) (v : Vel) : Prop where
  /-- Velocity component. -/
  u : ∀ i, HasDerivWithinAt (fun s => (J s).u i)
    ((J t).uTime i + ε⁻¹ * form ((J t).du i) v) I t
  /-- Fluid pressure. -/
  p : HasDerivWithinAt (fun s => (J s).p)
    ((J t).pTime + ε⁻¹ * form (J t).dp v) I t
  /-- Static temperature sampled along the flight. -/
  theta : HasDerivWithinAt (fun s => (J s).theta) (ε⁻¹ * form (J t).dTheta v) I t
  /-- Velocity gradient. -/
  du : ∀ i j, HasDerivWithinAt (fun s => (J s).du i j)
    ((J t).duTime i j + ε⁻¹ * form ((J t).ddu i j) v) I t
  /-- Temperature gradient. -/
  dTheta : ∀ i, HasDerivWithinAt (fun s => (J s).dTheta i)
    (ε⁻¹ * form ((J t).ddTheta i) v) I t

namespace Path

variable {J : ℝ → Jet} {I : Set ℝ} {t ε : ℝ} {v : Vel}

/-- Projected velocity. -/
theorem velocity (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => ⟪v, (J s).u⟫)
      ((J t).timeZero v + ε⁻¹ * quad (J t).du v) I t := by
  simp_rw [← form_eq_inner]
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (h.u i).const_mul (v i)
  refine hd.congr_deriv ?_
  simp only [timeZero, form, quad, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_left_comm]

/-- Half the squared speed. -/
theorem speed (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => ‖(J s).u‖ ^ 2 / 2)
      ((∑ i, (J t).u i * (J t).uTime i) + ε⁻¹ * (J t).speedFlux v) I t := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (h.u i).fun_pow 2
  refine (hd.div_const 2).congr_deriv ?_
  simp only [speedFlux, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Transport term in the leading polynomial. -/
theorem velocity_gradient (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => quad (J s).du v)
      (quad (J t).duTime v + ε⁻¹ * triple (J t).ddu v) I t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      (h.du i j).const_mul (v j)).const_mul (v i)
  refine hd.congr_deriv ?_
  simp only [triple, quad, form, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_left_comm]

/-- Velocity projection of the thermal gradient. -/
theorem thermal_gradient (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => form (J s).dTheta v)
      (ε⁻¹ * quad (J t).ddTheta v) I t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (h.dTheta i).const_mul (v i)
  refine hd.congr_deriv ?_
  rw [quad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Derivative of the leading velocity and thermal mode. -/
theorem leading (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => (J s).zeroth v)
      ((J t).timeZero v + ε⁻¹ * (J t).transportZero v) I t := by
  refine (h.velocity.fun_add (h.theta.const_mul (C v))).congr_deriv ?_
  unfold transportZero
  ring

/-- Derivative of the complete first correction. -/
theorem correction (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => (J s).first v)
      ((J t).timeFirst v + ε⁻¹ * (J t).transportFirst v) I t := by
  have hd := (((h.p.fun_sub h.speed).fun_sub (h.velocity_gradient.const_mul 2)).fun_sub
    (h.theta.fun_mul h.velocity)).fun_add
      (h.thermal_gradient.const_mul (3 * (1 - C v)))
  refine ((((h.leading.fun_pow 2).div_const 2).fun_add hd)).congr_deriv ?_
  simp only [timeFirst, transportFirst, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The free derivative of the two-term approximation. -/
theorem profile (h : Path J I t ε v) :
    HasDerivWithinAt (fun s => (J s).profile ε v) ((J t).derivative ε v) I t :=
  (h.leading.fun_add (h.correction.const_mul ε)).const_mul (sqrtM v)

end Path

end Jet

open BoltzmannBlowup.Fluid.Regular

private theorem scaled_cutoff_derivative {ψ : Vel → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (l : List Idx) (a ε : ℝ) (y v : Vel) (t : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (fun s => a * xDeriv l ψ (freeX ε s y v))
      (ε⁻¹ * form (fun i => a * xDeriv (i :: l) ψ (freeX ε t y v)) v) I t := by
  refine ((static_flight_derivative hψ l ε y v t).const_mul a).hasDerivWithinAt.congr_deriv ?_
  simp only [form, Finset.mul_sum, mul_left_comm]

/-- Sampling the regular fluid solution gives a jet path with the required
derivative identities. -/
theorem sample_path {S : ℝ} {U : Field} {p : ℝ → Vel → ℝ} {ψ : Vel → ℝ}
    (h : HydroSolution S U p) (hψ : ContDiff ℝ ∞ ψ)
    (a ε : ℝ) (y v : Vel) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Jet.Path (fun s => sample S U p ψ a s (freeX ε s y v)) (Icc 0 S) t ε v where
  u i := hydro_flight_derivative (h.velocity i) [] ε y v ht
  p := hydro_flight_derivative h.pressure [] ε y v ht
  theta := scaled_cutoff_derivative hψ [] a ε y v t _
  du i j := hydro_flight_derivative (h.velocity i) [j] ε y v ht
  dTheta i := scaled_cutoff_derivative hψ [i] a ε y v t _

/-- The expansion solves the approximate equation in exactly the
characteristic form used for comparison with a kinetic solution. -/
theorem expansion_equation {S ε : ℝ} {U : Field} {p : ℝ → Vel → ℝ} {ψ : Vel → ℝ}
    (h : HydroSolution S U p) (hψ : ContDiff ℝ ∞ ψ) (hε : 0 < ε) (a : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 S) (y v : Vel) :
    let A := expansion ε S U p ψ a
    let x := freeX ε t y v
    let J := sample S U p ψ a t x
    HasDerivWithinAt (fun s => A s (freeX ε s y v) v)
      (ε⁻¹ * Γ (A t x) (A t x) v + 2 * ε⁻¹ ^ 2 * Γ sqrtM (A t x) v +
        Γ sqrtM J.source₁ v + Γ J.source₂ (J.source₃ ε) v + J.remainder ε v) (Icc 0 S) t :=
  (sample_path h hψ a ε y v ht).profile.congr_deriv
    ((sample_compatible h ψ a ht _).equation hε v)

end BoltzmannBlowup.Fluid.Expansion
