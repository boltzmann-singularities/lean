module

public import BoltzmannBlowup.Fluid.HeatExpansion.Equation
public import BoltzmannBlowup.Fluid.Expansion.Path

/-!
# Differentiation of the heat-dependent approximation

Along the free characteristics in §2 (`sec:regular`, `eq:approx`),
the temperature and its gradient each have both a time derivative
and a spatial transport term. We keep the two derivatives separate
until the final comparison equation `along_flight`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion BoltzmannBlowup.Fluid.Regular

variable {S t ε : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

private theorem derivative_scaled (h : Heat S U θ) (l : List Idx) (a ε : ℝ)
    (y v : Vel) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => a * xDeriv l (θ s) (freeX ε s y v))
      (a * xDeriv l (hydroTime S θ t) (freeX ε t y v) +
        ε⁻¹ * form (fun i => a * xDeriv (i :: l) (θ t) (freeX ε t y v)) v)
      (Icc 0 S) t := by
  refine ((hydro_flight_derivative h.toHydroComponent l ε y v ht).const_mul a).congr_deriv ?_
  simp only [form,mul_add,Finset.mul_sum,mul_left_comm]

private theorem derivative_gradient (h : Heat S U θ) (p : ℝ → Vel → ℝ)
    (a ε : ℝ) (y v : Vel) (ht : t ∈ Icc 0 S) :
    let P := fun s => value S U p θ a s (freeX ε s y v)
    HasDerivWithinAt (fun s => form (P s).jet.dTheta v)
      (form (P t).gradDot v + ε⁻¹ * quad (P t).jet.ddTheta v) (Icc 0 S) t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (derivative_scaled h [i] a ε y v ht).const_mul (v i)
  refine hd.congr_deriv ?_
  simp only [value,sample,quad,form,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib,mul_left_comm]

/-- The two polynomial coefficients differentiated separately. Setting ε equal
to zero eliminates the spatial contribution because division by zero is total. -/
theorem derivative_coefficients (hu : HydroSolution S U p) (h : Heat S U θ)
    (a ε : ℝ) (y v : Vel) (ht : t ∈ Icc 0 S) :
    let P := fun s => value S U p θ a s (freeX ε s y v)
    HasDerivWithinAt (fun s => (P s).jet.zeroth v)
      ((P t).timeZero v + ε⁻¹ * (P t).jet.transportZero v) (Icc 0 S) t ∧
    HasDerivWithinAt (fun s => (P s).first v)
      ((P t).timeFirst v + ε⁻¹ * (P t).transportFirst v) (Icc 0 S) t := by
  let P (s) := value S U p θ a s (freeX ε s y v)
  have h₀ := sample_path hu (h.smooth t ht) a ε y v ht
  have hθ : HasDerivWithinAt (fun s => (P s).jet.theta)
      ((P t).dot + ε⁻¹ * form (P t).jet.dTheta v) (Icc 0 S) t :=
    derivative_scaled h [] a ε y v ht
  have hZ : HasDerivWithinAt (fun s => (P s).jet.zeroth v)
      ((P t).timeZero v + ε⁻¹ * (P t).jet.transportZero v) (Icc 0 S) t := by
    refine (h₀.velocity.fun_add (hθ.const_mul (C v))).congr_deriv ?_
    unfold Point.timeZero Jet.transportZero
    simp only [P,value]
    ring
  have hF : HasDerivWithinAt (fun s => (P s).first v)
      ((P t).timeFirst v + ε⁻¹ * (P t).transportFirst v) (Icc 0 S) t := by
    have hD := (((h₀.p.fun_sub h₀.speed).fun_sub
      (h₀.velocity_gradient.const_mul 2)).fun_sub (hθ.fun_mul h₀.velocity)).fun_add
      ((derivative_gradient h p a ε y v ht).const_mul (3 * (1 - C v)))
    refine ((((hZ.fun_pow 2).div_const 2).fun_add hD).fun_add
      ((hθ.fun_pow 2).mul_const (offset v))).congr_deriv ?_
    unfold Point.timeFirst Point.timeZero Point.transportFirst Jet.timeFirst Jet.transportFirst
    simp only [P,value,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  exact ⟨hZ,hF⟩

/-- Directional derivative of the two-term profile, including both time endpoints. -/
theorem derivative_profile (hu : HydroSolution S U p) (h : Heat S U θ)
    (a ε : ℝ) (y v : Vel) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => approximation ε S U p θ a s (freeX ε s y v) v)
      ((value S U p θ a t (freeX ε t y v)).derivative ε v) (Icc 0 S) t := by
  obtain ⟨hZ,hF⟩ := derivative_coefficients hu h a ε y v ht
  exact (hZ.fun_add (hF.const_mul ε)).const_mul (sqrtM v)

/-- The characteristic form of the equation with a residual of size ε. -/
theorem along_flight (hu : HydroSolution S U p) (h : Heat S U θ) (hε : 0 < ε) (a : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 S) (y v : Vel) :
    let A := approximation ε S U p θ a
    let x := freeX ε t y v
    let P := value S U p θ a t x
    HasDerivWithinAt (fun s => A s (freeX ε s y v) v)
      (ε⁻¹ * Γ (A t x) (A t x) v + 2 * ε⁻¹ ^ 2 * Γ sqrtM (A t x) v +
        Γ sqrtM P.source₁ v + Γ P.source₂ (P.source₃ ε) v + P.remainder ε v) (Icc 0 S) t :=
  (derivative_profile hu h a ε y v ht).congr_deriv
    ((compatible hu h a ht _).equation hε v)

end BoltzmannBlowup.Fluid.Thermal.Profile
