module

public import BoltzmannBlowup.Fluid.HeatExpansion.Equation

/-!
# Taylor coefficients of the local Maxwellian

For the preparation in §2 (`sec:regular`, `eq:approx`) the local
Maxwellian curve has density 1 − z Θ, mean z U and temperature 1 + z Θ.
We differentiate its logarithmic ratio to equilibrium near the origin.
`Point.zeroth_formula` and `Point.first_formula` identify the two
polynomials in the comparison profile with the printed coefficients.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- The curve of local Maxwellians at a fixed spatial point and microscopic velocity. -/
def curve (u : Vel) (θ : ℝ) (v : Vel) (z : ℝ) :=
  maxwell (1 - z * θ) (z • u) (1 + z * θ) v

private def rate (u : Vel) (θ : ℝ) (v : Vel) := ⟪v,u⟫ + ‖v‖ ^ 2 * θ / 2

private def logRatio (u : Vel) (θ : ℝ) (v : Vel) (z : ℝ) :=
  Real.log (1 - z * θ) + (-(3:ℝ)/2) * Real.log (1 + z * θ) +
    (rate u θ v * z - ‖u‖ ^ 2 / 2 * z ^ 2) / (1 + z * θ)

private def logSlope (u : Vel) (θ : ℝ) (v : Vel) (z : ℝ) :=
  (-θ) / (1 - z * θ) + (-(3:ℝ)/2) * (θ / (1 + z * θ)) +
    (rate u θ v - ‖u‖ ^ 2 * z - ‖u‖ ^ 2 * θ / 2 * z ^ 2) / (1 + z * θ) ^ 2

variable (u v : Vel) (θ : ℝ)

private theorem scaled_speed {z : ℝ} (ht : 0 < 1 + z * θ) :
    -(‖v‖ ^ 2) / 2 + (rate u θ v * z - ‖u‖ ^ 2 / 2 * z ^ 2) / (1 + z * θ) =
      -(‖(Real.sqrt (1 + z * θ))⁻¹ • (v - z • u)‖ ^ 2) / 2 := by
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt ht.le,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,rate]
  linear_combination (‖v‖ ^ 2 / 2) * mul_inv_cancel₀ ht.ne'

private theorem curve_eq :
    curve u θ v =ᶠ[𝓝 0] fun z => M v * Real.exp (logRatio u θ v z) := by
  have hn : ∀ᶠ z in 𝓝 (0:ℝ), 0 < 1 - z * θ :=
    (show Continuous (fun z => 1 - z * θ) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  have ht : ∀ᶠ z in 𝓝 (0:ℝ), 0 < 1 + z * θ :=
    (show Continuous (fun z => 1 + z * θ) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hn,ht] with z hz ht'
  unfold curve maxwell M logRatio
  rw [Real.rpow_def_of_pos ht',Real.exp_add,Real.exp_add,Real.exp_log hz,
    mul_comm (Real.log (1 + z * θ)),← scaled_speed u v θ ht',Real.exp_add]
  ring

private theorem logRatio_deriv (z : ℝ) (hn : 1 - z * θ ≠ 0) (ht : 1 + z * θ ≠ 0) :
    HasDerivAt (logRatio u θ v) (logSlope u θ v z) z := by
  have hz := hasDerivAt_id' z
  have hn' := (hz.mul_const θ).const_sub 1
  have ht' := (hz.mul_const θ).const_add 1
  have hp := (hz.const_mul (rate u θ v)).fun_sub ((hz.fun_pow 2).const_mul (‖u‖ ^ 2 / 2))
  refine (((hn'.log hn).fun_add ((ht'.log ht).const_mul (-(3:ℝ)/2))).fun_add
    (hp.fun_div ht' ht)).congr_deriv ?_
  unfold logSlope
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
  congr 2
  ring

private theorem logSlope_zero : logSlope u θ v 0 = lead u θ v := by
  simp only [logSlope,rate,lead,C]
  ring

private theorem logSlope_deriv :
    HasDerivAt (logSlope u θ v)
      (θ ^ 2 / 2 - ‖u‖ ^ 2 - 2 * θ * ⟪v,u⟫ - ‖v‖ ^ 2 * θ ^ 2) 0 := by
  have hz := hasDerivAt_id' (0:ℝ)
  have hn := (hz.mul_const θ).const_sub 1
  have ht := (hz.mul_const θ).const_add 1
  have hp := ((hz.const_mul (‖u‖ ^ 2)).const_sub (rate u θ v)).fun_sub
    ((hz.fun_pow 2).const_mul (‖u‖ ^ 2 * θ / 2))
  have h₁ := (hasDerivAt_const (0:ℝ) (-θ)).fun_div hn (by simp)
  have h₂ := (hasDerivAt_const (0:ℝ) θ).fun_div ht (by simp)
  refine ((h₁.fun_add (h₂.const_mul (-(3:ℝ)/2))).fun_add
    (hp.fun_div (ht.fun_pow 2) (by simp))).congr_deriv ?_
  unfold rate
  norm_num
  ring

/-- The slope at equilibrium is the Gaussian times the collision invariant. -/
theorem curve_deriv : HasDerivAt (curve u θ v) (M v * lead u θ v) 0 := by
  refine ((logRatio_deriv u v θ 0 (by simp) (by simp)).exp.const_mul
    (M v)).congr_of_eventuallyEq (curve_eq u v θ) |>.congr_deriv ?_
  rw [logSlope_zero]
  simp [logRatio]

/-- Twice the quadratic Taylor coefficient of the Maxwellian curve. -/
theorem curve_second :
    HasDerivAt (deriv (curve u θ v))
      (M v * (lead u θ v ^ 2 + θ ^ 2 / 2 - ‖u‖ ^ 2 -
        2 * θ * ⟪v,u⟫ - ‖v‖ ^ 2 * θ ^ 2)) 0 := by
  have hd : deriv (curve u θ v) =ᶠ[𝓝 0] fun z => curve u θ v z * logSlope u θ v z := by
    have hn : ∀ᶠ z in 𝓝 (0:ℝ), 0 < 1 - z * θ :=
      (show Continuous (fun z => 1 - z * θ) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have ht : ∀ᶠ z in 𝓝 (0:ℝ), 0 < 1 + z * θ :=
      (show Continuous (fun z => 1 + z * θ) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simp))
    filter_upwards [hn,ht,(curve_eq u v θ).eventuallyEq_nhds] with z hz ht' he
    rw [(((logRatio_deriv u v θ z hz.ne' ht'.ne').exp.const_mul
      (M v)).congr_of_eventuallyEq he).deriv,he.eq_of_nhds,mul_assoc]
  have he : curve u θ v 0 = M v := by
    rw [(curve_eq u v θ).eq_of_nhds]
    simp [logRatio]
  refine (((curve_deriv u v θ).fun_mul (logSlope_deriv u v θ)).congr_of_eventuallyEq
    hd).congr_deriv ?_
  rw [logSlope_zero,he]
  ring

namespace Point

/-- Exact expression for the leading coefficient as the first Maxwellian derivative. -/
theorem zeroth_formula (P : Point) (v : Vel) :
    weighted P.jet.zeroth v = deriv (curve P.jet.u P.jet.theta v) 0 / sqrtM v := by
  rw [(curve_deriv _ _ _).deriv,weighted,Jet.zeroth,← sqrtM_sq]
  have h := sqrtM_pos v
  field_simp

/-- Exact expression for the first correction, including pressure, thermal diffusion
and the trace-free stress. -/
theorem first_formula {P : Point} (h : P.Compatible) (v : Vel) :
    weighted P.first v =
      deriv (deriv (curve P.jet.u P.jet.theta v)) 0 / (2 * sqrtM v) +
        sqrtM v * (P.jet.p + P.jet.theta ^ 2 + 3 * form P.jet.dTheta v -
          2 * dual₂ stress P.jet.du v - 3 * C v * form P.jet.dTheta v) := by
  rw [(curve_second _ _ _).deriv,weighted,← sqrtM_sq,stress_contract,h.velocity.div]
  unfold first Jet.first Jet.zeroth Jet.core offset
  have hp := sqrtM_pos v
  field_simp
  ring

end Point

end BoltzmannBlowup.Fluid.Thermal.Profile
