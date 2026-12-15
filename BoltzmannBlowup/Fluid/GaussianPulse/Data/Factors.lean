module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Profile

/-!
# Velocity exponents and spatial width of a Gaussian shell

The upper and lower velocity radii supply the powers of K/r in
`eq:data`. In the pointwise estimates a single width calculation
is enough for every order of phase differentiation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- A single shell with the velocity support and transverse and axial
decay supplied by the pointwise derivative calculation. -/
structure ShellBound (ε T t : ℝ) (n : ℕ) (A : ℝ) (f : Vel → Vel → ℝ) : Prop where
  /-- Nonnegative amplitude. -/
  nonneg : 0 ≤ A
  /-- Joint spatial and velocity continuity of the slice. -/
  continuous : Continuous (Function.uncurry f)
  /-- Velocity range and the pointwise estimate on the nonzero set. -/
  bound : ∀ x v, f x v ≠ 0 →
    velocity ε n / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * velocity ε n ∧
    |f x v| ≤ A * bracket v ^ (-(3:ℝ)) *
      profile12 n (chart ε T n t x v).1 (chart ε T n t x v).2

/-- The support of the shell controls the physical velocity bracket. -/
theorem bracket_upper (hv : ‖v‖ ≤ 4 * velocity ε n) :
    bracket v ≤ (1 + 4*ε) * sc n (1 + speedPower) := by
  have h₁ := one_le_sc n (by norm_num [speedPower] : 0 ≤ 1 + speedPower)
  unfold velocity at hv
  linarith only [BoltzmannBlowup.Regular.bracket_le_norm v,hv,h₁]

/-- One comparison constant for the velocity factor in both the
pointwise estimate and the phase integrals. -/
def comparison (ε m : ℝ) := (1 + 4*ε) ^ m * (ε/2) ^ (-(3:ℝ))

/-- Positivity of the comparison factor. -/
theorem comparison_pos (hε : 0 < ε) (m : ℝ) : 0 < comparison ε m := by
  unfold comparison
  positivity

/-- The displayed shell order after weighting with m velocity powers. -/
theorem weighted_speed {m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    (h₁ : velocity ε n / 2 ≤ ‖v‖) (h₂ : ‖v‖ ≤ 4 * velocity ε n) :
    bracket v ^ m * bracket v ^ (-(3:ℝ)) ≤
      comparison ε m * sc n ((1+speedPower)*(m-3)) := by
  have hL : ε/2 * sc n (1+speedPower) ≤ bracket v := by
    rw [show ε/2 * sc n (1+speedPower) = velocity ε n / 2 by rw [velocity];ring]
    exact h₁.trans (BoltzmannBlowup.Regular.norm_le_bracket _)
  have hs := sc_pos n (1+speedPower)
  have hV := bracket_pos v
  refine (mul_le_mul (Real.rpow_le_rpow hV.le (bracket_upper h₂) hm)
    (Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num))
    (by positivity) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hs.le,Real.mul_rpow (by positivity) hs.le,
    mul_mul_mul_comm,sc_rpow,sc_rpow,sc_mul,comparison]
  congr 2
  ring

/-- The product r B V^b tends to zero uniformly on each shell. In
particular it is at most one on all sufficiently late shells. -/
theorem eventually_width (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Vel, ‖v‖ ≤ 4 * velocity ε n →
      radius n * axialScale n * bracket v ^ transportB ≤ 1 := by
  let a := -1 + β + (1+speedPower)*transportB
  have ha : a < 0 := by norm_num [a,β,speedPower,transportB]
  have ht := (tendsto_sc_zero ha).const_mul ((1+4*ε)^transportB)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn v hv
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (bracket_pos v).le
    (bracket_upper hv) transportB_pos.le) (mul_pos (radius_pos n) (axialScale_pos n)).le).trans ?_
  rw [Real.mul_rpow (by positivity) (sc_nonneg ..),radius,axialScale,mul_left_comm,
    sc_rpow,sc_mul,sc_mul]
  exact hn.le

/-- Absorb the packet profile into the narrow weight with eight
powers of decay, at a width controlled by the preceding estimate. -/
theorem shape_narrow (hw : radius n * axialScale n * bracket v ^ transportB ≤ 1)
    (x : Vel) (ε T t : ℝ) :
    profile12 n (chart ε T n t x v).1 (chart ε T n t x v).2 ≤
      bracket ((bracket v ^ transportB) • Y ε T t x v) ^ (-(8:ℝ)) := by
  let p := chart ε T n t x v
  refine (profile_le n p.1 p.2).trans ((decay_mono (by norm_num : (8:ℝ) ≤ 12) _).trans ?_)
  refine Real.rpow_le_rpow_of_nonpos (bracket_pos _) (bracket_mono ?_) (by norm_num)
  refine le_trans ?_ (isotropic_le n p.1 p.2)
  change ‖(bracket v ^ transportB) • Y ε T t x v‖ ≤
    ‖(axialScale n)⁻¹ • sc n 1 • Y ε T t x v‖
  have hB := axialScale_pos n
  have hr := radius_pos n
  rw [smul_smul,← radius_inv,norm_smul_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _),
    norm_smul_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← mul_inv,← one_div,le_div_iff₀ (by positivity)]
  linarith only [hw]

variable {f : Vel → Vel → ℝ} {m : ℝ}

/-- Absorb velocity weights before integration in the phase variables. -/
theorem ShellBound.weighted (h : ShellBound ε T t n A f) (hε : 0 < ε) (hm : 0 ≤ m)
    (x v : Vel) : phaseWeight m f (x,v) ≤
      A * comparison ε m * sc n ((1+speedPower)*(m-3)) *
      profile12 n (chart ε T n t x v).1 (chart ε T n t x v).2 := by
  have hp := comparison_pos hε m
  have ha := h.nonneg
  have hw := sc_pos n ((1+speedPower)*(m-3))
  have hV := bracket_pos v
  have hz : 0 ≤ profile12 n (chart ε T n t x v).1 (chart ε T n t x v).2 := by
    unfold profile12
    positivity
  by_cases hf : f x v = 0
  · simp only [phaseWeight,hf,abs_zero,mul_zero]
    positivity
  obtain ⟨hl,hu,hf'⟩ := h.bound x v hf
  refine (mul_le_mul_of_nonneg_left hf' (Real.rpow_nonneg hV.le m)).trans ?_
  rw [← mul_assoc,mul_left_comm (bracket v ^ m),mul_assoc A (comparison ε m)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weighted_speed hε hm hl hu) ha) hz

/-- Recover the eight narrow spatial powers on the whole shell. -/
theorem ShellBound.pointwise (h : ShellBound ε T t n A f) (hε : 0 < ε) (hm : 0 ≤ m)
    (hw : ∀ v : Vel, ‖v‖ ≤ 4 * velocity ε n → radius n * axialScale n * bracket v ^ transportB ≤ 1)
    (x v : Vel) :
    |f x v| ≤ A * comparison ε m * sc n ((1+speedPower)*(m-3)) *
      narrow ε T m t x v := by
  have hp := comparison_pos hε m
  have ha := h.nonneg
  have hs := sc_pos n ((1+speedPower)*(m-3))
  have hV := bracket_pos v
  by_cases hf : f x v = 0
  · rw [hf,abs_zero]
    exact mul_nonneg (by positivity) (narrow_pos ..).le
  have h₁ := h.weighted hε hm x v
  have h₂ := shape_narrow (hw v (h.bound x v hf).2.1) x ε T t
  rw [narrow,Real.rpow_neg hV.le,mul_left_comm _ ((bracket v ^ m)⁻¹),le_inv_mul_iff₀
    (Real.rpow_pos_of_pos hV _)]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

end Data

end BoltzmannBlowup.Fluid.GaussianPulse
