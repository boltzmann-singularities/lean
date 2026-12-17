module

public import Boltzmann.Fast.Differentiate

/-!
# Signed contribution with all derivatives on the fast particle

For the principal term of `eq:blow` (1.4) in §2, `Principal.reference_lower`
multiplies the two signs and uses the quantitative estimates on the annulus.
`Principal.error_le` retains the extra amplitude of `eq:approx` (1.3).
`Principal.integral_lower` integrates a pointwise lower bound over all
velocity space, using local integrability to control the bounded region.

See `Fast.Principal.pointwise_lower` and `Fast.Principal.integral_lower`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set

/-- Coefficient of the signed lower estimate before radial integration. -/
def principalCoeff (p γ s : ℝ) (N : Bool) (c : ℝ) : ℝ :=
  refCoeff p * c * (dyadicCoeff (d γ s) (nu N s))⁻¹

/-- Positive contribution of the two signs. -/
theorem principalCoeff_pos (p γ s : ℝ) (N : Bool) {c : ℝ} (hc : 0 < c) :
    0 < principalCoeff p γ s N c :=
  mul_pos (mul_pos (refCoeff_pos _) hc) (inv_pos.mpr (dyadicCoeff_pos _ _))

/-- Additional estimates at one time and one observation point, for the
lower bound on the principal collision term. -/
structure Principal (p γ s : ℝ) (N : Bool) (μ : Measure ℝ) (D ε c R u : ℝ)
    (f g : Gas) (x v : Vel) : Prop where
  /-- The estimates on all the differentiated terms. -/
  bounds : Bounds p γ s N μ D ε f x v
  /-- Positive angular lower coefficient. -/
  coeff : 0 < c
  /-- Lower radius for comparing the speeds. -/
  radius : 4 ≤ R
  /-- Lower radius for the fast sign. -/
  start : tilt p ^ 2 ≤ R
  /-- Position is in the fast sign neighbourhood. -/
  position : ‖x‖ ≤ 1 / tilt p
  /-- Positive separation from the focusing time. -/
  time : u ∈ Ioo (0 : ℝ) 1
  /-- The prescribed free profile, possibly truncated at speed 1/u. -/
  reference : Reference p ε u g
  /-- The nonlinear error in the top derivative. -/
  error : ∀ z : Vel,
    |timeD (k p γ s) f (1 - u) x z - timeD (k p γ s) g (1 - u) x z| ≤
      D * ε ^ 2 * fastBound p (k p γ s) (1 - u) x z
  /-- The angular sign after the perturbation argument. -/
  sign : ∀ z : Vel, R < ‖z‖ →
    c * ε * slowWeight s N ‖z - v‖ ≤ -slow γ μ (f (1 - u) x) v ‖z - v‖ (z - v)

variable {p γ s u ε D R c : ℝ} {N : Bool} {x v z : Vel} {μ : Measure ℝ} {f g : Gas}

/-- The product of the two radial powers gives exactly the radial weight
before the Jacobian factor R². -/
theorem principal_power (p γ s : ℝ) (N : Bool) {r : ℝ} (hr : 0 < r) :
    r ^ ((k p γ s : ℝ) - p) * (r ^ d γ s * Real.log r ^ nu N s) =
      radialWeight (alpha p γ s - 2) (nu N s) r := by
  rw [← mul_assoc, ← Real.rpow_add hr, radialWeight, alpha]
  ring_nf

namespace Principal
variable (P : Principal p γ s N μ D ε c R u f g x v)
include P

/-- Lower bound in the presence of truncation, and without it, for all
velocities on the tail. The indicator records the upper condition |z| ≤ 1/u. -/
theorem reference_lower (hz : R < ‖z‖) :
    principalCoeff p γ s N c * ε ^ 2 * lowerRing p γ s N R u z ≤
      -integrand γ μ (timeD (k p γ s) g (1 - u) x) (f (1 - u) x) v z := by
  have hp := P.bounds.params
  have hε := P.bounds.amplitude
  have hc := P.coeff
  have hz' := P.radius.trans hz.le
  have hz0 : 0 < ‖z‖ := by linarith
  have hs := P.sign z hz
  have hG := P.reference.pos (k_le_ceil hp) hε P.time.1 P.position (P.start.trans hz.le)
  have hr := Real.rpow_nonneg (norm_nonneg (z - v)) γ
  have hB := slowWeight_pos s N (norm_nonneg (z - v))
  have hlog := Real.log_nonneg (by linarith : 1 ≤ ‖z‖)
  have hdy := dyadicCoeff_pos (d γ s) (nu N s)
  have hF := refCoeff_pos p
  unfold integrand lowerRing
  rw [← mul_neg]
  by_cases h : z ∈ annulus R u
  · rw [indicator_of_mem h, ← principal_power p γ s N hz0]
    have hlow := P.reference.lower (k_le_ceil hp) (by linarith [hp.p_gt]) hε P.time.1
      P.position (P.start.trans hz.le) (show ‖z‖ ≤ 1 / u from h.2)
    have hk := (kernel_comparison γ hp.s_nonneg hp.s_lt N P.bounds.velocity hz').1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg hr hG.le))
    refine le_trans ?_ (le_of_eq (show _ =
      ‖z - v‖ ^ γ * timeD (k p γ s) g (1 - u) x z * (c * ε * slowWeight s N ‖z - v‖)
      from (show c * ε * (timeD (k p γ s) g (1 - u) x z *
        (‖z - v‖ ^ γ * slowWeight s N ‖z - v‖)) = _ by ring)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul hlow hk (by positivity) hG.le) (by positivity))
    unfold principalCoeff
    exact le_of_eq (by ring)
  · rw [indicator_of_notMem h, mul_zero]
    exact mul_nonneg (mul_nonneg hr hG.le) (le_trans (by positivity) hs)

/-- Replacing the fast factor only by its free counterpart costs an additional
factor of ε, with the very same damped majorant. -/
theorem error_le (z : Vel) :
    |part γ μ f x v 0 (k p γ s) (1 - u) z -
      integrand γ μ (timeD (k p γ s) g (1 - u) x) (f (1 - u) x) v z| ≤
      D ^ 2 * ε ^ 3 * combine p γ s N R v (damped p γ s N u) z := by
  have hε := P.bounds.amplitude
  have hD := P.bounds.coeff
  have hγ := Real.rpow_nonneg (norm_nonneg (z - v)) γ
  have hB := slowBound_pos p s N 0 (norm_nonneg (z - v))
  have hz := P.bounds.angular 0 (Nat.zero_le _) (1 - u) (inside_before P.time) z
  rw [timeD_zero] at hz
  rw [part, timeD_zero, integrand, integrand, ← sub_mul, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg hγ, mul_right_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hz hγ) (P.error z)
    (abs_nonneg _) (by positivity)).trans ?_
  have h := joint_le_damped P.bounds.params
    (show 0 + k p γ s ≤ k p γ s by simp) P.bounds.position P.bounds.velocity P.radius
    P.time.1 le_rfl z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  unfold joint
  exact le_of_eq (by ring)

/-- The lower bound valid on all of velocity space. The first error controls
bounded velocities. The second is the perturbation on the tail. -/
theorem pointwise_lower (z : Vel) :
    principalCoeff p γ s N c * ε ^ 2 * lowerRing p γ s N R u z ≤
      -part γ μ f x v 0 (k p γ s) (1 - u) z +
      D ^ 2 * ε ^ 2 * localPart p γ s N R v z +
      D ^ 2 * ε ^ 3 * combine p γ s N R v (damped p γ s N u) z := by
  have he := P.error_le z
  have hR : 0 ≤ R := by linarith [P.radius]
  rcases lt_or_ge R ‖z‖ with hz | hz
  · have hn := mul_nonneg (sq_nonneg D) (sq_nonneg ε)
    linarith only [P.reference_lower hz, (abs_le.mp he).2,
      mul_nonneg hn (localPart_nonneg p γ s N hR v z)]
  · have ha := P.bounds.abs_part (show 0 + k p γ s ≤ k p γ s by simp) (inside_before P.time) z
    have hj := joint_le_localPart P.bounds.params (show 0 + k p γ s ≤ k p γ s by simp)
      P.bounds.velocity hz (1 - u) x
    have h : z ∉ annulus R u := fun hm => (not_lt.mpr hz) hm.1
    rw [lowerRing, indicator_of_notMem h, mul_zero]
    linarith only [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hj (mul_nonneg (sq_nonneg D)
      (sq_nonneg ε)), (abs_nonneg _).trans he]

/-- Integrated principal estimate, before absorption of the two explicitly
separated errors. -/
theorem integral_lower :
    principalCoeff p γ s N c * ε ^ 2 * (∫ z, lowerRing p γ s N R u z) ≤
      -term γ μ f x v 0 (k p γ s) (1 - u) +
      D ^ 2 * ε ^ 2 * localCost p γ s N R +
      D ^ 2 * ε ^ 3 * cost p γ s N R (damped p γ s N u) := by
  have hp := P.bounds.params
  have h₁ := (integrable_lowerRing p γ s N P.radius u).const_mul (principalCoeff p γ s N c * ε ^ 2)
  have h₂ := (P.bounds.integrable_part (show 0 + k p γ s ≤ k p γ s by simp)
    (inside_before P.time)).neg
  have h₃ := (integrable_localPart p s N hp.γ_gt R v).const_mul (D ^ 2 * ε ^ 2)
  have hg := integrableOn_damped hp P.radius P.time.1
  have h₄ := (integrable_combine hp v hg).const_mul (D ^ 2 * ε ^ 3)
  have h := integral_mono h₁ ((h₂.add h₃).add h₄) P.pointwise_lower
  rw [integral_add' (h₂.add h₃) h₄, integral_add' h₂ h₃, integral_neg', integral_part,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_localPart,
    integral_combine hp v hg] at h
  exact h

end Principal
end Boltzmann.Fast
