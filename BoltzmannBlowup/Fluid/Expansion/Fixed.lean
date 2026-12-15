module

public import BoltzmannBlowup.Fluid.Expansion.Remainder

/-!
# Estimates at a fixed thermal scale

The Sobolev comparison in §2 (`sec:regular`, `eq:approx`) needs the
leading velocity term controlled independently of the cutoff. All
correction terms can use a common larger constant which is allowed to
depend on the scale. We separate these quantifiers in
`velocity_control` and `fixed_control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy BoltzmannBlowup.Fluid.Regular

variable {S A B : ℝ} {f g : Gas}

/-- Scaling an unweighted polynomial while measuring the Maxwellian-weighted norm. -/
theorem weighted_scale (hf : Controlled S (liftWeight f) A) (c : ℝ) :
    Controlled S (liftWeight (fun t x v => c * f t x v)) (c ^ 2 * A) := by
  have he : liftWeight (fun t x v => c * f t x v) =
      fun t x v => c * liftWeight f t x v := by
    funext t x v
    exact mul_left_comm _ _ _
  rw [he]
  exact controlled_scale hf c

/-- Addition of unweighted polynomials while measuring the weighted norm. -/
theorem weighted_add (hf : Controlled S (liftWeight f) A)
    (hg : Controlled S (liftWeight g) B) :
    Controlled S (liftWeight (fun t x v => f t x v + g t x v)) (2 * (A + B)) := by
  have he : liftWeight (fun t x v => f t x v + g t x v) =
      fun t x v => liftWeight f t x v + liftWeight g t x v := by
    funext t x v
    exact mul_add _ _ _
  rw [he]
  exact controlled_add hf hg

/-- Subtraction of unweighted polynomials while measuring the weighted norm. -/
theorem weighted_sub (hf : Controlled S (liftWeight f) A)
    (hg : Controlled S (liftWeight g) B) :
    Controlled S (liftWeight (fun t x v => f t x v - g t x v)) (2 * (A + B)) := by
  have he : liftWeight (fun t x v => f t x v - g t x v) =
      liftWeight f - liftWeight g := by
    funext t x v
    exact mul_sub _ _ _
  rw [he]
  exact hf.sub hg

/-- Uniform control of all coefficients for a fixed thermal cutoff. -/
structure FixedControl (S : ℝ) (U : Field) (p : Scalar) (ψ : Vel → ℝ) (H : ℝ) : Prop where
  /-- Nonnegativity of the common squared norm bound. -/
  nonneg : 0 ≤ H
  /-- Purely thermal leading term for unit amplitude. -/
  thermal : Controlled S (liftWeight (fun _ x v => C v * ψ x)) H
  /-- Zeroth fluctuation. -/
  leading : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (sample S U p ψ a.val t x).zeroth v)) H
  /-- Square of the leading polynomial, used in preparing the datum. -/
  square : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (sample S U p ψ a.val t x).zeroth v ^ 2)) H
  /-- First correction. -/
  first : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (sample S U p ψ a.val t x).first v)) H
  /-- Microscopic preimage of the order-one residual. -/
  second : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (sample S U p ψ a.val t x).second v)) H
  /-- Time derivative of the first correction. -/
  time : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (sample S U p ψ a.val t x).timeFirst v)) H
  /-- Quadratic thermal error for unit amplitude. -/
  quadratic : Controlled S
    (liftWeight (fun t x v => (sample S U p ψ 1 t x).quadraticRemainder v)) H

variable {U : Field} {p : Scalar} {ψ : Vel → ℝ}

/-- The leading isothermal term has a bound independent of the thermal scale. -/
theorem velocity_control (h : HydroSolution S U p) :
    ∃ D, 0 ≤ D ∧ Controlled S (liftWeight (fun t x v => ⟪v, U t x⟫)) D := by
  have hs := separated_projection (U := fun _ : Unit => U)
    (fun i => spatial_fluid (h.velocity i).toHydroRegular)
  obtain ⟨D, hD, hd⟩ := hs.controlled
  exact ⟨D, hD, hd ()⟩

/-- For a fixed cutoff one constant suffices for all correctors over the
unit amplitude interval. -/
theorem fixed_control (h : HydroSolution S U p) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∃ H, FixedControl S U p ψ H := by
  have ht := (Separated.spatial
    (spatial_fluid (ι := Unit) (static_regular S hψ hc))).velocity_mul temperate_C
  have hj := sample_family h hψ hc
  obtain ⟨A, hA, ha⟩ := ht.controlled
  obtain ⟨B, hB, hb⟩ := hj.zeroth.controlled
  obtain ⟨D, hD, hd⟩ := hj.zeroth.square.controlled
  obtain ⟨E, hE, he⟩ := hj.first.controlled
  obtain ⟨F, hF, hf⟩ := hj.second.controlled
  obtain ⟨G, hG, hg⟩ := hj.timeFirst.controlled
  obtain ⟨K, hK, hk⟩ := hj.quadratic.controlled
  refine ⟨A + B + D + E + F + G + K, by positivity, (ha ()).widen ?_,
    fun a => (hb a).widen ?_, fun a => (hd a).widen ?_, fun a => (he a).widen ?_,
    fun a => (hf a).widen ?_, fun a => (hg a).widen ?_,
    (hk ⟨1, by norm_num⟩).widen ?_⟩
  all_goals linarith only [hA, hB, hD, hE, hF, hG, hK]

end BoltzmannBlowup.Fluid.Expansion
