module

public import Boltzmann.Construction.SmallJump

/-!
# The small-jump estimate with separate coefficients

Section 4, choice of constants after `eq:cross`. At order N−2 the
second derivative of the second factor can be of top order. Keeping
its coefficient separate from the coefficient of the value allows
the gain δ^(2−2σ) from `eq:small` to be used only on the top order.

Equation (4.8) (`eq:cross`). See `Absorption.jump_bound` and `Absorption.moment_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Absorption
open Set MeasureTheory Geometry Filter
open scoped ENNReal

variable {p γ s σ t K Cg Ch M δ ρ : ℝ} {l : ℕ} {x v z : Vel}
  {μ : Measure ℝ} {a : ℝ → ℝ} {G h : Vel → ℝ}

/-- The error from changing the coefficient carries the bound on the
value. The velocity Taylor difference carries the bound on the Hessian. -/
theorem jump_bound (ha : RadialControl a γ K)
    (hg : VelocityBound p 0 t x Cg G)
    (hh : VelocityBound p 0 t x Ch (fun w => ‖h w‖)) (hc : ContDiff ℝ 2 h)
    (hM : 0 ≤ M)
    (h₂ : ∀ w : Vel, ‖w - v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ M * W p t x v / L x v ^ 2)
    (hδ : δ ≤ 1 / 16) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hq : ρ ∈ smallAngles δ x v z) (l : ℕ) :
    G z * ‖angularDifference a h v z ρ‖ ≤
      bilinearScale K Cg 1 0 p t x v * lossWeight p γ l t x v z *
        (Ch * ρ ^ 2 + M * (‖z-v‖ / L x v * ρ) ^ 2) := by
  have hL := L_pos x v
  have hW := W_pos p t x v
  have hK := ha.nonneg
  have hCh := hh.nonneg
  have h₀ : ‖h v‖ ≤ Ch * W p t x v := by simpa using hh.le v
  have h₂' (w : Vel) (hw : ‖w-v‖ ≤ ‖z-v‖ * ρ) :
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ M * W p t x v / L x v ^ 2 := by
    refine h₂ w ((hw.trans hq.2).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hδ hL.le]
  have hv := velocityAverage_sub_le hc hρ.1.le (by positivity) h₂'
  have hd : ‖angularDifference a h v z ρ‖ ≤
      2 * K * ‖z-v‖ ^ γ * W p t x v *
        (Ch * ρ ^ 2 + M * (‖z-v‖ / L x v * ρ) ^ 2) := by
    apply (angularDifference_split ha hρ h v z).trans
    refine (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
      (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans ?_
    rw [show M * W p t x v / L x v ^ 2 * (‖z-v‖ * ρ) ^ 2 =
      M * W p t x v * (‖z-v‖ / L x v * ρ) ^ 2 by field_simp]
    linarith only [show 0 ≤ K * ‖z-v‖ ^ γ * Ch * W p t x v * ρ ^ 2 by positivity]
  apply (mul_le_mul_of_nonneg_left hd (hg.positive z)).trans
  rw [← mul_assoc (G z)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hb := weighted_pair_envelope (j := 0) hg zero_le_one (Nat.zero_le l)
    (show ‖(0 : Vel)‖ ≤ ‖z-v‖ by simp) hK γ
  simpa only [add_zero, pow_zero, one_mul, div_self hW.ne', mul_one] using hb

/-- The two moments carry the corresponding coefficients. The constant
from the second moment is independent of the splitting radius. -/
theorem moment_bound (A : AngularLaw s true) (hσ : s ≤ σ) (hσ' : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {Ch M : ℝ}, 0 ≤ Ch → 0 ≤ M → ∀ x v z,
      IntegralBound (fun ρ => Ch * ρ ^ 2 + M * (‖z-v‖ / L x v * ρ) ^ 2)
        ((Ch * (∫ ρ, ρ ^ 2 ∂A.μ) + M * (B * δ ^ (2 - 2 * σ))) *
          (1 + (‖z-v‖ / L x v) ^ (2 * σ))) (μ.restrict (smallAngles δ x v z)) := by
  obtain ⟨B, hB, hs⟩ := A.small hσ hσ'
  refine ⟨B, hB, ?_⟩
  intro δ hδ μ hμ Ch M hCh hM x v z
  have hle := (Measure.restrict_le_self (μ := μ) (s := smallAngles δ x v z)).trans hμ
  have h₀ : IntegralBound (fun ρ : ℝ => ρ ^ 2) (∫ ρ, ρ ^ 2 ∂A.μ)
      (μ.restrict (smallAngles δ x v z)) :=
    ⟨A.integrable_sq.mono_measure hle,
      integral_mono_measure hle (Eventually.of_forall sq_nonneg) A.integrable_sq⟩
  have hL := L_pos x v
  let r := ‖z-v‖ / L x v
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : IntegralBound (fun ρ : ℝ => (r * ρ) ^ 2)
      (B * δ ^ (2 - 2 * σ) * r ^ (2 * σ)) (μ.restrict (smallAngles δ x v z)) := by
    refine ⟨?_, hs hμ hr hδ _ ?_⟩
    · simpa only [mul_pow] using h₀.integrable.const_mul (r ^ 2)
    · intro ρ hρ
      refine ⟨hρ.1, ?_⟩
      unfold r
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hL).mpr hρ.2
  refine ((h₀.const_mul hCh).add (h₁.const_mul hM)).trans ?_
  have hmass : 0 ≤ (∫ ρ, ρ ^ 2 ∂A.μ) := integral_nonneg sq_nonneg
  rw [add_mul, ← mul_assoc M]
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.rpow_nonneg hr _)))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

end Boltzmann.Absorption
