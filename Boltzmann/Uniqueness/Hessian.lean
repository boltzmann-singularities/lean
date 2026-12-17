module

public import Boltzmann.Uniqueness.Velocity
public import Boltzmann.Construction.BarrierVelocity

/-!
# Weighted velocity derivatives on the small-jump ball

Section 4, just before the bilinear estimate `eq:bilin`. The velocity
gradient and Hessian of any function controlled through the first two
orders of transport words gain one and two factors of L⁻¹. All constants
are independent of the density and the phase point.

Equation (4.4) (`eq:bilin`). See `velocity_gradient_bound` and `velocity_hessian_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set
open scoped ContDiff

variable {p t C : ℝ} {x v w : Vel}

private theorem weighted_small_jump (hp : 0 ≤ p) (j : ℕ) (ht : t ∈ Icc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hw : ‖w - v‖ ≤ L x v / 16) :
    C * bracket w ^ j * W p t x w ≤
      ((17 / 16 : ℝ) ^ j * localWeightBound p) * C * bracket v ^ j * W p t x v := by
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hb := (small_jump ht' hw).2.1
  rw [add_sub_cancel] at hb
  have hv := bracket_pos v
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (bracket_pos w).le hb j) hC)
    (W_small_jump hp ht' hw) (W_pos _ _ _ _).le (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- Gradient estimate from the transport words, allowing an extra natural
power of the velocity bracket in the envelope. -/
theorem velocity_gradient_bound (hp : 0 ≤ p) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : Gas} {t : ℝ}, t ∈ Icc (0 : ℝ) 2 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) → ∀ (x v : Vel) {Ch : ℝ}, 0 ≤ Ch →
      (∀ I : List TransportField, I.length ≤ 1 → ∀ w : Vel,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      ∀ w : Vel, ‖w - v‖ ≤ L x v / 16 →
        ‖iteratedFDeriv ℝ 1 (h t x) w‖ ≤ C * Ch * bracket v ^ j * W p t x v / L x v := by
  have hb : 0 < localWeightBound p := by unfold localWeightBound; positivity
  refine ⟨96 * ((17 / 16 : ℝ) ^ j * localWeightBound p), by positivity,
    fun {h} {t} ht hf x v {Ch} hC hZ w hw => ?_⟩
  have hV := bracket_pos v
  have hW := W_pos p t x v
  have ht' := weighted_small_jump hp j ht hC hw
  exact (velocity_gradient_of_words ht hf hw (by positivity)
    (fun Z => (hZ [Z] le_rfl w).trans ht')).trans_eq (by ring)

/-- Hessian estimate from two orders of transport words on the same ball. -/
theorem velocity_hessian_bound (hp : 0 ≤ p) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : Gas} {t : ℝ}, t ∈ Icc (0 : ℝ) 2 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) → ∀ (x v : Vel) {Ch : ℝ}, 0 ≤ Ch →
      (∀ I : List TransportField, I.length ≤ 2 → ∀ w : Vel,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      ∀ w : Vel, ‖w - v‖ ≤ L x v / 16 →
        ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ C * Ch * bracket v ^ j * W p t x v / L x v ^ 2 := by
  have hb : 0 < localWeightBound p := by unfold localWeightBound; positivity
  refine ⟨27648 * ((17 / 16 : ℝ) ^ j * localWeightBound p), by positivity,
    fun {h} {t} ht hf x v {Ch} hC hZ w hw => ?_⟩
  have hV := bracket_pos v
  have hW := W_pos p t x v
  have ht' := weighted_small_jump hp j ht hC hw
  exact (velocity_hessian_of_words ht hf hw (by positivity)
    (fun Z => (hZ [Z] (by simp) w).trans ht')
    (fun Z Y => (hZ [Y, Z] le_rfl w).trans ht')).trans_eq (by ring)

end Boltzmann
