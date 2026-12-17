module

public import Boltzmann.Fast.Pair
public import Boltzmann.Data.Tail

/-!
# Rapid decay of the averaged angular term

In the regularity argument of §5 the small jumps use Taylor's formula
at a comparable velocity. For the other jumps, orthogonality gives
the requisite comparison with one of the outgoing brackets. Keeping
the quadratic angular factor permits every velocity power in the inputs.

Section 5 (`sec:limit`). See `Fast.increment_decay` and `Fast.slow_decay`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory Angular
open scoped RealInnerProductSpace

variable {p γ s q M : ℝ} {N : Bool} {f : Vel → ℝ}

/-- An azimuthal jump is orthogonal to the partner displacement. One of
the two resulting brackets must be comparable to the output bracket. -/
theorem bracket_jump {z v h : Vel} (ho : ⟪z - v, h⟫ = 0) :
    bracket v ≤ 4 * bracket z * bracket (v + h) := by
  rcases lt_or_ge (bracket (v + h)) (bracket v / 2) with h₁ | h₁
  · have h₂ := (Geometry.velocity_drop ho h₁).2.2
    have h₃ := Geometry.bracket_add z (v - z)
    rw [norm_sub_rev, add_sub_cancel] at h₃
    exact (by linarith : bracket v ≤ 4 * bracket z).trans
      (le_mul_of_one_le_right (by linarith [bracket_pos z]) (one_le_bracket _))
  · refine le_trans (by linarith [bracket_pos (v + h)] : bracket v ≤ 4 * bracket (v + h)) ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_bracket _)) (bracket_pos _).le

/-- The comparison used in the unit ball in the Taylor estimate. -/
theorem bracket_unit {v y : Vel} (hy : ‖y - v‖ ≤ 1) (z : Vel) :
    bracket v ≤ 4 * bracket z * bracket y := by
  have h := Geometry.bracket_sub v (y - v)
  rw [add_sub_cancel] at h
  exact (by linarith [one_le_bracket y] : bracket v ≤ 4 * bracket y).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_bracket _))
      (bracket_pos _).le)

/-- The angular decay bound before multiplication by the fast input. -/
def shiftedCost (q M : ℝ) (v z : Vel) : ℝ :=
  M * ((4 * bracket z) ^ q * bracket v ^ (-q))

/-- The shifted cost dominates the value of the second input at the
base point and at all jumps covered by the comparison inequality. -/
theorem shiftedCost_le (hM : 0 ≤ M) (hq : 0 ≤ q) {v z y : Vel}
    (h : bracket v ≤ 4 * bracket z * bracket y) :
    M * bracket y ^ (-q) ≤ shiftedCost q M v z :=
  mul_le_mul_of_nonneg_left (inverse_bracket hq
    (mul_pos (by norm_num) (bracket_pos _)) h) hM

/-- Uniform decay of the average for a fixed jump length. -/
theorem average_decay (hf : VelocityJet q M f) (hq : 0 ≤ q) (v z : Vel) (a : ℝ) :
    ‖Angular.average (extend f) (0, v) a (z - v)‖ ≤ shiftedCost q M v z := by
  have h : ∀ᵐ e ∂azimuth (z - v),
      ‖extend f ((0, v) + jump a e)‖ ≤ shiftedCost q M v z := by
    filter_upwards [ae_azimuth (z - v)] with e he
    have ho : ⟪z - v, a • e⟫ = 0 := by rw [real_inner_smul_right, he.2, mul_zero]
    rw [jump_apply]
    exact (hf.value _).trans (shiftedCost_le hf.nonneg hq (bracket_jump ho))
  simpa only [probReal_univ, mul_one, Angular.average] using norm_integral_le_of_norm_le_const h

/-- Second-order cancellation and rapid velocity decay hold together. -/
theorem average_sub_decay (hf : VelocityJet q M f) (hq : 0 ≤ q) (v z : Vel) (a : ℝ) :
    ‖Angular.average (extend f) (0, v) a (z - v) - extend f (0, v)‖ ≤
      2 * shiftedCost q M v z * a ^ 2 := by
  have hv : ‖extend f (0, v)‖ ≤ shiftedCost q M v z :=
    (hf.value v).trans (shiftedCost_le hf.nonneg hq (bracket_unit (by simp) z))
  have hm := (norm_nonneg _).trans hv
  rcases le_total |a| 1 with h | h
  · refine (average_sub_le ((hf.localBound hq (0, v) 1).smooth) hm ?_ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    intro y hy
    have h₂ : ‖y.2 - v‖ ≤ 1 := by
      rw [Prod.norm_def] at hy
      exact (le_max_right _ _).trans (hy.trans h)
    exact (hf.extend_hessian y).trans (shiftedCost_le hf.nonneg hq (bracket_unit h₂ z))
  · have hs := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow, sq_abs] at hs
    refine (norm_sub_le _ _).trans ((add_le_add (average_decay hf hq v z a) hv).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) hs

/-- The full angular increment is bounded by a multiple of ρ². -/
theorem increment_decay (hp : Parameters p γ s N) (hf : VelocityJet q M f) (hq : 0 ≤ q)
    (v z : Vel) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ‖increment γ (extend f) (0, v) ‖z - v‖ (z - v) ρ‖ ≤
      8 * shiftedCost q M v z * (1 + ‖z - v‖ ^ 2) * ρ ^ 2 := by
  have hv : ‖extend f (0, v)‖ ≤ shiftedCost q M v z :=
    (hf.value v).trans (shiftedCost_le hf.nonneg hq (bracket_unit (by simp) z))
  have hm := (norm_nonneg _).trans hv
  obtain ⟨h₁, h₂, h₃⟩ := jacobian_bounds hp.γ_gt hp.γ_le hρ
  let a := ‖z - v‖ * ρ
  have he : increment γ (extend f) (0, v) ‖z - v‖ (z - v) ρ =
      jacobian γ ρ • (Angular.average (extend f) (0, v) a (z - v) - extend f (0, v)) +
      (jacobian γ ρ - 1) • extend f (0, v) := by
    rw [increment, smul_sub, sub_smul, one_smul]
    unfold a
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h₁),
    Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  refine (add_le_add (mul_le_mul h₂ (average_sub_decay hf hq v z a) (norm_nonneg _)
    (by norm_num)) (mul_le_mul h₃ hv (norm_nonneg _) (by positivity))).trans ?_
  unfold a
  linarith only [mul_nonneg hm (sq_nonneg ρ)]

/-- Decay after integration against any of the angular laws. -/
theorem slow_decay (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hf : VelocityJet q M f) (hq : 0 ≤ q) (v z : Vel) :
    ‖slow γ L.μ f v ‖z - v‖ (z - v)‖ ≤
      8 * shiftedCost q M v z * (1 + ‖z - v‖ ^ 2) * (∫ ρ, ρ ^ 2 ∂L.μ) := by
  rw [slow_extend, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (L.integrable_sq.const_mul _)
    (L.ae_mem.mono fun _ hρ => increment_decay hp hf hq v z hρ)

end Boltzmann.Fast
