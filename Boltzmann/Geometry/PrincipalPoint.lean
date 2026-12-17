module

public import Boltzmann.Geometry.PrincipalBalance
public import Boltzmann.Construction.BarrierVelocity

/-!
# Pointwise estimates for the compensated principal term

Section 4, Proposition 3 (`eq:principal`). Inside the velocity ball we
keep the dissipation and apply Taylor's formula to the square of the
barrier. Outside it, the estimate uses only the first power of the ratio
of spatial and velocity weights.

Equation (4.7) (`eq:principal`). See `Principal.small_bound` and `Principal.large_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Principal
open MeasureTheory Geometry Fixed Set

variable {ι : Type*} [Fintype ι] {a : ℝ → ℝ} {f B : Vel → ℝ}
  {G : ι → Vel → ℝ} {x v : Vel} {u : Sample} {p γ t J Cf : ℝ}

/-- Two bounds on the sample frequencies, uniform in the regularisation.
The second retains the quadratic angular gain. -/
theorem rates_uniform (ha : RadialControl a γ J) (hf : ∀ z, 0 ≤ f z)
    (hb : ∀ z, f z ≤ Cf * W p t x z) (v : Vel) (hρ : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    gainRate a f v u ≤ 2 * J * Cf * (‖u.1‖ ^ γ * W p t x (v + u.1)) ∧
    gainRate a f v u - lossRate a f v u ≤
      J * Cf * (‖u.1‖ ^ γ * W p t x (v + u.1)) * u.2.1 ^ 2 := by
  have hJ := ha.nonneg
  refine ⟨?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ha.gain (norm_nonneg _) hρ)) (hf (v + u.1))).trans
    apply (mul_le_mul_of_nonneg_right (hb _) (by positivity)).trans_eq
    ring
  · rw [gainRate, lossRate, ← mul_sub]
    apply (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ha.variation (norm_nonneg _) hρ)) (hf (v + u.1))).trans
    apply (mul_le_mul_of_nonneg_right (hb _) (by positivity)).trans_eq
    ring


/-- The estimates on the barrier used by the comparison at a fixed velocity.
The constants are independent of the order of the vector of words. -/
structure Shape (p t : ℝ) (x v : Vel) (B : Vel → ℝ) : Prop where
  /-- Strict positivity at the comparison point. -/
  pos : 0 < B v
  /-- The ratio is bounded by that of the original envelope. -/
  ratio : ∀ w, B w ≤ Real.exp 9 * B v / W p t x v * W p t x w
  /-- Twice differentiable square for Taylor's theorem. -/
  smooth : ContDiff ℝ 2 (fun w => B w ^ 2)
  /-- Scale-sensitive local Hessian estimate. -/
  hessian : ∀ w, ‖w - v‖ ≤ L x v / 16 →
    ‖iteratedFDeriv ℝ 2 (fun z => B z ^ 2) w‖ ≤
      barrierHessianConstant p 2 * B v ^ 2 / L x v ^ 2

/-- The explicit exponential barrier satisfies these local estimates. -/
theorem shape_barrier {η M K ε : ℝ} (hp : 0 ≤ p) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hM : 0 < M) (hK : 0 < K) (hε : 0 < ε) (hκ : K * ε ≤ 1) (ht : t ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : Shape p t x v (barrier p η M K ε t x) := by
  refine ⟨barrier_pos hM hε _ _ _ _ _ _, ?_, (barrier_velocity_contDiff _ _ _ _ _ _ _ 2).of_le
    (by simp), fun w hw => barrier_hessian hp hη₀ hη hM hε hK.le hκ ht hw 2⟩
  intro w
  have h := barrier_bounds hη hM.le hε.le hK.le hκ ht p x
  apply (h w).2.trans
  apply mul_le_mul_of_nonneg_right _ (W_pos _ _ _ _).le
  rw [le_div_iff₀ (W_pos p t x v)]
  linarith only [mul_le_mul_of_nonneg_left (h v).1 (Real.exp_pos 9).le]


/-- The curvature constant for the square is nonnegative. -/
theorem curvature_nonneg (p : ℝ) : 0 ≤ barrierHessianConstant p 2 := by
  unfold barrierHessianConstant localWeightBound barrierSlopeBound barrierMixedBound
  positivity

/-- On the small-jump set subtracting the linear term leaves a quadratic remainder. -/
theorem Shape.remainder (h : Shape p t x v B) (hs : u ∈ smallSamples (1/16) x v)
    (ho : ‖offset u‖ = ‖u.1‖ * u.2.1) :
    B (v + offset u) ^ 2 - B v ^ 2 - fderiv ℝ (fun w => B w ^ 2) v (offset u) ≤
      barrierHessianConstant p 2 * B v ^ 2 * (‖u.1‖ / L x v * u.2.1) ^ 2 := by
  have hL := L_pos x v
  have hH := curvature_nonneg p
  have h₁ : ‖offset u‖ ≤ L x v / 16 := by rw [ho]; linarith [hs.2]
  have h₂ := Angular.quadratic_remainder h.smooth
    (show 0 ≤ barrierHessianConstant p 2 * B v ^ 2 / L x v ^ 2 by positivity)
    (fun w hw => h.hessian w (hw.trans h₁))
  apply ((le_abs_self _).trans h₂).trans_eq
  rw [ho]
  ring


private theorem small_algebra {A a b d H J C F R ρ : ℝ}
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F) (ha : 0 ≤ A)
    (hu : A ≤ 2 * J * C * F)
    (hv : A - a ≤ J * C * F * ρ ^ 2)
    (hr : R ≤ H * b ^ 2 * d ^ 2) :
    A * R + 2 * (A - a) * b ^ 2 ≤
      2 * J * (H + 1) * C * b ^ 2 * (F * (ρ ^ 2 + d ^ 2)) := by
  have h₁ := (mul_le_mul_of_nonneg_left hr ha).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hv (sq_nonneg b)
  have h₃ : 0 ≤ 2 * J * C * F * b ^ 2 * (H * ρ ^ 2 + d ^ 2) := by positivity
  linarith only [h₁, h₂, h₃]

/-- The small-jump estimate pays exactly the two second moments of the angle. -/
theorem small_bound (ha : RadialControl a γ J) (hf : ∀ z, 0 ≤ f z)
    (hc : 0 ≤ Cf) (hb : ∀ z, f z ≤ Cf * W p t x z)
    (h : Shape p t x v B) (hG : ∀ w, ‖pack G w‖ ≤ B w)
    (hρ : u.2.1 ∈ Ioc (0 : ℝ) 1) (ho : ‖offset u‖ = ‖u.1‖ * u.2.1)
    (hs : u ∈ smallSamples (1/16) x v)
    (hr : 0 ≤ lossRate a f v u ∧ lossRate a f v u ≤ gainRate a f v u) :
    balance a f G B x v u ≤
      2 * J * (barrierHessianConstant p 2 + 1) * Cf * B v ^ 2 *
        (‖u.1‖ ^ γ * W p t x (v + u.1) * (u.2.1 ^ 2 + (‖u.1‖ / L x v * u.2.1) ^ 2)) := by
  have h₁ := principal_small (hG v) (hG (v + offset u)) hr.1 hr.2
  have hw := W_pos p t x (v + u.1)
  have h₂ := rates_uniform ha hf hb v hρ
  have h₃ := small_algebra (curvature_nonneg p) ha.nonneg hc
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw.le)
    (hr.1.trans hr.2) h₂.1 h₂.2 (h.remainder hs ho)
  rw [balance, indicator_of_mem hs, indicator_of_mem hs, paired_eq, dissipative, linear]
  linarith only [h₁, h₃]


/-- The complementary estimate discards the loss and keeps only one
power of the ratio of the velocity weights. -/
theorem large_bound (ha : RadialControl a γ J) (hf : ∀ z, 0 ≤ f z)
    (hc : 0 ≤ Cf) (hb : ∀ z, f z ≤ Cf * W p t x z)
    (h : Shape p t x v B) (hG : ∀ w, ‖pack G w‖ ≤ B w)
    (hρ : u.2.1 ∈ Ioc (0 : ℝ) 1) (hs : u ∉ smallSamples (1/16) x v)
    (hr : 0 ≤ lossRate a f v u ∧ lossRate a f v u ≤ gainRate a f v u) :
    balance a f G B x v u ≤
      4 * J * Real.exp 9 * Cf * B v ^ 2 / W p t x v *
        (‖u.1‖ ^ γ * W p t x (v + u.1) * W p t x (v + offset u)) := by
  have h₁ := principal_large (hG v) (hG (v + offset u)) hr.1 (hr.1.trans hr.2)
  have h₂ := (rates_uniform ha hf hb v hρ).1
  have h₃ := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hG v) 2)
  have hJ := ha.nonneg
  have hB := h.pos
  have hw := W_pos p t x (v + u.1)
  rw [balance, indicator_of_notMem hs, indicator_of_notMem hs, add_zero, sub_zero, paired_eq]
  apply (sub_le_self _ (mul_nonneg (hr.1.trans hr.2) h₃)).trans
  apply h₁.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ zero_le_two) hB.le)
    (h.ratio (v + offset u)) ((norm_nonneg _).trans (hG _)) (by positivity)).trans_eq
  ring

end Boltzmann.Principal
