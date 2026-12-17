module

public import BoltzmannSoft.Plane.Mild.Radial
public import BoltzmannSoft.Plane.Mild.Measurable

/-!
# A common majorant for gain and loss

In §2.2 after `eq:approx` (2.5) and in §2.3, the two outgoing profiles
are bounded by twice the partner profile. The proof uses conservation
of energy, the product of the two brackets and a logarithmic inequality.
The remaining angular integral has mass one. In particular the actual
gain and loss are finite away from t = 1 for every gas in the ball.

Main declarations `outgoing_profile_le`, `GasBall.gain_majorant`, `GasBall.gain_integrable`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.Plane

/-- Radial monotonicity of the data profile. -/
theorem profile_antitone_norm (k : Kernel) {u w : Vel} (h : ‖u‖ ≤ ‖w‖) :
    profile k w ≤ profile k u := by
  have hb : bracket u ≤ bracket w :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2))
  have hL := Real.log_le_log (add_pos (Real.exp_pos 1) (bracket_pos u))
    (add_le_add (le_refl (Real.exp 1)) hb)
  have hup := Real.rpow_pos_of_pos (bracket_pos u) (degree k)
  have huq := Real.rpow_pos_of_pos (profile_log_pos u) (9/10 : ℝ)
  exact one_div_le_one_div_of_le (mul_pos hup huq) (mul_le_mul
    (Real.rpow_le_rpow (bracket_pos _).le hb (degree_pos k).le)
    (Real.rpow_le_rpow (profile_log_pos _).le hL (by norm_num))
    huq.le (Real.rpow_nonneg (bracket_pos _).le _))

/-- A logarithmic correction costs at most a factor two when passing
from the product of two brackets to the product of two profiles. -/
private theorem log_pair_bound (a b c : Vel) (h : bracket c ≤ bracket a * bracket b) :
    Real.log (Real.exp 1 + bracket c) ≤
      2 * (Real.log (Real.exp 1 + bracket a) * Real.log (Real.exp 1 + bracket b)) := by
  have ha := one_le_profile_log a
  have hb := one_le_profile_log b
  have he : Real.exp 1 + bracket c ≤ (Real.exp 1 + bracket a) * (Real.exp 1 + bracket b) := by
    have h₁ := le_mul_of_one_le_right (Real.exp_pos 1).le (one_le_bracket b)
    have h₂ := mul_nonneg (bracket_pos a).le (Real.exp_pos 1).le
    linarith only [h₁, h₂, h, sq_nonneg (Real.exp 1)]
  refine (Real.log_le_log (add_pos (Real.exp_pos 1) (bracket_pos c)) he).trans ?_
  rw [Real.log_mul (add_pos (Real.exp_pos 1) (bracket_pos a)).ne'
    (add_pos (Real.exp_pos 1) (bracket_pos b)).ne', two_mul]
  exact add_le_add (le_mul_of_one_le_right (profile_log_pos _).le hb)
    (le_mul_of_one_le_left (profile_log_pos _).le ha)

/-- Pair estimate for the full profile with logarithmic weight. -/
theorem profile_pair_le (k : Kernel) (a b c : Vel)
    (h : bracket c ≤ bracket a * bracket b) :
    profile k a * profile k b ≤ 2 * profile k c := by
  let L := fun y : Vel => Real.log (Real.exp 1 + bracket y)
  let D := fun y : Vel => bracket y ^ degree k * L y ^ (9 / 10 : ℝ)
  have hd (y : Vel) : 0 < D y := mul_pos (Real.rpow_pos_of_pos (bracket_pos y) _)
    (Real.rpow_pos_of_pos (profile_log_pos y) _)
  have hlog : L c ^ (9 / 10 : ℝ) ≤ 2 * (L a ^ (9 / 10 : ℝ) * L b ^ (9 / 10 : ℝ)) := by
    have hl : L c ≤ 2 * (L a * L b) := log_pair_bound a b c h
    have hp (y : Vel) : 0 < L y := profile_log_pos y
    refine (Real.rpow_le_rpow (hp _).le hl (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos (hp a) (hp b)).le,
      Real.mul_rpow (hp a).le (hp b).le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (hp _).le _) (Real.rpow_nonneg (hp _).le _))
  have hpow := Real.rpow_le_rpow (bracket_pos _).le h (degree_pos k).le
  rw [Real.mul_rpow (bracket_pos _).le (bracket_pos _).le] at hpow
  change 1 / D a * (1 / D b) ≤ 2 * (1 / D c)
  rw [one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (mul_pos (hd a) (hd b)) (hd c),
    one_mul]
  refine (mul_le_mul hpow hlog (Real.rpow_nonneg (profile_log_pos c).le _)
    (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
      (Real.rpow_nonneg (bracket_pos _).le _))).trans_eq ?_
  unfold D
  ring

/-- Energy conservation controls the whole product by the partner velocity. -/
theorem outgoing_profile_le (k : Kernel) (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    profile k (postV v w σ) * profile k (postW v w σ) ≤ 2 * profile k w := by
  apply profile_pair_le
  apply le_of_sq_le_sq _ (mul_nonneg (bracket_pos _).le (bracket_pos _).le)
  rw [mul_pow, bracket_sq, bracket_sq, bracket_sq]
  nlinarith only [collision_energy v w σ hσ, sq_nonneg ‖v‖,
    mul_nonneg (sq_nonneg ‖postV v w σ‖) (sq_nonneg ‖postW v w σ‖)]

/-- After the Gaussian identity one may discard the output Gaussian. -/
theorem outgoing_envelope_le (k : Kernel) (t : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    envelope k t x (postV v w σ) * envelope k t x (postW v w σ) ≤
      2 * envelope k t x w := by
  unfold envelope
  rw [mul_mul_mul_comm (profile k _), gaussian_invariant _ _ _ _ _ hσ, ← mul_assoc 2]
  exact mul_le_mul (outgoing_profile_le k v w σ hσ)
    (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (mul_nonneg (by norm_num) (profile_pos k _).le)

/-- Joint Borel representative of the envelope. -/
theorem envelope_borel (k : Kernel) : BorelGas (envelope k) := by
  unfold BorelGas envelope profile bracket focusY
  fun_prop

/-- The envelope belongs to its own unit ball. -/
theorem envelope_ball (k : Kernel) : GasBall k 1 (envelope k) :=
  ⟨envelope_borel k, fun t x v => ⟨(envelope_pos ..).le, by rw [one_mul]⟩⟩

/-- Integrability of the speed-weighted partner envelope for every t ≠ 1. -/
theorem partner_envelope_integrable (k : Kernel) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Integrable (fun w => speed k (v - w) * envelope k t x w) := by
  have hm : Measurable (envelope k t x) := by
    change Measurable (fun w : Vel => envelope k t x w)
    unfold envelope profile bracket focusY
    fun_prop
  refine speed_mul_integrable k v
    ((focus_gaussian_integrable ht x).mono' hm.aestronglyMeasurable ?_) ?_
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_pos (envelope_pos ..)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one k w)
  · intro w
    rw [Real.norm_eq_abs, abs_of_pos (envelope_pos ..)]
    exact envelope_le_one ..

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- Genuine loss integral on every nonexceptional slice. -/
theorem GasBall.loss_integrable (hf : GasBall k R f) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) := by
  have hm : Measurable (f t x) := (show Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) from hf.1).comp
    (show Measurable (fun w : Vel => (t,x,w)) by fun_prop)
  have hm' : Measurable (fun w : Vel => ‖v - w‖ ^ k.γ) := by fun_prop
  refine ((partner_envelope_integrable k ht x v).const_mul R).mono'
    (hm'.mul hm).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hf.abs_le ..) (speed_nonneg k _)

/-- A common gain majorant with an explicitly evaluated angular integral. -/
theorem GasBall.gain_majorant (hf : GasBall k R f) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
      gain k f f t x v ≤ R * R * 2 * loss k (envelope k) t x v := by
  have hm : Measurable (envelope k t x) := by
    change Measurable (fun w : Vel => envelope k t x w)
    unfold envelope profile bracket focusY
    fun_prop
  obtain ⟨hi, he⟩ := collisionWeight_lift k v hm (partner_envelope_integrable k ht x v)
  have hdom : ∀ᵐ z ∂collisionMeasure, ‖gainTerm k (f t x) (f t x) v z‖ ≤
      R * R * 2 * (collisionWeight k (v-z.1) z.2 * envelope k t x z.1) := by
    refine Eventually.of_forall fun z => ?_
    have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
    refine (gainTerm_bound k (f := f) (g := f) (hf.abs_le t x) (hf.abs_le t x) v z).trans ?_
    rw [gainTerm, mul_assoc (R * R), mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (outgoing_envelope_le k t x v z.1 z.2.val hσ) (collisionWeight_nonneg ..)) (mul_self_nonneg R)
  have hmap : Measurable (fun z : CollisionSpace => ((t,x,v),z)) := by fun_prop
  have hg := (gainTerm_measurable k hf.1 hf.1).comp hmap
  have hi' := hi.const_mul (R * R * 2)
  refine ⟨hi'.mono' hg.aestronglyMeasurable hdom, ?_⟩
  have hh := norm_integral_le_of_norm_le hi' hdom
  rw [integral_const_mul, he, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

/-- The full velocity and angle integral is absolutely convergent off the focus. -/
theorem GasBall.gain_integrable (hf : GasBall k R f) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure :=
  (hf.gain_majorant ht x v).1

end BoltzmannSoft.Plane
