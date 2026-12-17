module

public import BoltzmannSoft.Plane.Characteristics.Displacement
public import BoltzmannSoft.Plane.Characteristics.Pair

/-!
# Planar velocity integrals after time integration

For §2.1, `eq:line` (2.1), `loss_weight_integral` and
`gain_weight_integral` establish decay at every incoming velocity.
Both applications of the translated-profile estimate use the same
constant, uniform over all normalised angular densities.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.Plane.LineEstimate

private theorem two_integrals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G H : Ω → ℝ} {B c : ℝ} (hH : Measurable H) (hHn : ∀ x, 0 ≤ H x) (hc : 0 ≤ c)
    (hF : Integrable F μ ∧ (∫ x, F x ∂μ) ≤ B) (hG : Integrable G μ ∧ (∫ x, G x ∂μ) ≤ B)
    (h : ∀ x, H x ≤ 16 * c * (F x + G x)) :
    Integrable H μ ∧ (∫ x, H x ∂μ) ≤ 32 * B * c := by
  have hi := ((hF.1.add hG.1).const_mul (16 * c))
  have hj : Integrable H μ := by
    refine hi.mono' hH.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hHn x)]
    exact h x
  refine ⟨hj, (integral_mono hj hi h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hF.1 hG.1]
  exact (mul_le_mul_of_nonneg_left (add_le_add hF.2 hG.2)
    (by positivity : 0 ≤ 16 * c)).trans_eq (by ring)

/-- The non-Gaussian loss weight with δ powers of speed removed. -/
def lossWeight (k : Kernel) (δ : ℝ) (v w : Vel) : ℝ :=
  ‖v - w‖ ^ (k.γ - δ) * profile k w

/-- The non-Gaussian gain weight with δ powers of speed removed. -/
def gainWeight (k : Kernel) (δ : ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  ‖v - z.1‖ ^ (k.γ - δ) * angularWeight k (v - z.1) z.2 *
    (profile k (postV v z.1 z.2.val) * profile k (postW v z.1 z.2.val))

private theorem translated_integral (k : Kernel) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    Integrable (fun w : Vel => radial (degree k - δ) δ (bracket v) ‖v - w‖ *
      profile k (v - c • (v - w))) ∧
    (∫ w : Vel, radial (degree k - δ) δ (bracket v) ‖v - w‖ * profile k (v - c • (v - w))) ≤
      shiftCost (degree k) δ * bracket v ^ (-δ) := by
  obtain ⟨hi, h⟩ := shift_integral k hd hd₁ hpd v hc hc₁
  refine ⟨hi.comp_sub_left v, ?_⟩
  exact (integral_sub_left_eq_self
    (fun u : Vel => radial (degree k - δ) δ (bracket v) ‖u‖ * profile k (v - c • u))
      volume v).trans_le h

/-- The loss estimate in velocity variables. The two shifts are the
trivial displacements of lengths zero and the entire relative speed. -/
theorem loss_weight_integral (k : Kernel) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel) :
    Integrable (lossWeight k δ v) ∧
    (∫ w, lossWeight k δ v w) ≤ 32 * (shiftCost (degree k) δ * bracket v ^ (-δ)) := by
  have h₀ := translated_integral k hd hd₁ hpd v le_rfl zero_le_one
  have h₁ := translated_integral k hd hd₁ hpd v zero_le_one le_rfl
  have hn (w : Vel) : 0 ≤ lossWeight k δ v w :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (profile_pos k _).le
  have hm : Measurable (lossWeight k δ v) := by unfold lossWeight profile bracket; fun_prop
  rw [← mul_one (32 * _)]
  refine two_integrals hm hn zero_le_one h₀ h₁ ?_
  intro w
  simp only [zero_smul, one_smul, sub_zero, sub_sub_cancel, mul_one, lossWeight]
  apply le_of_mul_le_mul_left _ (profile_pos k v)
  rw [mul_left_comm, ← mul_assoc (profile k v) 16, mul_comm (profile k v) 16]
  exact weighted_pair k δ v w v w rfl

/-- The gain estimate in velocity variables, uniform under angular concentration. -/
theorem gain_weight_integral (k : Kernel) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel) :
    Integrable (gainWeight k δ v) collisionMeasure ∧
    (∫ z, gainWeight k δ v z ∂collisionMeasure) ≤
      32 * (shiftCost (degree k) δ * bracket v ^ (-δ)) * profile k v := by
  have hn (z : CollisionSpace) : 0 ≤ gainWeight k δ v z :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (angularWeight_nonneg k _ _)) (mul_nonneg (profile_pos k _).le (profile_pos k _).le)
  have hm : Measurable (gainWeight k δ v) := by
    have h := (measurable_angularWeight k).comp
      (show Measurable (fun z : CollisionSpace => (v - z.1, z.2)) by fun_prop)
    simp only [Function.comp_def] at h
    unfold gainWeight
    refine Measurable.mul (Measurable.mul ?_ h) ?_
    · fun_prop
    · unfold profile bracket postV postW
      fun_prop
  refine two_integrals hm hn (profile_pos k v).le
    (displacement_integral k hd hd₁ hpd v (by norm_num : |(-1 : ℝ)| ≤ 1))
    (displacement_integral k hd hd₁ hpd v (by norm_num : |(1 : ℝ)| ≤ 1)) ?_
  intro z
  have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  have h := weighted_pair k δ v z.1 _ _ (collision_energy v z.1 z.2.val hσ)
  simp only [gainWeight, shiftWeight, displacement_v, displacement_w]
  rw [mul_comm _ (angularWeight k _ _), mul_assoc, ← mul_add, mul_left_comm (16 * profile k v)]
  exact mul_le_mul_of_nonneg_left h (angularWeight_nonneg k _ _)

end BoltzmannSoft.Plane.LineEstimate
