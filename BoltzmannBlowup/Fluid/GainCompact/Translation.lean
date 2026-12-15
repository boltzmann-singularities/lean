module

public import BoltzmannBlowup.Fluid.GainCompact.Confined

/-!
# Uniform translation estimate for the gain

For Remark 4 after `sec:conclude`, dualize the L¹ norm of a gain
difference by its own sign. Collision exchange gives a pairing with
the angular average of a translated difference. Cauchy–Schwarz and
the estimate for the square of that average give a modulus uniform
over bounded data supported in a fixed ball.
The main declarations are `translation` and `uniform_translation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

open Energy

variable {A B R : ℝ} {f g : Vel → ℝ}

private theorem cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : SquareBound μ u A) (hv : SquareBound μ v B) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (A + 1) * B := by
  let t := ∫ x, u x * v x ∂μ
  have hp : 0 < A + 1 := add_pos_of_nonneg_of_pos hu.nonneg zero_lt_one
  have he := ((hu.widen (le_add_of_nonneg_right zero_le_one)).scale t).pair
    (hv.scale (A + 1))
  have hs (x : α) : t * u x * ((A + 1) * v x) = (A + 1) * t * (u x * v x) := by ring
  simp_rw [hs, integral_const_mul] at he
  change 2 * ((A + 1) * t * t) ≤ t ^ 2 * (A + 1) + (A + 1) ^ 2 * B at he
  change t ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

private theorem shift_test (a : Vel) (hf : Integrable f)
    (hg : Measurable g) (hb : ∀ v, |g v| ≤ 1) :
    (∫ v, (f (v + a) - f v) * g v) = ∫ v, f v * (g (v - a) - g v) := by
  have hu : ∀ᵐ v, ‖g v‖ ≤ 1 := ae_of_all _ hb
  have hi := hf.mul_bdd hg.aestronglyMeasurable hu
  have hj := (hf.comp_add_right a).mul_bdd hg.aestronglyMeasurable hu
  have hk : Integrable (fun v => f v * g (v - a)) :=
    hf.mul_bdd (hg.comp (measurable_id.sub_const a)).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun v => hb _)
  simp only [sub_mul, mul_sub]
  rw [integral_sub hj hi, integral_sub hk hi]
  congr 1
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun v => f v * g (v - a)) a (μ := volume))

private theorem limited_test (hf : Confined B R f) (a : Vel)
    (hg : Measurable g) (hb : ∀ v, |g v| ≤ 1) :
    (∫ v, (Qplus f f (v + a) - Qplus f f v) * g v) =
      ∫ q, (f q.1 * f q.2) * limited (2 * R) (fun v => g (v - a) - g v) q
        ∂volume.prod volume := by
  rw [shift_test a (integrable_gain hf.int hf.int) hg hb]
  have hb' (v : Vel) : |g (v - a) - g v| ≤ 1 + 1 :=
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  refine (dual hf.meas hf.meas hf.int hf.int (by fun_prop) hb').trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  by_cases hq : ‖q.1 - q.2‖ ≤ 2 * R
  · simp [limited, hq]
  have hn := norm_sub_le q.1 q.2
  by_cases hv : R < ‖q.1‖
  · simp [hf.outside _ hv]
  · simp [hf.outside q.2 (by linarith)]

/-- The squared L¹ norm of a translated difference is controlled by
a single uniform bound for squared angular averages. -/
theorem Confined.translation_bound (hf : Confined B R f)
    {a : Vel} (ha : ‖a‖ < 1) {D : ℝ}
    (hs : ∀ u : Vel → ℝ, Measurable u → Integrable u → (∀ v, |u v| ≤ 1) →
      (∫ v, |u v|) ≤ size (2 * R + 1) →
      SquareBound (volume.prod volume) (limited (2 * R) (fun v => u (v - a) - u v)) D) :
    (∫ v, |Qplus f f (v + a) - Qplus f f v|) ^ 2 ≤
      (size R * B ^ 2 * (size R * B ^ 2) + 1) * D := by
  let d (v : Vel) := Qplus f f (v + a) - Qplus f f v
  have hm := measurable_gain hf.meas hf.meas
  have hu := confined_sign (f := d) (by unfold d; fun_prop) (hf.difference_outside ha)
  have hj := hs (signTest d) hu.meas hu.int hu.bound (by simpa using hu.mass_le)
  have he : (∫ v, |d v|) = ∫ v, d v * signTest d v :=
    integral_congr_ae (ae_of_all _ fun v => (signTest_mul d v).symm)
  change (∫ v, |d v|) ^ 2 ≤ _
  rw [he]
  exact (congrArg (· ^ 2) (limited_test hf a hu.meas hu.bound)).trans_le
    (cauchy (hf.square.tensor hf.square) hj)

/-- Uniform L¹ translation continuity for all bounded signed data
supported on a fixed ball. -/
theorem translation {B R η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Vel → ℝ, Confined B R f → ∀ z : Vel, ‖z‖ < δ →
      (∫ v, |Qplus f f (v + z) - Qplus f f v|) ≤ η := by
  let M := size R * B ^ 2 * (size R * B ^ 2) + 1
  let L := size (2 * R + 1)
  have hM : 0 < M := add_pos_of_nonneg_of_pos (mul_self_nonneg _) zero_lt_one
  have hL : 0 ≤ L := size_nonneg _
  let d := η ^ 2 / (M * (L + L + 1))
  have hd : 0 < d := by unfold d; positivity
  have hl : M * (d * (L + L)) ≤ η ^ 2 := by
    calc
      _ ≤ M * (d * (L + L + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) hd.le) hM.le
      _ = η ^ 2 := by unfold d; field_simp
  have hp := (translated_square (2 * R) L hd).and (continuous_norm.continuousAt.eventually
    (eventually_lt_nhds (show ‖(0 : Vel)‖ < 1 by simp)))
  obtain ⟨δ,hδ,hz⟩ := Metric.eventually_nhds_iff_ball.mp hp
  refine ⟨δ,hδ,fun f hf z h => ?_⟩
  obtain ⟨hs,ha⟩ := hz z (by simpa using h)
  have ht := (hf.translation_bound ha hs).trans hl
  exact le_of_sq_le_sq ht hη.le

/-- Uniform L¹ translation continuity for the nonnegative gain of
bounded data with bounded velocity support. -/
theorem uniform_translation {B R η : ℝ} (_hB : 0 < B) (_hR : 0 < R) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Vel → ℝ, Measurable f → (∀ v, 0 ≤ f v) → (∀ v, f v ≤ B) →
      (∀ v, R < ‖v‖ → f v = 0) → ∀ z : Vel, ‖z‖ < δ →
      (∫ v, |Qplus f f (v + z) - Qplus f f v|) ≤ η := by
  obtain ⟨δ,hδ,hs⟩ := translation (B := B) (R := R) hη
  exact ⟨δ,hδ,fun f hm hp hb hr =>
    hs f ⟨hm,fun v => (abs_of_nonneg (hp v)).trans_le (hb v),hr⟩⟩

end BoltzmannBlowup.Fluid.GainCompact
