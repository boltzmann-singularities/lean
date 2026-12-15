module

public import BoltzmannBlowup.Remainder.Weights
public import BoltzmannBlowup.Characteristics.GainLine
public import BoltzmannBlowup.Conservation.Polar

/-!
# An integrable majorant for the three regions in (2.8)

The estimates for `eq:angular` and `eq:tail` apply to partner sets.
The first two summands of `remainderWeight` use those restrictions.
The last one measures the small factor gained by integrating the
additional Gaussian along a deflected characteristic.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Real

namespace BoltzmannBlowup

/-- Small partners in the first region of `eq:remainder`. -/
def smallPartnerWeight (k : Kernel) (v : Vel) (δ : ℝ) : CollisionSpace → ℝ :=
  (ball (0 : Vel) (δ * bracket v) ×ˢ univ).indicator
    (fun p => angularWeight k v p.1 p.2)

/-- Majorant from (2.3) for large partners with a small deflection. -/
def largePartnerWeight (k : Kernel) (v : Vel) (M : ℝ) (p : CollisionSpace) : ℝ :=
  {w : Vel | M ≤ bracket w}.indicator
    (fun w => ‖v - w‖ ^ (k.γ - 1) * profile k w) p.1

/-- Their sum, together with the gain from a large deflection. -/
def remainderWeight (k : Kernel) (v : Vel) (R δ : ℝ) (p : CollisionSpace) : ℝ :=
  smallPartnerWeight k v δ p + 1024 * largePartnerWeight k v (δ * R) p +
    4 / (δ * radialWidth k (R / √2)) * angularWeight k v p.1 p.2

/-- The small ball saves a factor δ² uniformly over the potential interval. -/
theorem small_partner_weight_integral (k : Kernel) {v : Vel} (hv : 2 ≤ bracket v)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1 / 4) :
    Integrable (smallPartnerWeight k v δ) collisionMeasure ∧
    (∫ p, smallPartnerWeight k v δ p ∂collisionMeasure) ≤ 320 * δ ^ 2 := by
  have hs : MeasurableSet (ball (0 : Vel) (δ * bracket v) ×ˢ
      (univ : Set (sphere (0:Vel) 1))) := measurableSet_ball.prod MeasurableSet.univ
  refine ⟨(angular_integral k v).1.indicator hs, ?_⟩
  unfold smallPartnerWeight
  rw [integral_indicator hs]
  have h := angular_integral_small k hv hδ hd
  rw [Measure.restrict_prod_eq_prod_univ] at h
  exact h

/-- Normalised angular integration leaves the bound (2.3) unchanged. -/
theorem large_partner_weight_integral (k : Kernel) (v : Vel) {M : ℝ} (hM : 0 < M) :
    Integrable (largePartnerWeight k v M) collisionMeasure ∧
    (∫ p, largePartnerWeight k v M p ∂collisionMeasure) ≤ 16 * π / M := by
  have hs : MeasurableSet {w : Vel | M ≤ bracket w} :=
    measurableSet_le measurable_const (bracket_contDiff.continuous.measurable)
  obtain ⟨hi, he⟩ := loss_tail k v hM
  have hi' := ((integrable_indicator_iff hs).mpr hi).comp_fst scattering
  refine ⟨hi', ?_⟩
  change (∫ p, largePartnerWeight k v M p ∂(volume : Measure Vel).prod scattering) ≤ _
  unfold largePartnerWeight
  rw [integral_prod _ hi']
  simp only [ integral_const, probReal_univ, one_smul, integral_indicator hs]
  exact he

/-- All three non-recursive errors in (2.8) have been integrated. -/
theorem remainder_weight_integral (k : Kernel) {v : Vel} {R δ : ℝ}
    (hR : 2 ≤ R) (hv : R ≤ bracket v) (hδ : 0 < δ) (hd : δ < 1/4) :
    Integrable (remainderWeight k v R δ) collisionMeasure ∧
    (∫ p, remainderWeight k v R δ p ∂collisionMeasure) ≤
      320 * δ ^ 2 + 65536 / (δ * R) + 8192 / (δ * radialWidth k (R / √2)) := by
  have hr : 0 < R := by linarith only [hR]
  have hw := fast_width_pos k hr
  obtain ⟨hi, he⟩ := small_partner_weight_integral k (hR.trans hv) hδ hd
  obtain ⟨hj, hf⟩ := large_partner_weight_integral k v (mul_pos hδ hr)
  obtain ⟨hl, hg⟩ := angular_integral k v
  have hj' := hj.const_mul (1024:ℝ)
  have hl' := hl.const_mul (4 / (δ * radialWidth k (R / √2)))
  refine ⟨(hi.add hj').add hl', ?_⟩
  unfold remainderWeight
  have hi' : Integrable (fun p => smallPartnerWeight k v δ p +
      1024 * largePartnerWeight k v (δ * R) p) collisionMeasure := hi.add hj'
  rw [integral_add hi' hl', integral_add hi hj', integral_const_mul, integral_const_mul]
  apply add_le_add (add_le_add he ?_)
  · refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
    ring
  · have hle : 16 * π ≤ 64 := by linarith only [Real.pi_le_four]
    refine (mul_le_mul_of_nonneg_left
      (hf.trans (div_le_div_of_nonneg_right hle (by positivity))) (by norm_num)).trans_eq ?_
    ring

end BoltzmannBlowup
