module

public import Boltzmann.Construction.CrossMoments
public import Boltzmann.Construction.BarrierVelocity

/-!
# Absolute estimate off the small cross region

Section 4, (4.8) `eq:cross`. Where angular rescaling is unavailable, estimate
both gain and loss in absolute value. On the velocity ball the omitted angles
have mass controlled by the second moment.

Main declarations
* `sampleEnvelope`
* `cross_tail`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Fixed Filter

variable {p γ s δ d : ℝ}

/-- The absolute gain and loss envelope on the sample space. -/
def sampleEnvelope (p γ t : ℝ) (x v : Vel) (u : Sample) : ℝ :=
  ‖u.1‖ ^ γ * W p t x (v+u.1) * (W p t x v + W p t x (v+offset u))

/-- Measurability of the absolute estimate. -/
theorem measurable_sampleEnvelope (p γ t : ℝ) (x v : Vel) :
    Measurable (sampleEnvelope p γ t x v) := by
  have ho := measurable_offset
  unfold sampleEnvelope W H Y bracket
  fun_prop

/-- Nonnegativity of the absolute estimate. -/
theorem sampleEnvelope_nonneg (p γ t : ℝ) (x v : Vel) (u : Sample) :
    0 ≤ sampleEnvelope p γ t x v u :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (W_pos _ _ _ _).le)
    (add_nonneg (W_pos _ _ _ _).le (W_pos _ _ _ _).le)

private theorem cross_compl_subset (hδ : δ ≤ 1/16) (d : ℝ) (x v : Vel) :
    (crossSamples δ d x v)ᶜ ⊆ (smallSamples δ x v)ᶜ ∪
      (smallSamples (1/16) x v ∩ {u | d < u.2.1}) := by
  intro u hu
  by_cases h : u ∈ smallSamples δ x v
  · exact Or.inr ⟨smallSamples_subset hδ x v h,
      lt_of_not_ge fun h' => hu ⟨h, h.1, h'⟩⟩
  · exact Or.inl h

private theorem cross_outer_angle {t : ℝ} {x v : Vel} {u : Sample}
    (hp : 0 ≤ p) (ht : t ∈ Icc (0 : ℝ) 2) (hd : 0 < d)
    (hu : u ∈ smallSamples (1/16) x v ∩ {u | d < u.2.1})
    (ho : ‖offset u‖ = ‖u.1‖ * u.2.1) :
    sampleEnvelope p γ t x v u ≤
      ((1 + localWeightBound p) / d^2 * W p t x v) *
      (‖u.1‖ ^ γ * W p t x (v+u.1) * u.2.1 ^ 2) := by
  have hw := W_pos p t x v
  have hz := W_pos p t x (v+u.1)
  have hb : 0 < localWeightBound p := by unfold localWeightBound; positivity
  have ho' : ‖v + offset u - v‖ ≤ L x v / 16 := by
    rw [add_sub_cancel_left, ho]
    simpa only [one_div, div_eq_inv_mul, mul_one] using hu.1.2
  have hW := W_small_jump (t := t) hp (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) ho'
  have hρ : d ^ 2 ≤ u.2.1 ^ 2 := pow_le_pow_left₀ hd.le (le_of_lt hu.2) _
  calc
    _ ≤ ‖u.1‖ ^ γ * W p t x (v+u.1) * (W p t x v + localWeightBound p * W p t x v) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) (by positivity)
    _ = ((1 + localWeightBound p) / d^2 * W p t x v) *
        (‖u.1‖ ^ γ * W p t x (v+u.1) * d ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity))
      (by positivity)

/-- Absolute moments on the complement of the cross region,
uniform in n but allowed to grow as δ tends to zero. -/
theorem cross_tail (hp : Parameters p γ s true) (A : AngularLaw s true)
    (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/16) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    IntegralBound (sampleEnvelope p γ t x v) (C * E (eta p γ s) t x v * W p t x v)
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)ᶜ) := by
  obtain ⟨B,hB,hb⟩ := largeSamples_sum_bound hp A hδ
  obtain ⟨C,hC,hc⟩ := angular_moment hp A
  have hw : 0 < localWeightBound p := by unfold localWeightBound; positivity
  let D := (1 + localWeightBound p) / d^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B+D*C, by positivity, fun n t ht ht' x v => ?_⟩
  have hW := W_pos p t x v
  have hE := zero_le_one.trans (one_le_E (eta p γ s) t x v)
  let μ := sampleLaw (A.μn n)
  let F := sampleEnvelope p γ t x v
  let T := (smallSamples δ x v)ᶜ
  let S := smallSamples (1/16) x v ∩ {u | d < u.2.1}
  have hn : ∀ u, 0 ≤ F u := sampleEnvelope_nonneg _ _ _ _ _
  have hm : Measurable F := measurable_sampleEnvelope _ _ _ _ _
  have hT : IntegralBound F (B * E (eta p γ s) t x v * W p t x v) (μ.restrict T) :=
    IntegralBound.of_lintegral hm hn (by positivity) (hb n t ht ht' x v)
  have hS : IntegralBound F (D * W p t x v * (C * E (eta p γ s) t x v)) (μ.restrict S) := by
    have h₁ := (hc n t ht ht' x v).mono_measure
      (fun u => mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (W_pos _ _ _ _).le) (sq_nonneg _))
      (Measure.restrict_mono (show S ⊆ smallSamples (1/16) x v from inter_subset_left) le_rfl)
    refine (h₁.const_mul (mul_nonneg hD.le hW.le)).mono_ae hm hn ?_
    have hs : MeasurableSet S := (measurableSet_smallSamples _ _ _).inter
      (measurableSet_lt measurable_const measurable_snd.fst)
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ae_offset (A.ae_mem_n n))] with u hu ho
    exact cross_outer_angle (by linarith [hp.p_gt]) ht hd hu ho
  have hsum : IntegralBound F ((B+D*C) * E (eta p γ s) t x v * W p t x v)
      (μ.restrict T + μ.restrict S) := by
    refine ⟨hT.integrable.add_measure hS.integrable, ?_⟩
    rw [integral_add_measure hT.integrable hS.integrable]
    exact (add_le_add hT.le hS.le).trans_eq (by ring)
  exact hsum.mono_measure hn ((Measure.restrict_mono (cross_compl_subset hδ' d x v)
    le_rfl).trans (Measure.restrict_union_le _ _))

end Boltzmann
