module

public import Boltzmann.Construction.Compression
public import Boltzmann.Construction.Masks

/-!
# The small factor in the cross term

In (4.8) `eq:cross`, shrinking the velocity ball to δL produces δ^(2−2σ) from the
second moment of the jump. The purely angular quadratic error is bounded on the
full ball. The estimates remain uniform in the regularisation.

Main declarations
* `angular_moment`
* `cross_moment`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Fixed Filter

namespace Geometry.IntegralBound

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f g : α → ℝ} {C : ℝ}

/-- Turn a finite estimate on a nonnegative integral into absolute
convergence and the corresponding real inequality. -/
theorem of_lintegral (hm : Measurable f) (h₀ : ∀ a, 0 ≤ f a) (hC : 0 ≤ C)
    (h : (∫⁻ a, ENNReal.ofReal (f a) ∂μ) ≤ ENNReal.ofReal C) : IntegralBound f C μ := by
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall h₀
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hn]

/-- Transfer a nonnegative integral estimate to a smaller measure. -/
theorem mono_measure (h : IntegralBound f C μ) (h₀ : ∀ a, 0 ≤ f a) (hle : ν ≤ μ) :
    IntegralBound f C ν :=
  ⟨h.integrable.mono_measure hle,
    (integral_mono_measure hle (Eventually.of_forall h₀) h.integrable).trans h.le⟩

/-- Dominate the integrand almost everywhere. -/
theorem mono_ae (h : IntegralBound f C μ) (hm : Measurable g) (h₀ : ∀ a, 0 ≤ g a)
    (hle : ∀ᵐ a ∂μ, g a ≤ f a) : IntegralBound g C μ := by
  have hi : Integrable g μ := h.integrable.mono' hm.aestronglyMeasurable (hle.mono fun a ha => by
    rwa [Real.norm_of_nonneg (h₀ a)])
  exact ⟨hi, (integral_mono_ae hi h.integrable hle).trans h.le⟩

end Geometry.IntegralBound

variable {p γ s δ d t : ℝ} {x v : Vel}

/-- The positive power gained by shrinking the velocity ball. -/
def crossPower (p γ s : ℝ) : ℝ := 2 - 2 * sigma p γ s true

/-- Positivity of the exponent permits absorption at each order. -/
theorem crossPower_pos (hp : Parameters p γ s true) : 0 < crossPower p γ s := by
  unfold crossPower
  linarith [hp.sigma_lt_one]

/-- Shrinking the small-jump region still puts it inside the principal ball. -/
theorem smallSamples_subset (hδ : δ ≤ 1/16) (x v : Vel) :
    smallSamples δ x v ⊆ smallSamples (1/16) x v := fun _ hu =>
  ⟨hu.1, hu.2.trans (mul_le_mul_of_nonneg_right hδ (L_pos _ _).le)⟩

/-- Angular part of the error on the principal ball. -/
theorem angular_moment (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    IntegralBound (fun u => ‖u.1‖ ^ γ * W p t x (v+u.1) * u.2.1 ^ 2)
      (C * E (eta p γ s) t x v)
      ((sampleLaw (A.μn n)).restrict (smallSamples (1/16) x v)) := by
  obtain ⟨C,hC,h⟩ := smallSamples_bound hp A
  refine ⟨C,hC,fun n t ht ht' x v => IntegralBound.of_lintegral ?_ ?_
    (mul_nonneg hC.le (zero_le_one.trans (one_le_E _ _ _ _))) ?_⟩
  · unfold W H Y bracket
    fun_prop
  · intro u
    have hw := W_pos p t x (v+u.1)
    positivity
  · refine le_trans (lintegral_mono ?_) (h n t ht ht' x v)
    intro u
    have hw := W_pos p t x (v+u.1)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))

/-- Uniform bound for the normalised jump squared on the smaller region. -/
theorem cross_moment (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ d, ∀ n : ℕ, 0 < n →
    ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    IntegralBound (fun u => radialApprox γ n ‖u.1‖ * W p t x (v+u.1) *
      (‖offset u‖ / L x v) ^ 2)
      (C * δ ^ crossPower p γ s * E (eta p γ s) t x v)
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) := by
  obtain ⟨B, hB, h⟩ := A.small (s_le_sigma hp) hp.sigma_lt_one
  let D := ordinaryCoeff p γ (sigma p γ s true) (eta p γ s) (ell p γ s)
  have hD : 0 ≤ D := ordinaryCoeff_nonneg _ _ _ _ _
  refine ⟨1+B*D, by positivity, fun {δ} hδ d n hn t ht ht' x v => ?_⟩
  have hL := L_pos x v
  have he := zero_le_one.trans (one_le_E (eta p γ s) t x v)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let F := fun z ρ => (‖z-v‖ / L x v * ρ) ^ 2
  have hm : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hK : 0 ≤ B * δ ^ crossPower p γ s := by positivity
  have hb (z : Vel) : IntegralBound (F z) (B * δ ^ crossPower p γ s *
      (1 + (‖z-v‖ / L x v) ^ (2 * sigma p γ s true)))
      ((A.μn n).restrict (smallAngles δ x v z)) := by
    have hi := A.integrable_sq.mono_measure ((Measure.restrict_le_self (μ := A.μn n)
      (s := smallAngles δ x v z)).trans (A.μn_le n))
    refine ⟨?_, (h (A.μn_le n) (a := ‖z-v‖ / L x v) (by positivity) hδ _ ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK)⟩
    · simpa only [F,mul_pow] using hi.const_mul ((‖z-v‖ / L x v) ^ 2)
    · intro ρ hρ
      rw [div_mul_eq_mul_div]
      exact ⟨hρ.1, (div_le_iff₀ hL).mpr hρ.2⟩
  have hs := smallSamples_estimate hp ht ht' hK hm (fun _ _ => sq_nonneg _) hb
  simp only [F, add_sub_cancel_left] at hs
  refine IntegralBound.of_lintegral ?_ ?_ (by positivity) ?_
  · have ho := measurable_offset
    have ha : Measurable (radialApprox γ n) := measurable_radialWord γ n 0
    unfold W H Y bracket
    fun_prop
  · intro u
    exact mul_nonneg (mul_nonneg (radialApprox_nonneg γ hn' (norm_nonneg _))
      (W_pos _ _ _ _).le) (sq_nonneg _)
  · refine le_trans ?_ (hs.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' (Measure.restrict_mono
        (inter_subset_left (s := smallSamples δ x v)) le_rfl) (fun _ => le_rfl))
      filter_upwards [ae_restrict_of_ae (ae_offset (A.ae_mem_n n))] with u hu
      rw [hu, div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (radialApprox_le γ hn' (norm_nonneg _))
          (W_pos _ _ _ _).le) (sq_nonneg _))
    · change B * δ ^ crossPower p γ s * (D * _) ≤ _
      rw [show B * δ ^ crossPower p γ s * (D * E (eta p γ s) t x v) =
        (B*D) * δ ^ crossPower p γ s * E (eta p γ s) t x v by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) he

end Boltzmann
