module

public import Boltzmann.Angular.Area.Folded
public import Boltzmann.Angular.Representative

/-!
# Exchange of the outgoing velocities

In §1, before the angular hypotheses for `eq:boltz` (1.1), the paper
folds a cross section onto the forward hemisphere. For any even
nonnegative observable, this folding leaves the angular integral
unchanged, including when the integral is infinite. Applying the
identity to the two signs of the jump also covers every symmetric
angular truncation.

See `Area.lintegral_symmetrised` and `AngularLaw.lintegral_original`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter
open scoped ENNReal Real RealInnerProductSpace

/-- Antipodal directions exchange the two outgoing velocities. -/
theorem exchange_post (v w z : Vel) :
    postV v w (-z) = postW v w z ∧ postW v w (-z) = postV v w z := by
  simp [postV, postW, smul_neg, sub_eq_add_neg]

/-- In the quadratic collision the jump is an even function of the outgoing direction. -/
theorem even_scattering_jump (f : Vel → ℝ) (v w : Vel) :
    Function.Even (fun z => f (postW v w z) * f (postV v w z) - f w * f v) := by
  intro z
  simp only [(exchange_post v w z).1, (exchange_post v w z).2,
    mul_comm (f (postV v w z))]

namespace Area

/-- The replacement of the original cross section on 0 < θ ≤ π/2. -/
def symmetrised (b : ℝ → ℝ) (c : ℝ) : ℝ :=
  (Ico (0 : ℝ) 1).indicator (fun u => b u + b (-u)) c

/-- Measurability of the replacement cross section. -/
theorem measurable_symmetrised {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (symmetrised b) :=
  (hb.add (hb.comp measurable_neg)).indicator measurableSet_Ico

variable {e : Vel} {b : ℝ → ℝ} {F : Vel → ℝ≥0∞}

/-- Directions on the equator and poles carry zero surface area. -/
theorem ae_hemispheres (he : ‖e‖ = 1) :
    ∀ᵐ z ∂azimuth 0, ⟪e,z⟫ ∈ Ioo (-1 : ℝ) 1 ∧ ⟪e,z⟫ ≠ 0 := by
  have hm : Measurable (fun z => ⟪e,z⟫) := (continuous_const.inner continuous_id).measurable
  apply (ae_map_iff hm.aemeasurable
    (p := fun c => c ∈ Ioo (-1 : ℝ) 1 ∧ c ≠ 0)
    (measurableSet_Ioo.inter (measurableSet_singleton 0).compl)).mp
  rw [map_latitude he]
  have hn : ∀ᵐ x ∂latitude, x ≠ 0 :=
    Measure.ae_smul_measure (ae_restrict_of_ae (by simp [ae_iff])) _
  exact ae_latitude_open.and hn

/-- For even observables the original and folded cross sections give
the same angular integral. The sign restriction on the original cross
section is needed only for cosines strictly between −1 and 1. -/
theorem lintegral_symmetrised (he : ‖e‖ = 1) (hb : Measurable b)
    (h₀ : ∀ c ∈ Ioo (-1 : ℝ) 1, 0 ≤ b c) (hF : Measurable F) (hf : Function.Even F) :
    (∫⁻ z, ENNReal.ofReal (b ⟪e,z.val⟫) * F z.val ∂(volume : Measure Vel).toSphere) =
      ∫⁻ z, ENNReal.ofReal (symmetrised b ⟪e,z.val⟫) * F z.val
        ∂(volume : Measure Vel).toSphere := by
  let H := fun z => ENNReal.ofReal (b ⟪e,z⟫) * F z
  let G := fun z => ENNReal.ofReal (symmetrised b ⟪e,z⟫) * F z
  have hm : Measurable (fun z => ⟪e,z⟫) := (continuous_const.inner continuous_id).measurable
  have hH : Measurable H := (hb.comp hm).ennreal_ofReal.mul hF
  have hG : Measurable G := ((measurable_symmetrised hb).comp hm).ennreal_ofReal.mul hF
  rw [← lintegral_map hH measurable_subtype_coe, ← lintegral_map hG measurable_subtype_coe,
    map_sphere_azimuth, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  let S := {z : Vel | 0 ≤ ⟪e,z⟫}
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have h₁ : Measurable (S.indicator H) := hH.indicator hS
  have h₂ : Measurable (Sᶜ.indicator H) := hH.indicator hS.compl
  have hadd : (∫⁻ z, H z ∂azimuth 0) =
      (∫⁻ z, S.indicator H z ∂azimuth 0) + ∫⁻ z, Sᶜ.indicator H z ∂azimuth 0 := by
    rw [← lintegral_add_left h₁]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hadd, ← (preserve_azimuth_neg 0).lintegral_comp h₂, ← lintegral_add_left h₁]
  apply lintegral_congr_ae
  filter_upwards [ae_hemispheres he] with z hz
  rcases lt_or_gt_of_ne hz.2 with hn | hp
  · have h : z ∉ S := hn.not_ge
    have h' : -z ∉ Sᶜ := notMem_compl_iff.mpr (show 0 ≤ ⟪e,-z⟫ by
      rw [inner_neg_right]; exact neg_nonneg.mpr hn.le)
    have hc : ⟪e,z⟫ ∉ Ico (0 : ℝ) 1 := fun h => hn.not_ge h.1
    simp only [indicator_of_notMem h, indicator_of_notMem h', zero_add, G, symmetrised,
      indicator_of_notMem hc, ENNReal.ofReal_zero, zero_mul]
  · have h : z ∈ S := hp.le
    have h' : -z ∈ Sᶜ := show ¬ 0 ≤ ⟪e,-z⟫ by
      rw [inner_neg_right]; exact (neg_neg_of_pos hp).not_ge
    have hc : ⟪e,z⟫ ∈ Ico (0 : ℝ) 1 := ⟨hp.le, hz.1.2⟩
    have hc' : -⟪e,z⟫ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    simp only [indicator_of_mem h, indicator_of_mem h', H, G, symmetrised,
      indicator_of_mem hc, inner_neg_right, hf z, ENNReal.ofReal_add (h₀ _ hz.1) (h₀ _ hc'),
      add_mul]

end Area

namespace AngularLaw
open Area

variable {s : ℝ} {N : Bool} (A : AngularLaw s N) {e : Vel} {b : ℝ → ℝ}

/-- Reconstruction agrees almost everywhere with the stated hemisphere
replacement. This applies to any Borel representative of the angular density. -/
theorem ae_folded_eq_symmetrised
    (hβ : ∀ᵐ θ ∂angleVolume,
      A.β θ = 2 * π * (b (Real.cos θ) + b (-Real.cos θ)) * Real.sin θ) :
    ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) π), A.folded (Real.cos θ) =
      symmetrised b (Real.cos θ) := by
  have he := (ae_restrict_iff' measurableSet_Ioc).mp hβ
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae he] with θ hθ h
  by_cases hc : Real.cos θ ∈ Ico (0 : ℝ) 1
  · have h₀ : -1 < Real.cos θ := lt_of_lt_of_le (by norm_num) hc.1
    have hθ₁ := Real.arccos_pos.mpr hc.2
    have hθ₂ := Real.arccos_le_pi_div_two.mpr hc.1
    have hθ₃ := Real.arccos_lt_pi.mpr h₀
    rw [Real.arccos_cos hθ.1 hθ.2] at hθ₁ hθ₂ hθ₃
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ₁ hθ₃
    rw [symmetrised, indicator_of_mem hc, folded,
      ite_eq_left (show 0 ≤ Real.cos θ ∧ Real.cos θ < 1 from hc),
      Real.arccos_cos hθ.1 hθ.2, h ⟨hθ₁, hθ₂⟩]
    field_simp
  · rw [symmetrised, indicator_of_notMem hc, folded,
      ite_eq_right (show ¬ (0 ≤ Real.cos θ ∧ Real.cos θ < 1) from hc)]

/-- The original unfolded cross section against any even nonnegative
observable, in the half-angle tangent variables of the collision integral. -/
theorem lintegral_original (he : ‖e‖ = 1) (hb : Measurable b)
    (h₀ : ∀ c ∈ Ioo (-1 : ℝ) 1, 0 ≤ b c)
    (hβ : ∀ᵐ θ ∂angleVolume,
      A.β θ = 2 * π * (b (Real.cos θ) + b (-Real.cos θ)) * Real.sin θ)
    {F : Vel → ℝ≥0∞} (hF : Measurable F) (hf : Function.Even F) :
    (∫⁻ z, ENNReal.ofReal (b ⟪e,z.val⟫) * F z.val ∂(volume : Measure Vel).toSphere) =
      ∫⁻ r, (∫⁻ ω, F (scatter e r ω) ∂azimuth e) ∂A.μ := by
  have hm : Measurable (fun z => ⟪e,z⟫) := (continuous_const.inner continuous_id).measurable
  have h₁ : Measurable (fun z => ENNReal.ofReal (symmetrised b ⟪e,z⟫) * F z) :=
    ((measurable_symmetrised hb).comp hm).ennreal_ofReal.mul hF
  have h₂ : Measurable (fun z => ENNReal.ofReal (A.folded ⟪e,z⟫) * F z) :=
    (A.measurable_folded.comp hm).ennreal_ofReal.mul hF
  rw [lintegral_symmetrised he hb h₀ hF hf, ← A.lintegral_folded he hF,
    lintegral_sphere he h₁, lintegral_sphere he h₂]
  apply lintegral_congr_ae
  filter_upwards [A.ae_folded_eq_symmetrised hβ] with θ hθ
  refine congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (2 * π * Real.sin θ) * r) ?_
  apply lintegral_congr_ae
  filter_upwards [ae_azimuth e] with ω hω
  rw [inner_polar he hω.2, hθ]

/-- Folding for the Boltzmann jump, with a measurable multiplier in
the absolute cosine. Taking an indicator for this multiplier gives
symmetric angular cutoffs. The test ψ can give either the positive or
the negative part of the jump. -/
theorem lintegral_original_jump (he : ‖e‖ = 1) (hb : Measurable b)
    (h₀ : ∀ c ∈ Ioo (-1 : ℝ) 1, 0 ≤ b c)
    (hβ : ∀ᵐ θ ∂angleVolume,
      A.β θ = 2 * π * (b (Real.cos θ) + b (-Real.cos θ)) * Real.sin θ)
    {f : Vel → ℝ} (hf : Measurable f) (v w : Vel)
    {χ ψ : ℝ → ℝ≥0∞} (hχ : Measurable χ) (hψ : Measurable ψ) :
    let F := fun z => χ |⟪e,z⟫| * ψ (f (postW v w z) * f (postV v w z) - f w * f v)
    (∫⁻ z, ENNReal.ofReal (b ⟪e,z.val⟫) * F z.val ∂(volume : Measure Vel).toSphere) =
      ∫⁻ r, (∫⁻ ω, F (scatter e r ω) ∂azimuth e) ∂A.μ := by
  intro F
  apply A.lintegral_original he hb h₀ hβ
  · unfold F postV postW
    fun_prop
  · intro z
    simp only [F, inner_neg_right, abs_neg, (exchange_post v w z).1,
      (exchange_post v w z).2, mul_comm (f (postV v w z))]

end AngularLaw
end Boltzmann
