module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Construction.SmallJump
public import Boltzmann.Geometry.LargeNoncutoff

/-!
# Small and large jumps on the fixed product space

Section 4, (4.7) `eq:principal` and (4.8) `eq:cross`. We transfer the moment
bounds of §3 to the translated variables used by the dissipative form. All
integrals of nonnegative quantities remain meaningful before finiteness is
proved, uniformly in the angular cutoff.

Main declarations
* `smallSamples_bound`
* `largeSamples_sum_bound`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Filter Geometry Fixed
open scoped ENNReal

variable {p γ s σ δ t : ℝ} {μ : Measure ℝ} {x v : Vel}

/-- The sampled azimuth has unit length for almost every ball sample. -/
theorem ae_tangentDir_norm (w : Vel) : ∀ᵐ y ∂ballLaw, ‖tangentDir w y‖ = 1 := by
  have h : ∀ᵐ ξ ∂azimuth w, ‖ξ‖ = 1 := (ae_azimuth w).mono fun _ h => h.1
  exact (ae_map_iff (measurable_tangentDir_left w).aemeasurable
    (p := fun ξ => ‖ξ‖ = 1) (measurableSet_eq_fun (by fun_prop) measurable_const)).mp h

/-- The jump length on the full fixed product space. -/
theorem ae_offset [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ u ∂sampleLaw μ, ‖offset u‖ = ‖u.1‖ * u.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_offset.norm
    (measurable_fst.norm.mul measurable_snd.fst))).mpr
  filter_upwards with w
  have hm : Measurable (fun a : ℝ × Vel => offset (w, a)) :=
    measurable_offset.comp (measurable_const.prodMk measurable_id)
  have hmul : Measurable (fun a : ℝ × Vel => ‖w‖ * a.1) := by fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.norm hmul)).mpr
  filter_upwards [hμ] with ρ hρ
  filter_upwards [ae_tangentDir_norm w] with y hy
  simp only [offset, norm_smul, hy, mul_one, Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg w) hρ.1.le)]

/-- Fubini and translation of the partner variable. -/
theorem lintegral_sampleLaw [IsFiniteMeasure μ] {F : Sample → ℝ≥0∞}
    (hm : Measurable F) (v : Vel) :
    (∫⁻ u, F u ∂sampleLaw μ) =
      ∫⁻ z : Vel, ∫⁻ ρ, ∫⁻ y, F (z-v,ρ,y) ∂ballLaw ∂μ := by
  rw [sampleLaw, lintegral_prod _ hm.aemeasurable, ← lintegral_add_left_eq_self
    (fun z : Vel => ∫⁻ ρ, ∫⁻ y, F (z-v,ρ,y) ∂ballLaw ∂μ) v]
  simp only [add_sub_cancel_left]
  apply lintegral_congr
  intro w
  exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Reduction of an angular moment to the partner and angle alone. -/
theorem lintegral_smallSamples [IsFiniteMeasure μ] {F : Vel → ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) (δ : ℝ) (x v : Vel) :
    (∫⁻ u in smallSamples δ x v, F (v + u.1) u.2.1 ∂sampleLaw μ) =
      ∫⁻ z, ∫⁻ ρ in smallAngles δ x v z, F z ρ ∂μ := by
  have hm' : Measurable (fun u : Sample => F (v + u.1) u.2.1) := hm.comp
    (show Measurable (fun u : Sample => (v + u.1, u.2.1)) by fun_prop)
  have hS := measurableSet_smallSamples δ x v
  rw [← lintegral_indicator hS, lintegral_sampleLaw (hm'.indicator hS) v]
  apply lintegral_congr
  intro z
  rw [← lintegral_indicator (measurableSet_smallAngles _ _ _ _)]
  apply lintegral_congr
  intro ρ
  by_cases h : ρ ∈ smallAngles δ x v z
  · have h' (y : Vel) : (z-v,ρ,y) ∈ smallSamples δ x v := h
    simp only [indicator_of_mem (h' _), indicator_of_mem h, add_sub_cancel, lintegral_const,
      measure_univ, mul_one]
  · have h' (y : Vel) : (z-v,ρ,y) ∉ smallSamples δ x v := h
    simp only [indicator_of_notMem (h' _), indicator_of_notMem h, lintegral_zero]

/-- Every angular moment dominated by the ordinary integrand can be
integrated in the relative partner. -/
theorem smallSamples_estimate [IsFiniteMeasure μ] (hp : Parameters p γ s true)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) {K : ℝ} (hK : 0 ≤ K)
    {F : Vel → ℝ → ℝ} (hm : Measurable (Function.uncurry F)) (hn : ∀ z ρ, 0 ≤ F z ρ)
    (hb : ∀ z, IntegralBound (F z) (K *
      (1 + (‖z-v‖ / L x v) ^ (2 * sigma p γ s true))) (μ.restrict (smallAngles δ x v z))) :
    (∫⁻ u in smallSamples δ x v, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v+u.1) * F (v+u.1) u.2.1) ∂sampleLaw μ) ≤
    ENNReal.ofReal (K * (ordinaryCoeff p γ (sigma p γ s true) (eta p γ s) (ell p γ s) *
      E (eta p γ s) t x v)) := by
  let H := fun z ρ => ENNReal.ofReal (‖z-v‖ ^ γ * W p t x z * F z ρ)
  have hm' : Measurable (Function.uncurry H) := by
    have h : Measurable (fun y : Vel × ℝ => ‖y.1-v‖ ^ γ * W p t x y.1) := by
      unfold W Boltzmann.H Y bracket
      fun_prop
    exact (h.mul hm).ennreal_ofReal
  have h₀ := lintegral_smallSamples (μ := μ) hm' δ x v
  simp only [H, add_sub_cancel_left] at h₀
  rw [h₀]
  have h := ordinary_estimate hp ht (fun _ => ht') x v
  refine le_trans ?_ (lintegral_ofReal_le_bound (h.const_mul hK)
    (fun z => mul_nonneg hK (ordinary_nonneg _ _ _ _ _ _ _ z)) (Eventually.of_forall fun _ => le_rfl))
  apply lintegral_mono
  intro z
  have hV := bracket_pos v
  have hL := L_pos x v
  have hW := W_pos p t x z
  have hC : 0 ≤ ‖z-v‖ ^ γ * W p t x z := by positivity
  apply lintegral_ofReal_le_bound (((hb z).const_mul hC).trans ?_)
    (fun ρ => mul_nonneg hC (hn z ρ)) (Eventually.of_forall fun _ => le_rfl)
  have hA : 1 ≤ (1 + ‖z-v‖ / bracket v) ^ ell p γ s :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  dsimp only [ordinary]
  refine (le_mul_of_one_le_right (by positivity) hA).trans_eq ?_
  ring

/-- The angular exponent used throughout the noncutoff estimates. -/
theorem s_le_sigma (hp : Parameters p γ s true) : s ≤ sigma p γ s true := by
  by_cases hs : s = 0
  · exact hs.trans_le hp.sigma_nonneg
  simp [sigma, hs]

/-- Both angular moments on the whole L/16 ball, uniformly in n. -/
theorem smallSamples_bound (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    (∫⁻ u in smallSamples (1/16) x v, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v+u.1) * (u.2.1 ^ 2 + (‖u.1‖ / L x v * u.2.1) ^ 2))
        ∂sampleLaw (A.μn n)) ≤ ENNReal.ofReal (C * E (eta p γ s) t x v) := by
  obtain ⟨K,hK,hb⟩ := smallAngles_moments A (s_le_sigma hp) hp.sigma_lt_one
    (show (0 : ℝ) < 1/16 by norm_num)
  let D := ordinaryCoeff p γ (sigma p γ s true) (eta p γ s) (ell p γ s)
  have hD : 0 ≤ D := ordinaryCoeff_nonneg _ _ _ _ _
  refine ⟨1+K*D, by positivity, fun n t ht ht' x v => ?_⟩
  have hm : Measurable (Function.uncurry (fun z ρ => ρ ^ 2 + (‖z-v‖ / L x v * ρ) ^ 2)) := by
    unfold Function.uncurry
    fun_prop
  have h := smallSamples_estimate hp ht ht' hK.le hm
    (fun _ _ => by positivity) (hb (A.μn_le n) x v)
  simp only [add_sub_cancel_left] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans (one_le_E _ _ _ _))))

/-- Absolute gain plus loss in translated variables equals the same
large-jump expression in the original azimuth law. -/
theorem absoluteLarge_sampleLaw [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (δ p γ t : ℝ) (x v : Vel) :
    (∫⁻ u in (smallSamples δ x v)ᶜ, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v+u.1) * (W p t x v + W p t x (v+offset u)))
        ∂sampleLaw μ) =
      absoluteLarge μ δ (1/2) γ (W p t x) (W p t x) x v := by
  let F := fun u : Sample => ENNReal.ofReal (‖u.1‖ ^ γ * W p t x (v+u.1) *
    (W p t x v + W p t x (v+offset u)))
  have hm : Measurable F := by
    have ho := measurable_offset
    unfold F W H Y bracket
    fun_prop
  have hS := (measurableSet_smallSamples δ x v).compl
  rw [← lintegral_indicator hS, lintegral_sampleLaw (hm.indicator hS) v]
  apply lintegral_congr
  intro z
  apply lintegral_congr_ae
  filter_upwards [hμ] with ρ hρ
  by_cases hq : δ * L x v < ‖z-v‖ * ρ
  · have hs (y : Vel) : (z-v,ρ,y) ∈ (smallSamples δ x v)ᶜ := fun h => hq.not_ge h.2
    simp only [indicator_of_mem (hs _), ite_eq_left hq]
    have hme : Measurable (fun ω => ENNReal.ofReal
        (absolutePair (1/2) γ (W p t x) (W p t x) v z ρ ω)) := by
      unfold absolutePair W H Y bracket jump
      fun_prop
    rw [azimuth, lintegral_map hme (measurable_tangentDir_left _)]
    apply lintegral_congr
    intro y
    simp only [F, offset, absolutePair, jump, add_sub_cancel]
    congr 1
    ring
  · have hs (y : Vel) : (z-v,ρ,y) ∉ (smallSamples δ x v)ᶜ :=
      notMem_compl_iff.mpr ⟨hρ.1, le_of_not_gt hq⟩
    simp only [indicator_of_notMem (hs _), ite_eq_right hq, lintegral_zero]

/-- Complementary angular integral of the sum of loss and gain weights. -/
theorem largeSamples_sum_bound (hp : Parameters p γ s true) (A : AngularLaw s true)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    (∫⁻ u in (smallSamples δ x v)ᶜ, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v+u.1) * (W p t x v + W p t x (v+offset u)))
        ∂sampleLaw (A.μn n)) ≤ ENNReal.ofReal (C * E (eta p γ s) t x v * W p t x v) := by
  obtain ⟨C,hC,h⟩ := large_noncutoff hp A hδ
  refine ⟨C,hC,fun n t ht ht' x v => ?_⟩
  rw [absoluteLarge_sampleLaw (A.ae_mem_n n)]
  have hv : VelocityBound p 0 t x 1 (W p t x) :=
    ⟨zero_le_one, fun z => (W_pos _ _ _ _).le, fun z => by simp⟩
  have hb := absoluteLarge_le (A.ae_mem_n n) hv hv (l := ell p γ s) (Nat.zero_le _)
    (show (0 : ℝ) ≤ 1/2 by norm_num) δ γ v
  have hh := (large_mono (A.μn_le n) δ p γ (ell p γ s) t x v).trans (h t ht (fun _ => ht') x v)
  refine hb.trans ((mul_le_mul_right hh _).trans_eq ?_)
  norm_num [bilinearScale]
  rw [← ENNReal.ofReal_mul (W_pos _ _ _ _).le, mul_comm (W p t x v)]

/-- The complementary gain term alone. -/
theorem largeSamples_bound (hp : Parameters p γ s true) (A : AngularLaw s true)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v,
    (∫⁻ u in (smallSamples δ x v)ᶜ, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v+u.1) * W p t x (v+offset u))
        ∂sampleLaw (A.μn n)) ≤ ENNReal.ofReal (C * E (eta p γ s) t x v * W p t x v) := by
  obtain ⟨C,hC,h⟩ := largeSamples_sum_bound hp A hδ
  refine ⟨C,hC,fun n t ht ht' x v => ?_⟩
  refine le_trans ?_ (h n t ht ht' x v)
  apply lintegral_mono
  intro u
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (W_pos _ _ _ _).le)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (W_pos _ _ _ _).le))

end Boltzmann
