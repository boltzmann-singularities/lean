module

public import BoltzmannSoft.ChallengeStatement.Main
public import BoltzmannSoft.Angular.Cosine

/-!
# Theorem 1 for angular kernels given almost everywhere

In §1.1, `eq:be` (1.1), only the Lebesgue class of the density on
[−1,1] is relevant. Normalisation already entails integrability on
that interval. We take a nonnegative Borel representative for the
construction. The uniform law of the scattering cosine and Fubini
transfer absolute integrability and the gain back to the supplied
density, including for competitors with no extra measurability.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter BoltzmannSoftChallenge
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- The law of the scattering cosine for a fixed unit axis. -/
theorem scattering_cosine_map {e : Vel} (he : ‖e‖ = 1) :
    scattering.map (fun σ : Dir => ⟪e, σ.val⟫) =
      ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1) := by
  refine Measure.ext_of_lintegral _ (fun F hF => ?_)
  have hm : Measurable (fun σ : Dir => ⟪e, σ.val⟫) := by fun_prop
  rw [lintegral_map hF hm, lintegral_scattering_inner he hF, lintegral_smul_measure,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rfl

/-- Pulling a null set of cosines back to collision space gives a null
set at every test velocity. The diagonal is removed only in the proof. -/
theorem collision_cosine_quasiMeasurePreserving (v : Vel) :
    QuasiMeasurePreserving
      (fun z : Scatter => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫)
      scatteringMeasure (volume.restrict (Icc (-1 : ℝ) 1)) := by
  refine Isotropy.collision_cosine_quasiMeasurePreserving (ν := scattering) ?_ v
  intro e he
  rw [scattering_cosine_map he]
  exact Measure.smul_absolutelyContinuous

/-- Changing an angular kernel on a null set leaves the raw gain
integrand unchanged almost everywhere for any velocity slice. -/
theorem gainFactor_congr {b b' : ℝ → ℝ}
    (hb : b =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] b') (γ : ℝ) (g : Vel → ℝ) (v : Vel) :
    gainFactor γ b g v =ᵐ[scatteringMeasure] gainFactor γ b' g v := by
  filter_upwards [(collision_cosine_quasiMeasurePreserving v).ae_eq_comp hb] with z hz
  dsimp only [Function.comp_apply] at hz
  dsimp only [gainFactor]
  rw [hz]

/-- All conditions in Theorem 1, including uniqueness against the
original class of competitors, depend only on the Lebesgue class of b. -/
theorem solutionOn_angular_congr {b b' : ℝ → ℝ}
    (hb : b =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] b') (γ d T : ℝ) (f : Density) :
    SolutionOn γ d T b f ↔ SolutionOn γ d T b' f := by
  have hG : gainAt γ b = gainAt γ b' :=
    funext fun g => funext fun v => integral_congr_ae (gainFactor_congr hb γ g v)
  have hI : FiniteCollision γ b = FiniteCollision γ b' :=
    funext fun g => funext fun v =>
      propext (and_congr (integrable_congr (gainFactor_congr hb γ g v)) Iff.rfl)
  simp only [SolutionOn, ConservativeMild, MildCompetitor, MildLine, collisionAt, hG, hI]

/-- A nonnegative normalised density given almost everywhere on the
cosine interval has a globally nonnegative Borel representative. -/
theorem angular_representative {b : ℝ → ℝ}
    (hn : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), 0 ≤ b μ)
    (hb : (∫ μ in Icc (-1 : ℝ) 1, b μ) = 2) :
    ∃ b' : ℝ → ℝ, Measurable b' ∧ (∀ μ, 0 ≤ b' μ) ∧
      (∫ μ in Icc (-1 : ℝ) 1, b' μ) = 2 ∧ b =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] b' := by
  have hm := (Integrable.of_integral_ne_zero (hb.trans_ne (by norm_num))).aemeasurable
  let b' := fun μ => max 0 (hm.mk b μ)
  have he : b =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] b' := by
    filter_upwards [hn, hm.ae_eq_mk] with μ hμ hμ'
    rw [show b' μ = max 0 (hm.mk b μ) from rfl, ← hμ', max_eq_right hμ]
  exact ⟨b', measurable_const.max hm.measurable_mk, fun _ => le_max_left _ _,
    (integral_congr_ae he.symm).trans hb, he⟩

/-- Theorem 1 with nonnegativity required only almost everywhere on
[−1,1]. The angular normalisation implies Lebesgue measurability there. -/
theorem challenge_statement_ae (γ : ℝ) (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (hT : 1 < T) :
    0 < amplitude γ T ∧
    (-2 < γ → ∀ U : ℝ, amplitude γ T = amplitude γ U) ∧
    ∀ b : ℝ → ℝ, (∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), 0 ≤ b μ) →
    (∫ μ in Icc (-1 : ℝ) 1, b μ) = 2 → ∀ d : ℝ, 0 < d → d ≤ amplitude γ T →
      (∀ x v, 0 < initialDatum γ d x v) ∧
      AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      ∃ f : Density, SolutionOn γ d T b f := by
  obtain ⟨hε, hg, h⟩ := challenge_statement γ hγ hneg T hT
  refine ⟨hε, hg, fun b hn hb d hd hs => ?_⟩
  obtain ⟨b', hm', hn', hb', he⟩ := angular_representative hn hb
  obtain ⟨hp, ha, hi, f, hf⟩ := h b' hm' hn' hb' d hd hs
  exact ⟨hp, ha, hi, f, (solutionOn_angular_congr he γ d T f).mpr hf⟩

end BoltzmannSoft
