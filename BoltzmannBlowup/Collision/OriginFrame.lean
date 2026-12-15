module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.NormNum

/-!
# Integrating the stationary gain majorant

Fix the scattering direction σ in the collision law (1.1). Instead of first
integrating over the sphere as in (2.4), split the incoming partner velocity
into its component parallel to σ and its orthogonal projection. The weight
below has an integrable factor in dimension one and another in dimension
two. Their product has the same integral in every direction.

§2.6, the gain estimate for `eq:sing` (1.3). Main declarations `frameWeight_nonneg`,
`exists_frame` and `frame_integrals`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Submodule

namespace BoltzmannBlowup

/-- Separable majorant in the line and plane determined by the unit vector σ. -/
def frameWeight (σ : Metric.sphere (0 : Vel) 1) (w : Vel) : ℝ :=
  (1 + ‖inner ℝ σ.val w‖ ^ 2) ^ ((-2 : ℝ) / 2) *
    (1 + ‖w - (inner ℝ σ.val w) • σ.val‖ ^ 2) ^ ((-3 : ℝ) / 2)

/-- The weight can be integrated directly when bounding the absolute gain. -/
theorem frameWeight_nonneg (σ : Metric.sphere (0 : Vel) 1) (w : Vel) :
    0 ≤ frameWeight σ w := by
  unfold frameWeight
  positivity

/-- Volume-preserving coordinates given by the components along and
perpendicular to a fixed unit vector. -/
theorem exists_frame (σ : Metric.sphere (0 : Vel) 1) :
    ∃ e : Vel ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2), MeasurePreserving e ∧
      ∀ w : Vel, ‖(e w).1‖ = ‖inner ℝ σ.val w‖ ∧
        ‖(e w).2‖ = ‖w - (inner ℝ σ.val w) • σ.val‖ := by
  let P := EuclideanSpace ℝ (Fin 2)
  have hu : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hn : σ.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let K : Submodule ℝ Vel := ℝ ∙ σ.val
  let l : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton σ.val hu
  let _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  let p : ↥Kᗮ ≃ₗᵢ[ℝ] P :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hn).repr
  let e : Vel ≃ᵐ ℝ × P :=
    K.orthogonalDecomposition.toMeasurableEquiv.trans
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).symm.trans
        (MeasurableEquiv.prodCongr l.symm.toMeasurableEquiv p.toMeasurableEquiv))
  have he : MeasurePreserving e :=
    K.orthogonalDecomposition.measurePreserving.trans
      ((WithLp.volume_preserving_ofLp K Kᗮ).trans
        (l.symm.measurePreserving.prod p.measurePreserving))
  refine ⟨e, he, ?_⟩
  intro w
  have hp : K.starProjection w = (inner ℝ σ.val w) • σ.val :=
    Submodule.starProjection_unit_singleton ℝ hu w
  have h₁ : ‖(e w).1‖ = ‖inner ℝ σ.val w‖ := by
    change ‖l.symm (WithLp.ofLp (K.orthogonalDecomposition w)).1‖ = _
    rw [l.symm.norm_map, K.orthogonalDecomposition_apply]
    change ‖K.starProjection w‖ = _
    rw [hp, norm_smul, hu, mul_one]
  have h₂ : ‖(e w).2‖ = ‖w - (inner ℝ σ.val w) • σ.val‖ := by
    change ‖p (WithLp.ofLp (K.orthogonalDecomposition w)).2‖ = _
    rw [p.norm_map, K.orthogonalDecomposition_apply]
    change ‖Kᗮ.starProjection w‖ = _
    rw [K.starProjection_orthogonal_val, hp]
  exact ⟨h₁, h₂⟩

/-- Uniform integrability of the majorant at fixed scattering direction.
Each integral is the same finite real number by a volume-preserving
orthogonal change of coordinates. -/
theorem frame_integrals :
    ∃ C : ℝ, ∀ σ, Integrable (frameWeight σ) ∧ (∫ w, frameWeight σ w) = C := by
  let P := EuclideanSpace ℝ (Fin 2)
  let a (x : ℝ) := (1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2)
  let b (y : P) := (1 + ‖y‖ ^ 2) ^ ((-3 : ℝ) / 2)
  let F (p : ℝ × P) := a p.1 * b p.2
  have ha : Integrable a :=
    integrable_rpow_neg_one_add_norm_sq (r := 2) (by norm_num)
  have hb : Integrable b :=
    integrable_rpow_neg_one_add_norm_sq (r := 3) (by norm_num [P])
  have hF : Integrable F := ha.mul_prod hb
  refine ⟨∫ p, F p, ?_⟩
  intro σ
  obtain ⟨e, he, h⟩ := exists_frame σ
  have eq : frameWeight σ = F ∘ e := by
    funext w
    obtain ⟨h₁, h₂⟩ := h w
    simp only [Function.comp_apply, F, a, b, h₁, h₂, frameWeight]
  rw [eq]
  exact ⟨he.integrable_comp_of_integrable hF, he.integral_comp' F⟩

end BoltzmannBlowup
