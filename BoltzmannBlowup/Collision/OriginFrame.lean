module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.NormNum

/-!
# Coordinates along a scattering direction

The line and its orthogonal plane give volume-preserving coordinates
for the cylindrical estimates and the angular integration in §4 (`sec:gain`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Submodule

namespace BoltzmannBlowup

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

end BoltzmannBlowup
