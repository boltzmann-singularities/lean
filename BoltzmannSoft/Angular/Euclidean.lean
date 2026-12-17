module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Euclidean polar coordinates

Section 2.1, `eq:shell` (2.2), and Remark 4 on dimension two. The theorem
`lintegral_polar` gives the polar decomposition with Jacobian r^(n−1) in dimension
n. The radial variable is outermost, so the angular calculation is independent of
the relative speed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannSoft.Isotropy

/-- Euclidean space for the dimension-independent angular arguments. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere in this space. -/
abbrev Direction (n : ℕ) := Metric.sphere (0 : Space n) 1

variable {n : ℕ} [NeZero n]
local notation "E" => Space n

/-- Tonelli in polar coordinates, with the radius as the outer variable. -/
theorem lintegral_polar {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂(volume : Measure E).toSphere
      ∂Measure.volumeIoiPow (n - 1) := by
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E = n by simp [Space]] at hp
  let G := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hm : Measurable G := hF.comp (by fun_prop)
  rw [← lintegral_prod_symm' G hm, ← hp.lintegral_comp hm]
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set E), F y.val ∂((volume : Measure E).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = _ := by
      refine lintegral_congr (fun y => ?_)
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h
      exact congrArg F h.symm

end BoltzmannSoft.Isotropy
