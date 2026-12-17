module

public import BoltzmannSoft.Data.GaussianIntegrals
public import BoltzmannSoft.Sobolev.Norm

/-!
# The spatial Fourier norm before shearing

For (1.2), `eq:datum`, the physical spatial Fourier energy in (1.4),
`eq:sob`, agrees pointwise with that of the centred Gaussian on each
velocity slice. The identity `datum_spatialEnergy_eq` transfers the
explicit estimate of §§1.2 and 1.3 to the physical coordinates in
`datum_spatial_slice_bound_of_order`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

/-- Translation of the spatial centre introduces only a unit phase. -/
theorem datum_spatialEnergy_eq (k : Kernel) (d s : ℝ) (v ξ : Vel) :
    spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v) =
      (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2 := by
  have he : (fun x : Vel => (datum k d x v : ℂ)) = fun x => shearedDatum k d v (x+v) := by
    ext x
    simp [shearedDatum]
  have ht : 𝓕 (fun x => shearedDatum k d v (x+v)) ξ =
      fourierChar ⟪v, ξ⟫ • 𝓕 (shearedDatum k d v) ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume
      (innerₗ Vel) (shearedDatum k d v) v) ξ
  simp only [spatialEnergy, spatialTransform, he, ht, Circle.smul_def, norm_smul,
    Circle.norm_coe, one_mul]

/-- Upper estimate with an explicit constant uniform for 0 ≤ s ≤ 9,
including s = 3/2 in the comparison of §1.3. -/
theorem datum_spatial_slice_bound_of_order (k : Kernel) (d : ℝ) (v : Vel)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₉ : s ≤ 9) :
    Integrable (fun ξ : Vel => spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ∧
    (∫ ξ : Vel, spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) ≤
      d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
        (profile k v ^ 2 * width k v ^ (2 * s - 3)) := by
  simp_rw [datum_spatialEnergy_eq]
  exact sheared_spatial_slice_bound_of_order k d v hs₀ hs₉

end BoltzmannSoft
