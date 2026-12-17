module

public import Landau.Galerkin.TorusLimit
public import Landau.Galerkin.Characters

/-!
# Completeness of the Fourier projectors on the phase box

For the periodic approximation of §3.1, the cube and the unit torus
agree up to a volume factor and a null set of faces. After this change
of variables the real projector is represented exactly by the complex
Fourier partial sum. The integrated squared error therefore tends to zero
for every continuous input, including inputs with different values on
opposite faces.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ComplexConjugate

namespace Landau.Galerkin

/-- The coordinate circle measure for Parseval on the product torus. -/
local instance completenessCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace Cube

variable (c : Cube) {u : Phase → ℝ} {g : UnitAddTorus Direction → ℂ}

/-- The coefficient including its volume factor is the ordinary Fourier
coefficient on the normalised torus. -/
theorem torus_coefficient (he : ∀ᵐ q ∂volume.restrict c.region,
    g (c.toTorus q) = (u q : ℂ)) (k : Lattice) :
    (volume.real c.region : ℂ)⁻¹ * (∫ q in c.region, conj (c.character k q) * (u q : ℂ)) =
      mFourierCoeff g k := by
  have h : (∫ q in c.region, conj (c.character k q) * (u q : ℂ)) =
      (volume.real c.region : ℂ) * mFourierCoeff g k := by
    refine (integral_congr_ae ?_).trans (c.integral_torus (fun x => mFourier (-k) x • g x))
    filter_upwards [he] with q hq
    simp only [character, mFourier_neg, smul_eq_mul, hq]
  rw [h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr c.volume_ne_zero)]

/-- The complexification of the real Fourier projection is the pullback
of the corresponding torus sum at every phase point. -/
theorem projection_eq_torusSum (hu : Continuous u)
    (he : ∀ᵐ q ∂volume.restrict c.region, g (c.toTorus q) = (u q : ℂ)) (N : ℕ) (q : Phase) :
    ((c.fourier N).apply u q : ℂ) = torusSum N g (c.toTorus q) := by
  rw [c.complex_apply N hu, torusSum]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (· * c.character k q) (c.torus_coefficient he k)

/-- Exact relation between the integral of the squared projection error
on the cube and the same integral on the unit torus. -/
theorem projection_error_eq (hu : Continuous u)
    (he : ∀ᵐ q ∂volume.restrict c.region, g (c.toTorus q) = (u q : ℂ)) (N : ℕ) :
    (∫ q in c.region, ((c.fourier N).apply u q - u q) ^ 2) =
      volume.real c.region * ∫ x : UnitAddTorus Direction, ‖torusSum N g x - g x‖ ^ 2 := by
  refine (integral_congr_ae ?_).trans (c.integral_torus_real (fun x => ‖torusSum N g x - g x‖ ^ 2))
  filter_upwards [he] with q hq
  simp only [← c.projection_eq_torusSum hu he N, hq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

end Cube

/-- For every continuous datum the Fourier projections in §3.1 converge
to it in L² over the chosen phase cube. -/
theorem projection_tendsto (c : Cube) (u : Phase → ℝ) (hu : Continuous u) :
    Tendsto (fun n => ∫ x in c.region, ((c.fourier n).apply u x - u x) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨g,hg,he⟩ := c.exists_torus_rep u hu
  simp only [c.projection_error_eq hu he]
  simpa only [mul_zero] using (torusSum_tendsto hg).const_mul (volume.real c.region)

end Landau.Galerkin
