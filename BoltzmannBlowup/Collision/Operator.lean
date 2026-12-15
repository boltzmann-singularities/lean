module

public import BoltzmannBlowup.Collision.OriginBound

/-!
# The gain on arbitrary velocity slices in (1.1)

Section 1.1, `eq:boltzmann` (1.1). `gainTerm` and `gain` integrate over
the product of partner velocity and normalised angular measure. Theorems
`gain_origin` and `gain_nonneg` give the central value and the sign.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup

/-- The partner and angle product measure is s-finite, as needed for Fubini. -/
instance collision_sfinite : SFinite collisionMeasure := by
  change SFinite ((volume : Measure Vel).prod scattering)
  infer_instance

/-- The bilinear collision integrand. -/
def gainTerm (k : Kernel) (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  ‖v - z.1‖ ^ k.γ * (g (postV v z.1 z.2.val) * h (postW v z.1 z.2.val))

/-- The bilinear gain in the paper's angular convention. -/
def gain (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ z, gainTerm k (f t x) (g t x) v z ∂collisionMeasure

/-- At the origin the bilinear gain specialises to the integral used in (1.3). -/
theorem gain_origin (k : Kernel) (f : Gas) (t : ℝ) :
    gain k f f t 0 0 = originGain k f t := by
  simp only [gain, originGain, gainTerm, gainIntegrand, speed, zero_sub, norm_neg]

/-- The gain preserves nonnegativity of both velocity slices. -/
theorem gain_nonneg (k : Kernel) {f g : Gas} {t : ℝ} {x : Vel} (v : Vel)
    (hf : ∀ u, 0 ≤ f t x u) (hg : ∀ u, 0 ≤ g t x u) :
    0 ≤ gain k f g t x v :=
  integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (hf _) (hg _))

end BoltzmannBlowup
