module

public import BoltzmannBlowup.Spatial.Profile
public import BoltzmannBlowup.Profile.GaussianCutoff

/-!
# The full logarithmic estimate for spatial differences

The conclusion `LogDifference` is (2.10), `eq:difference`, uniformly for
all observing velocities in the closed unit ball. The logarithm in the
lower bound is essential for the endpoint choice of mesh in Remark 2.
The lemma `stencil_endpoint_bound` treats the three possible orders and
uses the mean value theorem in time on each family of parallel lines.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannBlowup

/-- A lower bound of order τ log(1/τ)^(1−q) on one of the two stencils
on every sufficiently small slab. The larger endpoint may depend on v. -/
def LogDifference (k : Kernel) (f : Gas) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ * profileScale C τ ≤
        max |spatialDifference k (fun j => f (1 - τ) (parallelPoint b j τ (1 - τ) v) v)|
          |spatialDifference k (fun j =>
            f (1 - τ / 2) (parallelPoint b j τ (1 - τ / 2) v) v)|

/-- Sampling the parallel lines along the time slab. -/
def movingSamples (f : Gas) (b τ : ℝ) (v : Vel) (j : ℕ) (s : ℝ) : ℝ :=
  f s (parallelPoint b j τ s v) v

/-- The mean value step in (2.10) with no loss of rate. The positive
lower bound F₀ on F can be the minimum of the terminal gas on the ball. -/
theorem stencil_endpoint_bound (k : Kernel) {u g : ℕ → ℝ → ℝ}
    {τ A B F F₀ L : ℝ} (hτ : 0 < τ) (hgap : B < A) (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    (hF₀ : 0 < F₀) (hF : F₀ ≤ F) (hL : 0 ≤ L)
    (hd : ∀ j ≤ differenceOrder k, ∀ s ∈ Icc (1 - τ) (1 - τ / 2),
      HasDerivAt (u j) (g j s) s)
    (hc : ∀ s ∈ Ioo (1 - τ) (1 - τ / 2),
      SampleControl (u 0 s) (g 0 s) F L A ((A - B) / 448))
    (ho : ∀ s ∈ Ioo (1 - τ) (1 - τ / 2), ∀ j : ℕ, 0 < j → j ≤ differenceOrder k →
      SampleControl (u j s) (g j s) F L B ((A - B) / 448)) :
    τ * (F₀ * L * (A - B) / 8) ≤
      max |spatialDifference k (fun j => u j (1 - τ))|
        |spatialDifference k (fun j => u j (1 - τ / 2))| := by
  have hδ : 0 ≤ (A - B) / 448 := by linarith only [hgap]
  have hs : (A - B) / 448 ≤ 1 / 2 := by
    linarith only [(abs_le.mp hA).2, (abs_le.mp hB).1]
  have hf := hF₀.le.trans hF
  have hcen := fun s h => sample_derivative_error hf hL hA hδ hs (hc s h)
  have hoff := fun s h j hj hj' => sample_derivative_error hf hL hB hδ hs (ho s h j hj hj')
  have htime : 1 - τ < 1 - τ / 2 := by linarith only [hτ]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hL) (sub_nonneg.mpr hgap.le)
  have h₂ := mul_nonneg hδ (mul_nonneg hf hL)
  rcases spatial_difference_cases k with ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩
  · rw [hm] at hd hoff
    rw [hΔ]
    refine le_trans ?_ (third_endpoint htime hd hcen hoff)
    linarith only [mul_le_mul_of_nonneg_right h₁ hτ.le, mul_nonneg h₂ hτ.le]
  · rw [hm] at hd hoff
    rw [hΔ]
    refine le_trans ?_ (fourth_endpoint htime hd hcen hoff)
    linarith only [mul_le_mul_of_nonneg_right h₁ hτ.le, mul_nonneg h₂ hτ.le]
  · rw [hm] at hd hoff
    rw [hΔ]
    refine le_trans ?_ (fifth_endpoint htime hd hcen hoff)
    linarith only [mul_le_mul_of_nonneg_right h₁ hτ.le]

end BoltzmannBlowup
