module

public import BoltzmannBlowup.Fluid.Expansion.Fixed

/-!
# Choice of scale and comparison bounds

In §2 (`sec:regular`, `eq:approx`) the cutoff is chosen after the
comparison constant. The residual bound obtained in `residual_size`
has the form \(V \varepsilon^2 + \delta a^2\), where the coefficient
\(\delta\) can be taken arbitrarily small. The corrected profile has
a separate scale-independent bound in `profile_size`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy

/-- A common bound that also absorbs the spatial embedding constant. -/
def correctionBound (H : ℝ) : ℝ := 10 * H + embedding * (count * H)

/-- Coefficients arising from the collision terms are absorbed. -/
theorem correctionBound_ge {H : ℝ} (hH : 0 ≤ H) : 10 * H ≤ correctionBound H :=
  le_add_of_nonneg_right (mul_nonneg embedding_pos.le
    (mul_nonneg (zero_le_one.trans one_le_count) hH))

/-- The cost of the velocity slice estimate is absorbed. -/
theorem correctionBound_slice {H : ℝ} (hH : 0 ≤ H) :
    embedding * (count * H) ≤ correctionBound H :=
  le_add_of_nonneg_left (by positivity)

/-- Choose the cutoff scale large enough to make the linear thermal error small. -/
theorem choose_radius (W : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : Radius, 4 * W ≤ δ * r.val ^ 2 := by
  let r : Radius := ⟨max 1 (4 * W / δ), le_max_left _ _⟩
  have hr : 4 * W / δ ≤ r.val := le_max_right _ _
  have hs : r.val ≤ r.val ^ 2 := by nlinarith only [r.property]
  exact ⟨r, by simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp (hr.trans hs)⟩

/-- The two smallness requirements for the profile are eventual at the origin. -/
theorem eventually_small {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε * H ≤ 1 := by
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Iio (1 / (H + 1)) :=
    (show ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Iio (1 / (H + 1)) from
      Iio_mem_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, hs] with ε he h
  have hε : 0 < ε := he
  have h₁ := (lt_div_iff₀ (by positivity : 0 < H + 1)).mp h
  exact ⟨hε, by nlinarith, by nlinarith⟩

/-- Both consequences of restricting the amplitude to the preparation interval. -/
theorem amplitude_small {a ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε)) :
    |a| ≤ 1 ∧ a ^ 2 ≤ ε := by
  have h : |a| ≤ Real.sqrt ε := abs_le.mpr ha
  refine ⟨h.trans (Real.sqrt_le_one.mpr hε'), ?_⟩
  simpa only [sq_abs, Real.sq_sqrt hε.le] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Cost of the approximation profile, independent of the cutoff scale. -/
theorem profile_size (B : ℝ) {a ε H : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : ε * H ≤ 1) (ha : a ^ 2 ≤ ε) :
    2 * (2 * (B + a ^ 2 * H) + ε ^ 2 * H) ≤ 4 * B + 6 := by
  have h₁ := (mul_le_mul_of_nonneg_right ha hH).trans hb
  have h₂ := (mul_le_mul_of_nonneg_right
    (show ε ^ 2 ≤ ε by nlinarith only [hε, hε']) hH).trans hb
  linarith only [h₁, h₂]

/-- Squared cost of the full remainder, separating the freely small
linear coefficient from the scale-dependent quadratic coefficient. -/
theorem residual_size {a ε H W δ : ℝ} {r : Radius}
    (hH : 0 ≤ H) (hr : 4 * W ≤ δ * r.val ^ 2) (ha : a ^ 2 ≤ ε) :
    2 * (2 * ((a / r.val) ^ 2 * W + (a ^ 2) ^ 2 * H) + ε ^ 2 * H) ≤
      correctionBound H * ε ^ 2 + δ * a ^ 2 := by
  have h₁ : 4 * ((a / r.val) ^ 2 * W) ≤ δ * a ^ 2 := by
    have hp := radius_pos r
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg a)]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ha 2) hH
  have h₃ := mul_le_mul_of_nonneg_right
    (show 6 * H ≤ correctionBound H by linarith only [correctionBound_ge hH, hH]) (sq_nonneg ε)
  linarith only [h₁, h₂, h₃]

end BoltzmannBlowup.Fluid.Expansion
