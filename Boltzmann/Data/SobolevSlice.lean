module

public import Boltzmann.Data.Fourier
public import Boltzmann.Data.SobolevWeight
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sobolev bounds for a single time slice

We prove the quantitative estimate in §5 and the final corollary from the phase
derivative part of `eq:uniform` (4.6). The frequency majorant in
`sobolev_slice_of_W` depends only on the constants for two derivative orders. This
is also useful for continuity at the focusing time.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology
open scoped ContDiff

/-- The frequency constant for a family of phase derivative bounds A. -/
def frequencyBound (p : ℝ) (n : ℕ) (A : ℕ → ℝ) : ℝ :=
  2 ^ n * (A 0 * weightMass p + A n * weightMass p)

/-- All phase derivatives are absolutely integrable under the weighted bounds. -/
theorem derivative_integral_of_W {p t : ℝ} (hp : 3 < p) {g : Vel × Vel → ℝ}
    (hg : ContDiff ℝ ∞ g) {A : ℕ → ℝ}
    (hw : ∀ j : ℕ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ A j * W p t z.1 z.2) (j : ℕ) :
    Integrable (fun z => ‖iteratedFDeriv ℝ j g z‖) ∧
    (∫ z, ‖iteratedFDeriv ℝ j g z‖) ≤ A j * weightMass p := by
  have hi := integrable_le_of_W hp t
    (hg.continuous_iteratedFDeriv (m := j) (by simp)).norm.measurable
    (fun x v => (abs_norm _).trans_le (hw j (x, v)))
  simpa only [abs_norm] using hi

/-- Weighted domination gives square integrability as well as absolute integrability. -/
theorem memLp_two_of_W {p t A : ℝ} (hp : 3 < p)
    {g : Vel × Vel → ℝ} (hg : Measurable g)
    (hw : ∀ z, |g z| ≤ A * W p t z.1 z.2) : MemLp g 2 := by
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  refine ((integrable_W hp t).const_mul (A ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hw z) 2).trans ?_
  rw [mul_pow, sq (W _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (W_pos _ _ _ _).le
    (W_le_one (by linarith) _ _ _)) (sq_nonneg _)

/-- The Fourier majorant uniform in the transport time. -/
theorem weighted_phaseTransform_of_W {p t a : ℝ} (hp : 3 < p) (ha : 0 ≤ a)
    {n : ℕ} (hn : 2 * a + 4 ≤ n) {g : Vel × Vel → ℝ}
    (hg : ContDiff ℝ ∞ g) {A : ℕ → ℝ}
    (hw : ∀ j : ℕ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ A j * W p t z.1 z.2) (w : Vel × Vel) :
    normWeight a w * ‖phaseTransform g w‖ ^ 2 ≤ frequencyBound p n A ^ 2 * frequencyTail w := by
  have hi := derivative_integral_of_W hp hg hw
  have hzero := hi 0
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hzero
  have hgI := (integrable_norm_iff hg.continuous.aestronglyMeasurable).mp hzero.1
  exact weighted_decay ha hn w (norm_nonneg _) (frequency_decay (norm_nonneg _) (norm_nonneg _) n
    ((norm_phaseTransform_le hgI w).trans hzero.2)
    ((pow_mul_phaseTransform_le hg hgI (fun j => (hi j).1) n w).trans (hi n).2))

/-- Phase Sobolev membership and an explicit uniform bound. -/
theorem sobolev_slice_of_W {p t a : ℝ} (hp : 3 < p) (ha : 0 ≤ a)
    {n : ℕ} (hn : 2 * a + 4 ≤ n) {g : Vel × Vel → ℝ}
    (hg : ContDiff ℝ ∞ g) {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hw : ∀ j : ℕ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ A j * W p t z.1 z.2) :
    MemSobolev a g ∧ phaseNorm a g ≤ frequencyBound p n A * Real.sqrt (∫ w, frequencyTail w) := by
  have hw0 (z : Vel × Vel) : |g z| ≤ A 0 * W p t z.1 z.2 := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hw 0 z
  have hgI := (integrable_le_of_W hp t hg.continuous.measurable (fun x v => hw0 (x, v))).1
  have hmeas := (continuous_phaseTransform hgI).measurable
  have hdom := integrable_frequencyTail.const_mul (frequencyBound p n A ^ 2)
  have hle := weighted_phaseTransform_of_W hp ha hn hg hw
  have hi : Integrable (fun w => normWeight a w * ‖phaseTransform g w‖ ^ 2) :=
    hdom.mono' (Measurable.aestronglyMeasurable (by unfold normWeight; fun_prop))
      (Eventually.of_forall fun w => (Real.norm_of_nonneg
        (mul_nonneg (normWeight_nonneg _ _) (sq_nonneg _))).trans_le (hle w))
  refine ⟨⟨hgI, memLp_two_of_W hp hg.continuous.measurable hw0, hi⟩, ?_⟩
  have hpos : 0 ≤ frequencyBound p n A := by
    unfold frequencyBound
    have := hA 0
    have := hA n
    have := weightMass_nonneg p
    positivity
  unfold phaseNorm
  refine (Real.sqrt_le_sqrt (integral_mono hi hdom hle)).trans_eq ?_
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]

end Boltzmann
