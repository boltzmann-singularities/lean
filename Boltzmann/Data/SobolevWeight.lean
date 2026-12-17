module

public import Boltzmann.Data.Statements
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# An integrable Fourier majorant for every Sobolev order

For Theorem 1 (`theo:main` (ii)), derivatives through order n ≥ 2a+4 suffice for
the L¹ Fourier argument at order a. We use a common integrable function of the
frequency on six-dimensional phase space. No optimal count of derivatives is
needed here.

The main results are `integrable_frequencyTail` and `weighted_decay`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter

/-- A fixed integrable tail in dimension six. -/
def frequencyTail (w : Vel × Vel) : ℝ := (1 + ‖w‖) ^ (-(8 : ℝ))

/-- The majorant for all the Sobolev estimates is nonnegative. -/
theorem frequencyTail_nonneg (w : Vel × Vel) : 0 ≤ frequencyTail w :=
  Real.rpow_nonneg (by positivity) _

/-- Integrability uses dimension six explicitly. -/
theorem integrable_frequencyTail : Integrable frequencyTail := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Vel × Vel)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact integrable_one_add_norm (show (Module.finrank ℝ (Vel × Vel) : ℝ) < 8 by
    norm_num [Module.finrank_prod, Vel])

/-- The phase weight is nonnegative. -/
theorem normWeight_nonneg (a : ℝ) (w : Vel × Vel) : 0 ≤ normWeight a w :=
  Real.rpow_nonneg (by positivity) _

/-- A bound in terms of the ordinary product norm on the phase dual. -/
theorem normWeight_le {a : ℝ} (ha : 0 ≤ a) (w : Vel × Vel) :
    normWeight a w ≤ (1 + ‖w‖) ^ (4 * a) := by
  have h1 : 1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ (1 + ‖w‖ ^ 2) ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2,
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le w) 2, sq_nonneg (‖w‖ ^ 2)]
  have h2 : 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by linarith only [norm_nonneg w]
  rw [Real.rpow_mul (by positivity), Real.rpow_ofNat, show 4 = 2 * 2 by decide, pow_mul]
  exact Real.rpow_le_rpow (by positivity)
    (h1.trans (pow_le_pow_left₀ (by positivity) h2 2)) ha

/-- Combining an L¹ bound and a high derivative bound on a Fourier amplitude. -/
theorem frequency_decay {r F A B : ℝ} (hr : 0 ≤ r) (hF : 0 ≤ F) (n : ℕ)
    (h0 : F ≤ A) (hn : r ^ n * F ≤ B) :
    (1 + r) ^ n * F ≤ 2 ^ n * (A + B) := by
  have hA := hF.trans h0
  have hB := (mul_nonneg (pow_nonneg hr n) hF).trans hn
  rcases le_total r 1 with h | h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [h]) _)
      (h0.trans (le_add_of_nonneg_right hB)) hF (by positivity)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1 + r ≤ 2 * r by linarith only [h]) n) hF).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn.trans (le_add_of_nonneg_left hA)) (by positivity)

/-- Squaring the decay estimate controls the entire Sobolev norm density. -/
theorem weighted_decay {a C F : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : 2 * a + 4 ≤ n)
    (w : Vel × Vel) (hF : 0 ≤ F) (hdec : (1 + ‖w‖) ^ n * F ≤ C) :
    normWeight a w * F ^ 2 ≤ C ^ 2 * frequencyTail w := by
  have hw : 0 < 1 + ‖w‖ := by positivity
  have h₁ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hw.le n) hF) hdec 2
  rw [mul_pow, ← pow_mul] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (frequencyTail_nonneg w))
  rw [mul_right_comm, frequencyTail, ← Real.rpow_natCast (1 + ‖w‖) (n * 2), ← Real.rpow_add hw]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (normWeight_le ha w).trans (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (norm_nonneg w)) ?_)
  push_cast
  linarith only [hn]

end Boltzmann
