module

public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds

/-!
# Correlation against a translated flight kernel

For the L² version of the velocity averaging argument in Remark 4
(`sec:conclude`), move the test translation onto the paired-flight
kernel after integrating the correlation in space-time. Its L∞ bound
uses only the L² norm of the test, by Cauchy–Schwarz. This gives
uniform control even for tests whose pointwise bounds diverge.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {u w : ST → ℝ} {B C M δ : ℝ}

/-- The difference of two translated L² functions has norm at most twice the input norm. -/
theorem diff_bound (hw : SquareBound volume w M) (e : ℝ) (a : ST) :
    SquareBound volume (testDiff e a w) (4 * M) := by
  exact ((hw.comp (measurePreserving_sub_right volume _)).sub hw).widen (by linarith)

private def corr (e : ℝ) (u w : ST → ℝ) (y : ST) :=
  ∫ z, u z * w (z + scale e y)

private theorem corr_meas (hu : Measurable u) (hw : Measurable w) (e : ℝ) :
    Measurable (corr e u w) := by
  have hm : Measurable (fun p : ST × ST => u p.1 * w (p.1 + scale e p.2)) :=
    (hu.comp measurable_fst).mul (hw.comp (by unfold scale; fun_prop))
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

private theorem corr_bound (hu : SquareBound volume u (4 * M))
    (hw : SquareBound volume w M) (e : ℝ) (y : ST) :
    |corr e u w y| ≤ 5 * M := by
  have hh := hu.integral_norm_mul (hw.comp (measurePreserving_add_right volume (scale e y)))
  rw [corr, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (hh.trans (by linarith))

private theorem kernel_swap (hu : Packet volume C u) (e h R : ℝ) :
    (∫ p, adjoint e h u p ^ 2 ∂volume.prod (BV R)) =
      ∫ y, corr e u u y ∂kernel h R := by
  have hh : Packet (volume.prod (kernel h R)) C (fun p : ST × ST => u p.1) := by
    simpa only [sub_zero] using hu.shifts (kernel h R) (d := fun _ => 0) measurable_const
  have hi := (hh.mul (f := fun p => u (p.1 + scale e p.2))
    (hu.measurable.comp (by unfold scale; fun_prop)) (fun _ => hu.bound _)).integrable
  rw [hu.adjoint_square]
  simp_rw [← integral_const_mul]
  exact integral_integral_swap (f := fun z y => u z * u (z + scale e y)) hi

private theorem corr_difference (hu : SquareBound volume u (4 * M))
    (hw : SquareBound volume w M) (e : ℝ) (a y : ST) :
    corr e u (testDiff e a w) y = corr e u w (y - a) - corr e u w y := by
  have he (z : ST) : z + scale e (y - a) = z + scale e y - scale e a := by
    rw [add_sub_assoc]
    simp [scale, mul_sub]
  simp only [corr, testDiff, mul_sub, ← he]
  exact integral_sub (hu.mul (hw.comp (measurePreserving_add_right volume _)))
    (hu.mul (hw.comp (measurePreserving_add_right volume _)))

/-- Small adjoint pairing uniformly over test functions with bounded L² norm. -/
theorem small_adjoint (h R : ℝ) (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ e : ℝ, ∀ w : ST → ℝ, ∀ B, Packet volume B w →
      SquareBound volume w M →
        (∫ p, adjoint e h (testDiff e a w) p ^ 2 ∂volume.prod (BV R)) ≤ δ := by
  have hd : 0 < 5 * M := by positivity
  filter_upwards [test_translate (kernel_ac h R) (div_pos hδ hd)] with a ha e w B hw hm
  have hu := diff_bound hm e a
  let g := corr e (testDiff e a w) w
  have hg : Measurable g := corr_meas hu.meas hm.meas e
  have hv (y) : |g y / (5 * M)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_one hd).mpr (corr_bound hu hm e y)
  have ht := (le_abs_self _).trans (ha _ (hg.div_const _) hv)
  simp only [← sub_div, integral_div] at ht
  rw [kernel_swap (hw.diff e a)]
  simp_rw [corr_difference hu hm]
  exact (div_le_div_iff_of_pos_right hd).mp ht

end BoltzmannBlowup.Fluid.LerayAveraging
