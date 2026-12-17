module

public import BoltzmannSoft.Compression.Maxwellian
public import BoltzmannSoft.Mild.Radial
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Density blow-up and infinite mass of the compression

In the unnumbered display of §1.1 after (1.1), `eq:be`, a change
of velocity variable gives the density of Nikol'skii's example. Its
divergence is uniform in position, although the phase function is smooth
at the focus. Integration in the opposite order gives infinite total
mass for every time, including time one. Infinite integrals are expressed
in the nonnegative extended reals.

Main declarations `compression_density`, `compression_density_atTop`,
`compression_focus_density` and `compression_infinite_mass`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set Topology
open scoped ENNReal

namespace BoltzmannSoft

private theorem compression_gaussian_integral :
    (∫ w : Vel, Real.exp (-‖w‖ ^ 2)) = π ^ (3 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel)
    (by norm_num : (0 : ℝ) < 1)
  rw [show Module.finrank ℝ Vel = 3 by simp [Vel]] at h
  simpa only [neg_mul, one_mul, div_one, Nat.cast_ofNat] using h

/-- The velocity integral exists at each point before the focus and
equals the density displayed in §1.1. -/
theorem compression_density {t : ℝ} (ht : t < 1) (x : Vel) :
    Integrable (compression t x) ∧
      density compression t x = π ^ (3 / 2 : ℝ) / (1 - t) ^ 3 := by
  refine ⟨focus_gaussian_integrable ht.ne x, ?_⟩
  let G := fun w : Vel => Real.exp (-‖w‖ ^ 2)
  change (∫ w : Vel, G (x + (1 - t) • w)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => G (x + z)) _
    (hR := (sub_pos.mpr ht).le), show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, integral_add_left_eq_self G x, inv_mul_eq_div]
  exact congrArg (· / (1 - t) ^ 3) compression_gaussian_integral

/-- At every position, density tends to infinity as t approaches one from below. -/
theorem compression_density_atTop (x : Vel) :
    Tendsto (fun t => density compression t x) (𝓝[<] 1) atTop := by
  have hτ : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using
        (show Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) from
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have ht : Tendsto (fun t : ℝ => ((1 - t)⁻¹) ^ 3) (𝓝[<] 1) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (tendsto_inv_nhdsGT_zero.comp hτ)
  refine (ht.const_mul_atTop (by positivity : 0 < π ^ (3 / 2 : ℝ))).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t h
  rw [(compression_density h x).2, div_eq_mul_inv _ ((1 - t) ^ 3), inv_pow]

/-- At time one the velocity integral itself is infinite, with no convention
about Bochner integration of non-integrable functions. -/
theorem compression_focus_density (x : Vel) :
    (∫⁻ v : Vel, ENNReal.ofReal (compression 1 x v)) = ∞ := by
  simp only [compression_at_one, lintegral_const, measure_univ_of_isAddLeftInvariant]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- The spatial mass of each velocity slice is the same positive number. -/
theorem compression_spatial_integral (t : ℝ) (v : Vel) :
    Integrable (fun x => compression t x v) ∧
      (∫ x, compression t x v) = π ^ (3 / 2 : ℝ) := by
  let G := fun x : Vel => Real.exp (-‖x‖ ^ 2)
  have hi : Integrable G := by
    simpa only [sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  exact ⟨hi.comp_add_right ((1 - t) • v),
    (integral_add_right_eq_self G ((1 - t) • v)).trans compression_gaussian_integral⟩

/-- The total phase mass is infinite for every time. -/
theorem compression_infinite_mass (t : ℝ) :
    (∫⁻ z : Vel × Vel, ENNReal.ofReal (compression t z.1 z.2) ∂volume.prod volume) = ∞ := by
  have hm : Measurable (fun z : Vel × Vel => compression t z.1 z.2) := by
    unfold compression focusY
    fun_prop
  have he (v : Vel) : (∫⁻ x, ENNReal.ofReal (compression t x v)) =
      ENNReal.ofReal (π ^ (3 / 2 : ℝ)) := by
    obtain ⟨hi, h⟩ := compression_spatial_integral t v
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (compression_pos t x v).le), h]
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp only [he, lintegral_const, measure_univ_of_isAddLeftInvariant]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end BoltzmannSoft
