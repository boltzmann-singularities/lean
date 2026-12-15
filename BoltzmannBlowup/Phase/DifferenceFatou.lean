module

public import BoltzmannBlowup.Phase.DifferenceMultiplier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Passing to the limit in a phase difference bound

In §2.5 of Theorem 1 (`theo:main`), the squared L² norm of a directional
difference of order `j` is bounded by a constant times the step to the
power `2j`. The nonnegative Fourier energies allow a direct use of
Fatou's lemma. This proves the directional H^j estimate without choosing
representatives for weak derivatives.

Main declaration `direction_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

namespace BoltzmannBlowup.PhaseDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A single directional contribution to the homogeneous Sobolev norm. -/
def direction (F : E → ℂ) (j : ℕ) (e ξ : E) : ℝ :=
  ‖⟪e, ξ⟫‖ ^ (2*j) * ‖𝓕 F ξ‖ ^ 2

private theorem mode_liminf (F : E → ℂ) (j : ℕ) (e ξ : E) :
    ENNReal.ofReal (direction F j e ξ) ≤
      liminf (fun h => ENNReal.ofReal (mode F j e h ξ)) (𝓝[>] 0) := by
  have hl := (((symbol_limit ⟪e, ξ⟫).pow (2*j)).mul_const (‖𝓕 F ξ‖ ^ 2))
  unfold mode direction
  rw [(ENNReal.tendsto_ofReal hl).liminf_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _))
  exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [Real.pi_gt_three])

/-- Plancherel followed by Fatou in the step size. The factor
`(2π)^(2j)` in the limiting symbol can be dropped. -/
theorem direction_bound {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (j : ℕ) (e : E) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∫ x, ‖increment F (h • e) j x‖ ^ 2) ≤ K * h ^ (2*j)) :
    Integrable (direction F j e) ∧ (∫ ξ, direction F j e ξ) ≤ K := by
  have hm : Measurable (direction F j e) := by
    have hc := slice_fourier_continuous hi
    unfold direction
    fun_prop
  have hn : 0 ≤ᵐ[volume] direction F j e :=
    Eventually.of_forall fun ξ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hM (h : ℝ) := mode_integral hi h₂ j e h
  have hfat := lintegral_liminf_le' (u := 𝓝[>] (0 : ℝ))
    (f := fun h ξ => ENNReal.ofReal (mode F j e h ξ)) (μ := volume)
    (fun h => (hM h).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hlim : (∫⁻ ξ, ENNReal.ofReal (direction F j e ξ)) ≤ ENNReal.ofReal K := by
    refine (lintegral_mono (mode_liminf F j e)).trans (hfat.trans ?_)
    refine liminf_le_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with h hh
    have hn' : 0 ≤ᵐ[volume] mode F j e h :=
      Eventually.of_forall fun ξ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hM h).1 hn', (hM h).2,
      Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hb h hh.1 hh.2)
      (pow_nonneg (inv_nonneg.mpr hh.1.le) _)).trans_eq ?_)
    rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hh.1.ne'), mul_one]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hK)

end BoltzmannBlowup.PhaseDifference
