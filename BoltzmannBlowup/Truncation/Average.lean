module

public import BoltzmannBlowup.Truncation.Fourier
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Uniform phase energy control of the Gaussian average

For the multiplier assertion in Remark 3 (`rem:schwartz`, (1.6),
`eq:truncation`, §2.9), apply Jensen's inequality after translating
the velocity frequency. The weight distortion is bounded by an
eighteenth Gaussian moment, independently of the radius and of the
order between zero and nine, which includes all the critical indices.

Main declarations `gaussianAverageCost` and `gaussian_average_phase_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real ProbabilityTheory

namespace BoltzmannBlowup

/-- A polynomial majorant of the distortion at all the required exponents. -/
def gaussianShiftCost (u : Vel) : ℝ := 2 ^ 9 * (1 + ‖u‖) ^ 18

private theorem gaussianShiftCost_integrable : Integrable gaussianShiftCost (stdGaussian Vel) := by
  have h : MemLp (fun u : Vel => 1 + ‖u‖) ((18 : ℕ) : ENNReal) (stdGaussian Vel) :=
    (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id (stdGaussian Vel) _ (by simp)).norm
  have hi := (h.integrable_norm_pow (by decide)).const_mul ((2 : ℝ) ^ 9)
  unfold gaussianShiftCost
  simpa only [Real.norm_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))] using hi

/-- Numerical squared operator norm bound for the velocity Gaussian. -/
def gaussianAverageCost : ℝ := ∫ u, gaussianShiftCost u ∂stdGaussian Vel

/-- Nonnegativity of the squared multiplier bound. -/
theorem gaussianAverageCost_nonneg : 0 ≤ gaussianAverageCost :=
  integral_nonneg fun u => by unfold gaussianShiftCost; positivity

private theorem weight_le_shift {s R : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 9) (hR : 2 ≤ R)
    (p : Vel × Vel) (u : Vel) :
    phaseWeight s p ≤ gaussianShiftCost u * phaseWeight s (p - (0, gaussianShift R u)) := by
  let A := 1 + ‖p.1‖ ^ 2 + ‖p.2 - gaussianShift R u‖ ^ 2
  have hA : 1 ≤ A := by unfold A; linarith only [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2 - gaussianShift R u‖]
  have ht : ‖p.2‖ ≤ ‖p.2 - gaussianShift R u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le (p.2 - gaussianShift R u) (gaussianShift R u)).trans
        (add_le_add le_rfl (norm_gaussianShift_le hR u))
  have hw : 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 2 * (1 + ‖u‖) ^ 2 * A := by
    refine le_trans (b := 2 * (A + ‖u‖ ^ 2)) ?_ ?_
    · unfold A
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg ‖p.1‖,
        sq_nonneg (‖p.2 - gaussianShift R u‖ - ‖u‖)]
    · nlinarith only [mul_nonneg (norm_nonneg u) (zero_le_one.trans hA),
        mul_le_mul_of_nonneg_left hA (sq_nonneg ‖u‖)]
  have hB : 1 ≤ 2 * (1 + ‖u‖) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right
      (norm_nonneg _)))
  have hcost : (2 * (1 + ‖u‖) ^ 2) ^ s ≤ gaussianShiftCost u := by
    refine (Real.rpow_le_rpow_of_exponent_le hB hs').trans_eq ?_
    rw [Real.rpow_ofNat, mul_pow, ← pow_mul]
    rfl
  have ha := zero_le_one.trans hA
  refine (Real.rpow_le_rpow (by positivity) hw hs).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hB) ha]
  simp only [phaseWeight, Prod.fst_sub, Prod.snd_sub, sub_zero]
  exact mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg ha s)

private theorem gaussian_jensen {f : Vel → ℂ} {g : Vel → ℝ} {a : ℝ}
    (ha : 1 ≤ a) (hm : Measurable f) (hi : Integrable g (stdGaussian Vel))
    (h : ∀ u, a * ‖f u‖ ^ 2 ≤ g u) :
    a * ‖∫ u, f u ∂stdGaussian Vel‖ ^ 2 ≤ ∫ u, g u ∂stdGaussian Vel := by
  have hf₂ : Integrable (fun u => ‖f u‖ ^ 2) (stdGaussian Vel) := by
    refine hi.mono' (hm.norm.pow_const (2 : ℕ)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_mul_of_one_le_left (sq_nonneg _) ha).trans (h u)
  have hf := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hf₂).integrable
    (by norm_num)
  have hc : ConvexOn ℝ Set.univ (fun x : ℂ => ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have hj := hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hf hf₂
  refine (mul_le_mul_of_nonneg_left hj (zero_le_one.trans ha)).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (hf₂.const_mul a) hi h

private theorem gaussian_integral_majorant {E : Vel × Vel → ℝ} (hm : Measurable E)
    (hi : Integrable E (volume.prod volume)) (he : ∀ p, 0 ≤ E p) (R : ℝ) :
    let H := fun z : Vel × (Vel × Vel) =>
      gaussianShiftCost z.1 * E (z.2 - (0, gaussianShift R z.1))
    Integrable H ((stdGaussian Vel).prod (volume.prod volume)) ∧
      (∫ p, ∫ u, H (u, p) ∂stdGaussian Vel ∂volume.prod volume) =
        gaussianAverageCost * ∫ p, E p ∂volume.prod volume := by
  intro H
  have hmH : Measurable H := by unfold H gaussianShiftCost gaussianShift; fun_prop
  have hp (u : Vel) (p : Vel × Vel) : 0 ≤ H (u, p) :=
    mul_nonneg (by unfold gaussianShiftCost; positivity) (he _)
  have ht (u : Vel) : (∫ p, H (u, p) ∂volume.prod volume) =
      gaussianShiftCost u * ∫ p, E p ∂volume.prod volume := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub_right_eq_self]
  have hiH : Integrable H ((stdGaussian Vel).prod (volume.prod volume)) := by
    refine (integrable_prod_iff hmH.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun u =>
        (hi.comp_sub_right (0, gaussianShift R u)).const_mul (gaussianShiftCost u)
    · simp only [Real.norm_of_nonneg (hp _ _), ht]
      exact gaussianShiftCost_integrable.mul_const _
  refine ⟨hiH, ?_⟩
  rw [← integral_prod_symm _ hiH, integral_prod _ hiH]
  simp only [ht, integral_mul_const, gaussianAverageCost]

/-- The Gaussian average of translations, or a function pointwise
dominated in norm by that average, obeys a uniform squared H^s estimate. -/
theorem gaussian_average_phase_bound {F G : Vel × Vel → ℂ} {s R : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 9) (hR : 2 ≤ R) (hmF : Measurable F) (hmG : Measurable G)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume))
    (hG : ∀ p, ‖G p‖ ≤ ‖∫ u : Vel, F (p - (0, gaussianShift R u)) ∂stdGaussian Vel‖) :
    Integrable (fun p => phaseWeight s p * ‖G p‖ ^ 2) (volume.prod volume) ∧
    (∫ p, phaseWeight s p * ‖G p‖ ^ 2 ∂volume.prod volume) ≤
      gaussianAverageCost * ∫ p, phaseWeight s p * ‖F p‖ ^ 2 ∂volume.prod volume := by
  let E := fun p => phaseWeight s p * ‖F p‖ ^ 2
  let H := fun z : Vel × (Vel × Vel) =>
    gaussianShiftCost z.1 * E (z.2 - (0, gaussianShift R z.1))
  have he (p) : 0 ≤ E p := by unfold E phaseWeight; positivity
  have hm : Measurable E := by unfold E phaseWeight; fun_prop
  obtain ⟨hiH, hI⟩ := gaussian_integral_majorant hm hi he R
  have hbound : ∀ᵐ p ∂volume.prod volume,
      phaseWeight s p * ‖G p‖ ^ 2 ≤ ∫ u, H (u, p) ∂stdGaussian Vel := by
    filter_upwards [hiH.prod_left_ae] with p hp
    have hW : 1 ≤ phaseWeight s p := Real.one_le_rpow
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))) hs
    have hm' : Measurable (fun u => F (p - (0, gaussianShift R u))) := by
      unfold gaussianShift
      fun_prop
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG p) 2)
      (zero_le_one.trans hW)).trans (gaussian_jensen hW hm' hp ?_)
    intro u
    exact (mul_le_mul_of_nonneg_right (weight_le_shift hs hs' hR p u) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  have hm' : Measurable (fun p => phaseWeight s p * ‖G p‖ ^ 2) := by
    unfold phaseWeight
    fun_prop
  have hi' : Integrable (fun p => phaseWeight s p * ‖G p‖ ^ 2) (volume.prod volume) := by
    refine hiH.integral_prod_right.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [hbound] with p hp
    rw [Real.norm_of_nonneg (by unfold phaseWeight; positivity)]
    exact hp
  exact ⟨hi', (integral_mono_ae hi' hiH.integral_prod_right hbound).trans_eq hI⟩

end BoltzmannBlowup
