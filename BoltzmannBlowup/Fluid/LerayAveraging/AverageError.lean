module

public import BoltzmannBlowup.Fluid.LerayAveraging.Smoothed

/-!
# Estimating the local L² error of spatial averaging

Remark 4, `sec:conclude`. A nonnegative unit-mass kernel gives a
probability measure on spatial displacements. Integrating translation
differences over that measure is an L² contraction. Thus smoothing on
a sufficiently small support approximates the original velocity
difference uniformly in the sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight
open LerayEntropy.Korn (spatial)

/-- Positive normalized spatial kernel supported at most r from the center. -/
structure LocalKernel (r : ℝ) (k : Potential) : Prop where
  /-- Smoothness and compact support. -/
  kernel : Korn.Kernel k
  /-- Nonnegative weights. -/
  nonneg : ∀ y, 0 ≤ k y
  /-- Normalization for spatial averaging. -/
  mass : (∫ y, k y) = 1
  /-- Only small translations contribute. -/
  support : ∀ y, k y ≠ 0 → ‖y‖ ≤ r

variable {U R r δ : ℝ} {k : Potential} {f : ST → ℝ}

/-- The measure describing a spatial average. -/
def weights (k : Potential) : Measure Vel :=
  volume.withDensity (fun y => ENNReal.ofReal (k y))

/-- A unit-mass kernel gives a probability measure. -/
theorem LocalKernel.probability (hk : LocalKernel r k) : IsProbabilityMeasure (weights k) := by
  have hi : Integrable k := hk.kernel.smooth.continuous.integrable_of_hasCompactSupport hk.kernel.compact
  rw [isProbabilityMeasure_iff, weights, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hk.nonneg),
    hk.mass, ENNReal.ofReal_one]

/-- The product of a box with the displacement law controls the mean squared error. -/
private theorem mean_bound (hk : LocalKernel r k) (hf : Measurable f)
    (hs : ∀ y : Vel, ‖y‖ ≤ r → SquareBound (box U R) (shift y f) δ) :
    SquareBound ((box U R).prod (weights k))
      (fun p : ST × Vel => shift (-p.2) f p.1) δ := by
  have := hk.probability
  let μ := weights k
  let F := fun p : ST × Vel => shift (-p.2) f p.1
  have hm : Measurable F := (hf.comp (show Measurable
    (fun p : ST × Vel => (p.1.1,p.1.2 + -p.2)) by fun_prop)).sub (hf.comp measurable_fst)
  have hh : ∀ᵐ y ∂μ, SquareBound (box U R) (shift (-y) f) δ := by
    apply (ae_withDensity_iff hk.kernel.smooth.continuous.measurable.ennreal_ofReal).mpr
    exact .of_forall fun y hy => hs _ (by
      rw [norm_neg]
      exact hk.support y (fun h => hy (by simp [h])))
  have hmeas := (hm.pow_const 2).aestronglyMeasurable (μ := (box U R).prod μ)
  have hi : Integrable (fun p => F p ^ 2) ((box U R).prod μ) := by
    refine (integrable_prod_iff' hmeas).mpr ⟨hh.mono fun _ h => h.int, ?_⟩
    refine Integrable.of_bound (hm.pow_const 2).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable δ ?_
    filter_upwards [hh] with y hy
    simp only [Real.norm_eq_abs, abs_sq]
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hy.le
  refine ⟨hm, hi, ?_⟩
  change (∫ p, F p ^ 2 ∂(box U R).prod μ) ≤ δ
  rw [integral_prod_symm _ hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const δ)
    (hh.mono fun _ h => h.le)).trans ?_
  simp

private theorem mean_eq (hk : LocalKernel r k) {z : ST}
    (hi : Integrable (fun y => shift (-y) f z) (weights k)) :
    (∫ y, shift (-y) f z ∂weights k) = spatial k f z - f z := by
  have := hk.probability
  have he : f z = ∫ _ : Vel, f z ∂weights k := by simp
  rw [eq_sub_iff_add_eq, he, ← integral_add hi (integrable_const _)]
  simp only [shift, sub_add_cancel]
  rw [weights, integral_withDensity_eq_integral_toReal_smul
    hk.kernel.smooth.continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change _ = ∫ x, f (z.1,x) * k (z.2-x)
  rw [← integral_sub_left_eq_self (fun x => f (z.1,x) * k (z.2-x)) volume z.2]
  simp only [sub_sub_cancel]
  simp only [ENNReal.toReal_ofReal (hk.nonneg _), smul_eq_mul, sub_eq_add_neg, mul_comm]

/-- A small translation bound on the support controls the squared smoothing error. -/
theorem LocalKernel.error (hk : LocalKernel r k) (hf : Measurable f)
    (hs : ∀ y : Vel, ‖y‖ ≤ r → SquareBound (box U R) (shift y f) δ) :
    SquareBound (box U R) (fun z => spatial k f z - f z) δ := by
  have := hk.probability
  have hb := mean_bound hk hf hs
  have hu : SquareBound (weights k) (fun _ => 1) 1 := by
    simpa using one_bound (weights k)
  have hi := (hb.memLp.integrable (by norm_num)).prod_right_ae
  refine replace (hu.project hb) ((hk.kernel.meas hf).sub hf) ?_
  filter_upwards [hi] with z hz
  simp only [one_mul]
  exact (mean_eq hk hz).symm

end BoltzmannBlowup.Fluid.LerayAveraging
